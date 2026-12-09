// Merge-based Cluster Editing branch-and-bound (Boecker et al.): P3/star conflict-packing
// lower bound, an incrementally-maintained conflict-triple list, GRASP local search and
// star growth to strengthen that bound, data-reduction rules, and a binary-search IDA*
// driver over the edit budget. Two subsystems that were tried and measured here were
// removed after they showed zero benefit on real PACE exact-track instances (see
// startrail-vs-kapoce-benchmark-2026 and the dual-bound / forced-choice measurements that
// followed it): a root-level and a per-node warm-started Lagrangian dual bound (scored
// dual=0, i.e. lost to the packing bound outright, on 5 of 6 tested real instances, and
// 0 wins out of 1000+ per-node calls on two others), and icf/icp forced-choice propagation
// (identical or slower search progress than leaving it off, on every instance tested).
// Removing them is a simplification, not a soundness change -- both only ever contributed
// an OPTIONAL extra lower bound on top of the packing bound, which stays valid alone.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <unordered_map>
#include <chrono>
#include <algorithm>
#include <map>

namespace MG {
// Merge-based weighted cluster editing, following Boecker et al.
// Branching fixes a vertex pair as merged or forbidden; merging contracts the pair
// into a single vertex of an integer-weighted instance, so the instance shrinks as
// the search descends.  s(u,v) > 0 means an edge with that deletion cost, s(u,v) < 0
// a non-edge with insertion cost -s(u,v), and +INF / -INF a permanent / forbidden pair.
#include <cstdio>
#include <cstdlib>
#include <cstring>

static const int INF = 1 << 20;
// Was 128 (was itself 66 until a fixed regression earlier this session). Raised to cover
// the largest local PACE component (620 vertices) now that ctPos (below) is a hash map
// instead of a dense O(MAXV^3) array -- s[][]/rcap[][] are the only remaining MAXV-sized
// structures and stay cheap (O(MAXV^2), ~4.7MB total at this size) even at this size.
static const int MAXV = 768;

static int NV;
static int s[MAXV][MAXV];
static bool alive[MAXV];
static int LIMIT;
static int rcap[MAXV][MAXV];
static bool g_sbLive = false;          // an incremental packing is being maintained (inside a trial)

static double g_timeLimitSec = 0;   // TIMELIMIT (seconds): hard internal cap, exit(4) with no answer when exceeded
// CAPSCALE: every pair weight is multiplied by D, so bounds become fractional packings in units of 1/D
static int g_capScale = 1;
static int g_fixedD = 1;            // CAPSCALE=D: fixed starting scale; setting it turns AUTOD off
static int g_autoD = 2;             // AUTOD: largest D the root may escalate to, per component (1 = off)
static int g_autoDMaxN = 400;       // AUTODMAXN: no escalation above this many live vertices (memory)
static int g_strict = 0;            // STRICT=1: root forcing keeps only solutions strictly better than the incumbent
static std::chrono::steady_clock::time_point g_t0;
static inline void checkTime() {
    if (g_timeLimitSec <= 0) return;
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_t0).count();
    if (el > g_timeLimitSec) { fprintf(stderr, "TIMELIMIT exceeded (%.1fs)\n", el); exit(4); }
}

static inline int iabs(int x) { return x < 0 ? -x : x; }

// ---------------------------------------------------------------------------
// Incrementally maintained conflict-triple list, mirroring solution.cpp's vec/pos
// technique (same repo) but adapted for merge-based branching, where a single move can
// change O(NV) pairs at once and vertices die/revive, not just one pair toggling.
//
// A triple (i,j,k), canonicalised i<j<k, is tracked iff exactly 2 of its 3 pairs have
// s[x][y] > 0 -- the same predicate findConflict() and lowerBound()'s old O(NV^2)
// discovery scan already used. This replaces findConflict()'s O(NV^3) rescan and
// lowerBound()'s O(NV^2) discovery with O(1) and O(#conflicts) respectively, at the cost
// of O(NV^2) incremental maintenance per MERGE/FORBID action -- but that action already
// happens once per node (same as the scans it replaces), so the dominant per-node term
// drops from O(NV^3) to O(NV^2), and lowerBound's own packing sweep (already O(#conflicts)
// once discovery is subtracted) is unaffected.
//
// Known, accepted consequence: findConflict() below returns the list's last entry (O(1)),
// not necessarily the same (center,v,w) the original nested-loop scan would have found
// first. That changes which pair gets branched on at some nodes, hence the search tree
// SHAPE and node counts -- soundness is unaffected (any conflict triple is a valid pick),
// but node-for-node output is not expected to be bit-identical to the pre-change binary.
// Verification therefore targets the OPTIMAL ANSWER (must match exactly) and soundness
// (the bound must never exceed the true optimum), not node-count equality.
// Raised alongside MAXV: ctInsert silently drops triples past this cap, which for a
// dense large component could make findConflict() miss a real remaining conflict (an
// undercount that costs soundness, not just speed) -- cheap to raise now that ctPos is
// no longer the memory constraint (ctI/ctJ/ctK at this size cost ~36MB total).
static const int MAXCTRIP = 3000000;
static int ctI[MAXCTRIP], ctJ[MAXCTRIP], ctK[MAXCTRIP];
// canonical key -> slot. Was a dense int[MAXV^3] array (953MB at MAXV=620, and a full
// memset of that per IDA* LIMIT iteration) -- an unordered_map costs O(#live conflicts)
// instead, which is what actually bounds this problem's real memory use; MAXV itself only
// needs to size the O(MAXV^2) s[][]/rcap[][] matrices now. See frontier node
// reducing-maxv-memory-complexity for the measurement that motivated this.
static std::unordered_map<long long, int> ctPos;
static int ctSz;
// Number of tracked conflict triples each pair currently sits in. Maintained for free
// alongside the list (3 increments per insert / decrements per remove) so the branching
// rule can pick the most-constrained pair -- the pair in the most conflicts -- in one
// O(NV^2) scan, the same "most P3s through this pair" rule KaPoCE's selectBranchingEdge
// uses, instead of an arbitrary pair from whichever triple happens to sit last in the list.
static int pairConf[MAXV][MAXV];

static inline long long ctKey(int i, int j, int k) {
    return ((long long)i * MAXV + j) * MAXV + k;
}

static inline void ctInsert(int i, int j, int k) {
    long long key = ctKey(i, j, k);
    if (ctSz >= MAXCTRIP || ctPos.find(key) != ctPos.end()) return;
    int slot = ctSz++;
    ctI[slot] = i; ctJ[slot] = j; ctK[slot] = k;
    ctPos[key] = slot;
    pairConf[i][j]++; pairConf[j][i]++;
    pairConf[i][k]++; pairConf[k][i]++;
    pairConf[j][k]++; pairConf[k][j]++;
}

static inline void ctRemove(int i, int j, int k) {
    long long key = ctKey(i, j, k);
    auto it = ctPos.find(key);
    if (it == ctPos.end()) return;
    int slot = it->second;
    int last = --ctSz;
    if (slot != last) {
        ctI[slot] = ctI[last]; ctJ[slot] = ctJ[last]; ctK[slot] = ctK[last];
        ctPos[ctKey(ctI[slot], ctJ[slot], ctK[slot])] = slot;
    }
    ctPos.erase(key);
    pairConf[i][j]--; pairConf[j][i]--;
    pairConf[i][k]--; pairConf[k][i]--;
    pairConf[j][k]--; pairConf[k][j]--;
}

static inline void ctCanon(int &i, int &j, int &k) {
    if (i > j) { int t = i; i = j; j = t; }
    if (j > k) { int t = j; j = k; k = t; }
    if (i > j) { int t = i; i = j; j = t; }
}

// Recomputes whether (i,j,k) -- any order -- should currently be tracked and syncs the
// list to match, reading CURRENT s[][]. Used after a pair's value has already changed.
static inline void ctSync(int i, int j, int k) {
    ctCanon(i, j, k);
    int cnt = (s[i][j] > 0) + (s[j][k] > 0) + (s[i][k] > 0);
    if (cnt == 2) ctInsert(i, j, k); else ctRemove(i, j, k);
}

// Call after s[i][j] has ALREADY been updated to newVal. oldVal is used only for the
// early-exit: if the pair's sign-of-positivity didn't change, no triple on (i,j) can have
// flipped, so nothing containing this pair needs re-checking.
static inline void pairChanged(int i, int j, int oldVal, int newVal) {
    if ((oldVal > 0) == (newVal > 0)) return;
    for (int k = 0; k < NV; k++) {
        if (!alive[k] || k == i || k == j) continue;
        ctSync(i, j, k);
    }
}

// Removes every currently-tracked triple containing v. MUST be called while alive[v] is
// still true (so the (x,y) candidate scan correctly ranges over v's live neighbours) and
// BEFORE the caller marks v dead or touches any other pair -- see tryMerge.
static void killVertexTriples(int v) {
    for (int x = 0; x < NV; x++) {
        if (!alive[x] || x == v) continue;
        for (int y = x + 1; y < NV; y++) {
            if (!alive[y] || y == v) continue;
            int i = v, j = x, k = y;
            ctCanon(i, j, k);
            ctRemove(i, j, k);
        }
    }
}

// Re-adds every triple containing v that is currently a conflict. MUST be called AFTER
// alive[v] is restored AND every pair touching v holds its pre-merge value again (both
// true once unmerge()'s pair-restore loop has finished) -- see unmerge.
static void reviveVertexTriples(int v) {
    for (int x = 0; x < NV; x++) {
        if (!alive[x] || x == v) continue;
        for (int y = x + 1; y < NV; y++) {
            if (!alive[y] || y == v) continue;
            ctSync(v, x, y);
        }
    }
}

// One-time O(NV^3) build. Called only when the search state resets fresh (new component,
// new IDA* LIMIT restart) -- never from inside the recursive search.
static void rebuildConflictList() {
    ctSz = 0;
    ctPos.clear();
    for (int i = 0; i < NV; i++) for (int j = 0; j < NV; j++) pairConf[i][j] = 0;
    for (int i = 0; i < NV; i++) {
        if (!alive[i]) continue;
        for (int j = i + 1; j < NV; j++) {
            if (!alive[j]) continue;
            for (int k = j + 1; k < NV; k++) {
                if (!alive[k]) continue;
                if ((s[i][j] > 0) + (s[j][k] > 0) + (s[i][k] > 0) == 2) ctInsert(i, j, k);
            }
        }
    }
}

static bool findConflict(int &ou, int &ov, int &ow) {
    if (ctSz == 0) return false;
    int i = ctI[ctSz - 1], j = ctJ[ctSz - 1], k = ctK[ctSz - 1];
    // Recover which vertex is the centre (positive edges to both others) versus the two
    // leaves (the non-edge pair) from the current sign pattern.
    if (s[i][j] <= 0)      { ou = k; ov = i; ow = j; }
    else if (s[i][k] <= 0) { ou = j; ov = i; ow = k; }
    else                   { ou = i; ov = j; ow = k; }
    return true;
}

// Greedy pair-disjoint packing of weighted conflict triples.
//
// The greedy is a single pass in a fixed order and is already a fixpoint for that order:
// residual capacities only decrease, so a second pass in the same order finds nothing.
// The only lever is the order itself -- different orders consume capacity differently and
// every one of them yields a valid bound, so taking the max over several orders is a
// strictly stronger bound. Root measurements: 30->35, 63->70, 134->142, 234->264, which is
// 30-64% of the gap to the optimum and well past what the Lagrangian dual reached.
//
// Making that affordable is a memoization problem, not a budgeting one. The set of conflict
// triples at a node is the same for every order, so it is enumerated and validated ONCE per
// bound call and the orders then permute that list; and residual capacities are reset by
// bumping a stamp rather than by clearing the matrix, the same trick baseline.cpp uses for
// its used-edge array. Restarts therefore cost O(#triples) each instead of O(m^3) + O(m^2).
// Nothing is skipped: gating restarts on a predicted shortfall would throw away exactly the
// ordering that would have produced the pruning bound.
static const int MAXTRIP = 140000;
static int tripU[MAXTRIP], tripV[MAXTRIP], tripW[MAXTRIP], tripOrd[MAXTRIP];

static int g_lbRestarts = 1;         // measured sweet spot: n=21 -49% nodes ~flat time,
                                      // exact015 -52% nodes -33% time, exact021 -54%/-69%.
                                      // 1 reproduces the original single-order bound exactly.
static unsigned g_lbSeed = 2463534242u;

// Reset residual capacities for one greedy pass. A stamped lazy reset (baseline.cpp's
// trick for its used-edge array) was measured here and lost: it trades an O(m^2) clear for
// an O(m^3) branch, and this greedy touches nearly every pair, so the clear is the cheaper
// half. The memoized triple list below is where the real saving is.
static inline void rcReset(const int *act, int m) {
    for (int a = 0; a < m; a++)
        for (int b = a + 1; b < m; b++) {
            int x = act[a], y = act[b];
            rcap[x][y] = rcap[y][x] = iabs(s[x][y]);
        }
}

// ---------------------------------------------------------------------------
// GRASP-style local search on top of the multi-start construction above.
//
// The precursor literature for this bound (Hartung & Hoos 2015; Gottesbueren et al., SEA
// 2020, "Engineering Exact Quasi-Threshold Editing"; and KaPoCE itself, Blaesius et al.,
// SEA 2022) does not use multi-start restarts to strengthen a conflict-packing bound --
// they grow ONE packing via swap-based local search: remove one packed item, try to
// replace it with two unpacked ones, and occasionally do a random single-item replacement
// to escape local optima. That is the actual technique competing with the restarts above,
// and it was not implemented or measured here before. This adds it: after each greedy
// construction (including every multi-start restart), spend a bounded number of local
// moves trying to improve that specific packing before moving on.
//
// The move: pick a currently-packed triple, free its draw, then look ONLY at triples that
// share a pair with it (via a pair -> triple index built once per node, O(m^2) + O(nt), not
// per move) and try to redraw as much residual capacity into them as possible. Accept if the
// refill is >= what was freed (a generalisation of their "replace one with two": weighted
// capacities let a single freed unit be reabsorbed by any number of neighbouring triples,
// not exactly two), else revert. This keeps each move local (bounded candidate count) rather
// than an O(nt) resweep, which is what makes local search cheaper per-iteration than another
// full restart -- the actual advantage the precursor technique has over pure multi-start.
static int tripDrawn[MAXTRIP];
static std::vector<int> pairTri[MAXV][MAXV];
static int g_lsRounds = 4000;         // 0 reproduces the pre-GRASP behaviour exactly
static double g_lsFactor = 10;        // rounds actually run = min(g_lsRounds, nt * g_lsFactor)
static int g_lsMode = 0;              // 0: flood-refill (this session's design); 1: cap refill at 2 candidates, matching Gottesbueren et al.'s replace-one-with-two move
static int g_lsCand[4096];
static long g_lsTried = 0, g_lsAccept = 0, g_lsReject = 0;
static long g_lsCandHist[8];  // accepted moves, bucketed by how many candidates contributed

static void buildPairIndex(const int *act, int m, int nt) {
    for (int a = 0; a < m; a++)
        for (int b = 0; b < m; b++)
            pairTri[act[a]][act[b]].clear();
    for (int t = 0; t < nt; t++) {
        int u = tripU[t], v = tripV[t], w = tripW[t];
        pairTri[u][v].push_back(t); pairTri[v][u].push_back(t);
        pairTri[u][w].push_back(t); pairTri[w][u].push_back(t);
        pairTri[v][w].push_back(t); pairTri[w][v].push_back(t);
    }
}

// Runs g_lsRounds local moves against a packing already recorded in tripDrawn[]/rcap[],
// whose current total value is `bound`. Returns the (possibly improved) bound.
static int localSearch(int nt, int bound, int target) {
    if (nt <= 0) return bound;
    int rounds = g_lsRounds;
    if (g_lsFactor > 0) { int cap = (int)(nt * g_lsFactor); if (cap < rounds) rounds = cap; }
    // Adaptive stop, matching the termination rule KaPoCE uses for its own local search
    // (Blaesius et al., SEA 2022, Section 3.2): stop once the improving-move rate over the
    // run so far drops below 1-in-5, i.e. 5*improving < total. This is a stall detector, not
    // a predictive skip -- it only fires after moves have actually been tried and shown to
    // stop paying off, so it never discards an ordering or a move that would have helped.
    int improving = 0, total = 0;
    for (int it = 0; it < rounds && bound <= target; it++) {
        total++;
        if (total >= 20 && 5 * improving < total) break;
        g_lbSeed ^= g_lbSeed << 13; g_lbSeed ^= g_lbSeed >> 17; g_lbSeed ^= g_lbSeed << 5;
        int t = (int)(g_lbSeed % (unsigned)nt);
        int u = tripU[t], v = tripV[t], w = tripW[t];
        int old = tripDrawn[t];
        if (old > 0) {
            rcap[u][v] += old; rcap[v][u] += old;
            rcap[u][w] += old; rcap[w][u] += old;
            rcap[v][w] += old; rcap[w][v] += old;
            tripDrawn[t] = 0;
        }
        int nc = 0;
        for (size_t i = 0; i < pairTri[u][v].size() && nc < 4096; i++) g_lsCand[nc++] = pairTri[u][v][i];
        for (size_t i = 0; i < pairTri[u][w].size() && nc < 4096; i++) g_lsCand[nc++] = pairTri[u][w][i];
        for (size_t i = 0; i < pairTri[v][w].size() && nc < 4096; i++) g_lsCand[nc++] = pairTri[v][w][i];

        static int touchedIdx[4096], touchedAmt[4096];
        int ntouched = 0, gain = 0;
        // LSMODE=1 caps refill at 2 accepting candidates and 1 unit each, mirroring the
        // discrete "replace one packed item with two new ones" move Gottesbueren et al. (SEA
        // 2020) and KaPoCE (SEA 2022) actually use, instead of flooding every neighbouring
        // triple with as much capacity as it can absorb.
        int candCap = g_lsMode == 1 ? 2 : nc;
        int unitCap = g_lsMode == 1 ? 1 : (1 << 29);
        for (int ci = 0; ci < nc && ntouched < candCap; ci++) {
            int c = g_lsCand[ci];
            if (c == t) continue;
            int cu = tripU[c], cv = tripV[c], cw = tripW[c];
            int a1 = rcap[cu][cv], a2 = rcap[cu][cw], a3 = rcap[cv][cw];
            int mn = a1 < a2 ? a1 : a2;
            if (a3 < mn) mn = a3;
            if (mn > unitCap) mn = unitCap;
            if (mn <= 0) continue;
            tripDrawn[c] += mn;
            rcap[cu][cv] -= mn; rcap[cv][cu] -= mn;
            rcap[cu][cw] -= mn; rcap[cw][cu] -= mn;
            rcap[cv][cw] -= mn; rcap[cw][cv] -= mn;
            gain += mn;
            if (ntouched < 4096) { touchedIdx[ntouched] = c; touchedAmt[ntouched] = mn; ntouched++; }
        }
        g_lsTried++;
        if (gain < old) { g_lsReject++;                          // move did not pay for itself: revert
            for (int i = 0; i < ntouched; i++) {
                int c = touchedIdx[i], d = touchedAmt[i];
                int cu = tripU[c], cv = tripV[c], cw = tripW[c];
                tripDrawn[c] -= d;
                rcap[cu][cv] += d; rcap[cv][cu] += d;
                rcap[cu][cw] += d; rcap[cw][cu] += d;
                rcap[cv][cw] += d; rcap[cw][cv] += d;
            }
            if (old > 0) {
                rcap[u][v] -= old; rcap[v][u] -= old;
                rcap[u][w] -= old; rcap[w][u] -= old;
                rcap[v][w] -= old; rcap[w][v] -= old;
                tripDrawn[t] = old;
            }
        } else {
            g_lsAccept++;
            improving++;
            bound += gain - old;
            g_lsCandHist[ntouched < 7 ? ntouched : 7]++;
        }
    }
    return bound;
}

// ---------------------------------------------------------------------------
// Weighted star growth: extends the P3 packing above into a star packing via the two
// moves Blaesius et al. (SEA 2022, Sec 3.2) describe -- merge two same-centre stars with
// disjoint leaves, or add a single compatible leaf to an existing star -- generalised from
// their unweighted (integer-multiplicity) version to the weighted capacities this solver
// already tracks. A root-level unweighted prototype (scratch/star_test2.cpp) measured
// +6.8% and +8.0% over P3 packing alone on the two hard PACE test instances, INSTANTLY
// (single pass, no restarts) -- more than the 39-second, 256-restart P3-only result. This
// wires the same mechanism into the per-node bound, because a stronger ROOT bound alone was
// already shown not to help hard instances (the search tree is deep, not shallow) -- only a
// per-node bound moves real work.
//
// Weighted move algebra: for two same-centre stars of weight wa, wb with disjoint leaf sets
// La, Lb, let crossCap = min residual capacity over every cross pair (x in La, y in Lb).
// m = min(wa, wb, crossCap) copies can be merged into one (|La|+|Lb|)-leaf star; the bound
// gain is exactly m (derivable from (k-1)*w accounting: gain = m regardless of k, the same
// invariant as the unweighted "+1 per merge"). If m < max(wa,wb) the leftover weight stays
// as a separate star of the original (smaller) shape. Growing a leaf follows the identical
// algebra with crossCap taken over the one new vertex against the centre and every leaf.
// Because both moves only ever consume previously-FREE capacity, gain is never negative --
// no accept/reject bookkeeping is needed, unlike the P3 local search's remove-and-refill.
struct WStar { int center; int leafCnt; int leaves[MAXV]; int weight; bool dead; };
static WStar wstars[4096];
static int wstarCnt;
static int wByCenter[MAXV][512], wByCenterCnt[MAXV];
static int g_starRounds = 20;         // 0 disables star growth entirely (pre-existing behaviour)

static inline bool edgeFree(int x, int y) { return s[x][y] > 0 && rcap[x][y] > 0; }

static void drawPairs(int x, int y, int amt) { rcap[x][y] -= amt; rcap[y][x] -= amt; }

static int newWStar(int center, const int *leaves, int leafCnt, int weight) {
    if (wstarCnt >= 4096) return -1;
    int idx = wstarCnt++;
    WStar &st = wstars[idx];
    st.center = center; st.leafCnt = leafCnt; st.weight = weight; st.dead = false;
    for (int i = 0; i < leafCnt; i++) st.leaves[i] = leaves[i];
    if (wByCenterCnt[center] < 512) wByCenter[center][wByCenterCnt[center]++] = idx;
    return idx;
}

// One merge attempt between two stars sharing a centre. Returns the bound gained.
static int tryMerge(WStar &a, WStar &b) {
    if (a.dead || b.dead || a.weight <= 0 || b.weight <= 0) return 0;
    int crossCap = a.weight < b.weight ? a.weight : b.weight;
    for (int i = 0; i < a.leafCnt && crossCap > 0; i++)
        for (int j = 0; j < b.leafCnt && crossCap > 0; j++) {
            int x = a.leaves[i], y = b.leaves[j];
            if (s[x][y] >= 0) return 0;              // structurally incompatible, no partial credit
            if (rcap[x][y] < crossCap) crossCap = rcap[x][y];
        }
    int m = crossCap;
    if (m <= 0) return 0;
    for (int i = 0; i < a.leafCnt; i++) for (int j = 0; j < b.leafCnt; j++) drawPairs(a.leaves[i], b.leaves[j], m);
    int merged[MAXV], mc = 0;
    for (int i = 0; i < a.leafCnt; i++) merged[mc++] = a.leaves[i];
    for (int i = 0; i < b.leafCnt; i++) merged[mc++] = b.leaves[i];
    newWStar(a.center, merged, mc, m);
    a.weight -= m; if (a.weight == 0) a.dead = true;
    b.weight -= m; if (b.weight == 0) b.dead = true;
    return m;
}

// One grow attempt: try attaching vertex w to star st. Returns the bound gained.
static int tryGrow(WStar &st, int w) {
    if (st.dead || st.weight <= 0) return 0;
    if (w == st.center || !edgeFree(st.center, w)) return 0;
    int cap = st.weight;
    if (rcap[st.center][w] < cap) cap = rcap[st.center][w];
    for (int i = 0; i < st.leafCnt && cap > 0; i++) {
        int y = st.leaves[i];
        if (s[y][w] >= 0) return 0;
        if (rcap[y][w] < cap) cap = rcap[y][w];
    }
    int m = cap;
    if (m <= 0) return 0;
    drawPairs(st.center, w, m);
    for (int i = 0; i < st.leafCnt; i++) drawPairs(st.leaves[i], w, m);
    int grown[MAXV];
    for (int i = 0; i < st.leafCnt; i++) grown[i] = st.leaves[i];
    grown[st.leafCnt] = w;
    newWStar(st.center, grown, st.leafCnt + 1, m);
    st.weight -= m; if (st.weight == 0) st.dead = true;
    return m;
}

// Builds the initial star set directly from the just-completed P3 pack (tripU/V/W/tripDrawn
// for indices [0,nt)), then sweeps merge and grow to a fixpoint (bounded by g_starRounds
// sweeps, and by `target` the same way the P3 local search stops once a prune is decided).
static int starGrow(int nt, int bound, int target, const int *act, int m) {
    if (g_starRounds <= 0) return bound;
    wstarCnt = 0;
    for (int i = 0; i < m; i++) wByCenterCnt[act[i]] = 0;
    for (int t = 0; t < nt; t++) {
        if (tripDrawn[t] <= 0) continue;
        int leaves[2] = { tripV[t], tripW[t] };
        newWStar(tripU[t], leaves, 2, tripDrawn[t]);
    }
    for (int round = 0; round < g_starRounds && bound <= target; round++) {
        bool changed = false;
        for (int ci = 0; ci < m; ci++) {
            int c = act[ci];
            int cnt = wByCenterCnt[c];
            for (int i = 0; i < cnt; i++) {
                if (wstars[wByCenter[c][i]].dead) continue;
                for (int j = i + 1; j < cnt; j++) {
                    if (wstars[wByCenter[c][j]].dead) continue;
                    int g = tryMerge(wstars[wByCenter[c][i]], wstars[wByCenter[c][j]]);
                    if (g > 0) { bound += g; changed = true; }
                }
            }
        }
        for (int idx = 0; idx < wstarCnt; idx++) {
            if (wstars[idx].dead) continue;
            for (int wi = 0; wi < m; wi++) {
                int g = tryGrow(wstars[idx], act[wi]);
                if (g > 0) { bound += g; changed = true; }
            }
        }
        if (!changed) break;
    }
    return bound;
}

// `target` is the value the bound must EXCEED to prune (LIMIT - cur at a search node);
// both the inner pass and the restart loop stop as soon as that is decided.
// Sources tripU/tripV/tripW from the incremental conflict-triple list instead of the old
// O(NV^2) nested-pair discovery scan.
//
// PROFILE=1 measured this function alone costing ~300-500us/call on a 70-vertex real PACE
// instance -- the single largest per-node cost in the whole solver, ahead of the packing
// sweep itself -- because an earlier version ran a full O(#conflicts log #conflicts)
// std::sort here on every node, to reproduce the older O(NV^2) discovery loop's triple
// order bit-for-bit. Only the GROUPING by centre is a real requirement downstream
// (cStart[]/cEnd[] below detect a new group purely by tripU[t-1] != tripU[t]) -- but a
// first attempt at dropping the (v,w) secondary order entirely and bucketing by centre
// only was measured to be a large NET LOSS, not a win: on one real PACE instance, proving
// a fixed LIMIT infeasible went from 313 nodes (original full sort) to 2257 nodes (centre
// grouping only) -- a 7.2x worse search that swamped the per-node speedup, because the
// greedy packing sweep is considerably more order-sensitive than expected, not just "at
// the margin". This version keeps that tie-breaking order EXACTLY (bucket by centre via
// an O(#conflicts+NV) counting pass, then a small std::sort of just each centre's own
// triples by (v,w)) -- identical result to a full sort by (centre,v,w), cheaper only
// because summed per-bucket sorts (O(#conflicts * log(largest bucket))) beat one global
// sort (O(#conflicts * log(#conflicts))) whenever triples spread across many centres
// rather than concentrating in a few, which is the common case away from the root.
struct TripSortKey { int center, v, w; };
static TripSortKey ctSortBuf[MAXTRIP], ctBucketBuf[MAXTRIP];
static int ctBucketCnt[MAXV + 1], ctBucketStart[MAXV + 1];

static int sourceTriplesFromList() {
    int nt = 0;
    for (int t = 0; t < ctSz && nt < MAXTRIP; t++) {
        int i = ctI[t], j = ctJ[t], k = ctK[t];
        int center, v, w;
        if (s[i][j] <= 0)      { center = k; v = i; w = j; }
        else if (s[i][k] <= 0) { center = j; v = i; w = k; }
        else                   { center = i; v = j; w = k; }
        ctSortBuf[nt].center = center; ctSortBuf[nt].v = v; ctSortBuf[nt].w = w;
        nt++;
    }
    for (int c = 0; c <= NV; c++) ctBucketStart[c] = 0;
    for (int t = 0; t < nt; t++) ctBucketStart[ctSortBuf[t].center + 1]++;
    for (int c = 1; c <= NV; c++) ctBucketStart[c] += ctBucketStart[c - 1];
    for (int c = 0; c <= NV; c++) ctBucketCnt[c] = ctBucketStart[c];
    for (int t = 0; t < nt; t++) {
        int slot = ctBucketCnt[ctSortBuf[t].center]++;
        ctBucketBuf[slot] = ctSortBuf[t];
    }
    for (int c = 0; c < NV; c++) {
        int lo = ctBucketStart[c], hi = ctBucketStart[c + 1];
        if (hi - lo > 1)
            std::sort(ctBucketBuf + lo, ctBucketBuf + hi, [](const TripSortKey &a, const TripSortKey &b) {
                return a.v != b.v ? a.v < b.v : a.w < b.w;
            });
    }
    for (int t = 0; t < nt; t++) { tripU[t] = ctBucketBuf[t].center; tripV[t] = ctBucketBuf[t].v; tripW[t] = ctBucketBuf[t].w; tripDrawn[t] = 0; }
    return nt;
}

// Resets residual capacities for only the pairs the given triples actually touch. Cheaper
// than the full O(m^2) rcReset when #conflicts is small (the common deep-in-tree case);
// picking between them is done by the caller based on which is cheaper for this call.
static inline void rcResetTriples(int nt) {
    for (int t = 0; t < nt; t++) {
        int u = tripU[t], v = tripV[t], w = tripW[t];
        rcap[u][v] = rcap[v][u] = iabs(s[u][v]);
        rcap[u][w] = rcap[w][u] = iabs(s[u][w]);
        rcap[v][w] = rcap[w][v] = iabs(s[v][w]);
    }
}

// Per-node phase timing, gated by PROFILE=1: where lowerBound() -- called at nearly
// every search node -- actually spends its time. Accumulated in main()'s clock() ticks,
// not chrono, to keep this near-zero-cost when PROFILE is unset (a single global check).
static bool g_profile = false;
static long long g_profSource = 0, g_profReset = 0, g_profSweep = 0, g_profLS = 0, g_profStar = 0, g_profRestarts = 0;
static long g_profCalls = 0;

static int lowerBound(int target) {
    using clk = std::chrono::steady_clock;
    clk::time_point t0, t1;
    int act[MAXV], m = 0;
    for (int i = 0; i < NV; i++) if (alive[i]) act[m++] = i;

    static int cStart[MAXV], cEnd[MAXV], cOrd[MAXV], actPos[MAXV];
    if (g_profile) { g_profCalls++; t0 = clk::now(); }
    int nt = sourceTriplesFromList();
    if (g_profile) { t1 = clk::now(); g_profSource += std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count(); t0 = t1; }
    // Dynamically pick whichever reset is cheaper for this call: a triple-based reset
    // touches 3 pairs per triple (with redundancy when pairs repeat across triples, so the
    // true cost is <= 3*nt but never more), a full reset touches every alive pair once.
    // Measured that always preferring the triple-based reset backfires on dense/early
    // instances where 3*nt exceeds the full reset's O(m^2), hence the comparison here
    // rather than a blanket switch.
    if (3 * nt < m * m / 2) rcResetTriples(nt); else rcReset(act, m);
    if (g_profile) { t1 = clk::now(); g_profReset += std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count(); t0 = t1; }

    for (int a = 0; a < m; a++) actPos[act[a]] = a;
    for (int a = 0; a < m; a++) { cStart[a] = 0; cEnd[a] = 0; }
    int bound = 0;
    for (int t = 0; t < nt; t++) {
        int u = tripU[t], v = tripV[t], w = tripW[t];
        int a = actPos[u];
        if (t == 0 || tripU[t - 1] != u) cStart[a] = t;
        cEnd[a] = t + 1;
        int a1 = rcap[u][v]; if (a1 <= 0) continue;
        int a2 = rcap[u][w]; if (a2 <= 0) continue;
        int a3 = rcap[v][w]; if (a3 <= 0) continue;
        int mn = a1 < a2 ? a1 : a2;
        if (a3 < mn) mn = a3;
        bound += mn;
        tripDrawn[t] = mn;
        rcap[u][v] -= mn; rcap[v][u] -= mn;
        rcap[u][w] -= mn; rcap[w][u] -= mn;
        rcap[v][w] -= mn; rcap[w][v] -= mn;
        if (bound > target) { if (g_profile) { t1 = clk::now(); g_profSweep += std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count(); } return bound; }      // decided; the rest of the list is unused
    }
    int best = bound;
    if (g_profile) { t1 = clk::now(); g_profSweep += std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count(); t0 = t1; }
    if (nt >= MAXTRIP) return best;
    // With a live incremental star packing the star bound is the node's real bound and
    // this P3 bound is only a cheap first filter: its own local search / star growth /
    // restarts cost ~6 s per 1600 nodes on exact099 for ~10% fewer nodes. Root-phase
    // calls (no live packing) keep them.
    if (g_sbLive) return best;
    if (g_lsRounds > 0) {
        buildPairIndex(act, m, nt);
        bound = localSearch(nt, bound, target);
        if (bound > best) best = bound;
    }
    if (g_profile) { t1 = clk::now(); g_profLS += std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count(); t0 = t1; }
    if (g_starRounds > 0 && best <= target) {
        int sb = starGrow(nt, best, target, act, m);
        if (sb > best) best = sb;
    }
    if (g_profile) { t1 = clk::now(); g_profStar += std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count(); t0 = t1; }
    if (best > target) return best;

    for (int a = 0; a < m; a++) cOrd[a] = a;
    for (int r = 1; r < g_lbRestarts; r++) {
        // Shuffle the CENTRE order only. The greedy's strength is that every triple sharing
        // a centre is consumed together; a fully random triple order fragments residual
        // capacity and measured markedly worse (69k vs 51k nodes at K=4), while permuting
        // whole centre blocks keeps that structure and still explores m! orders.
        for (int i = m - 1; i > 0; i--) {
            g_lbSeed ^= g_lbSeed << 13; g_lbSeed ^= g_lbSeed >> 17; g_lbSeed ^= g_lbSeed << 5;
            int j = (int)(g_lbSeed % (unsigned)(i + 1));
            int t = cOrd[i]; cOrd[i] = cOrd[j]; cOrd[j] = t;
        }
        rcReset(act, m);
        int bnd = 0;
        for (int i = 0; i < nt; i++) tripDrawn[i] = 0;
        for (int ci = 0; ci < m && bnd <= target; ci++) {
            int blk = cOrd[ci];
            for (int t = cStart[blk]; t < cEnd[blk]; t++) {
                int u = tripU[t], v = tripV[t], w = tripW[t];
                int a1 = rcap[u][v]; if (a1 <= 0) continue;
                int a2 = rcap[u][w]; if (a2 <= 0) continue;
                int a3 = rcap[v][w]; if (a3 <= 0) continue;
                int mn = a1 < a2 ? a1 : a2;
                if (a3 < mn) mn = a3;
                bnd += mn;
                tripDrawn[t] = mn;
                rcap[u][v] -= mn; rcap[v][u] -= mn;
                rcap[u][w] -= mn; rcap[w][u] -= mn;
                rcap[v][w] -= mn; rcap[w][v] -= mn;
                if (bnd > target) break;
            }
        }
        if (g_lsRounds > 0 && bnd <= target) bnd = localSearch(nt, bnd, target);
        if (bnd > best) best = bnd;
        if (best > target) break;
    }
    if (g_profile) { t1 = clk::now(); g_profRestarts += std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count(); }
    return best;
}

// Contract v into u.  Returns the cost paid, or -1 if the pair cannot be merged.
static int tryMerge(int u, int v, int *saved) {
    if (s[u][v] <= -INF) return -1;
    for (int w = 0; w < NV; w++) {
        if (!alive[w] || w == u || w == v) continue;
        int a = s[u][w], b = s[v][w];
        if ((a >= INF && b <= -INF) || (a <= -INF && b >= INF)) return -1;
    }
    int cost = s[u][v] < 0 ? -s[u][v] : 0;
    for (int w = 0; w < NV; w++) saved[w] = s[u][w];
    // v's triples must be removed while v is still alive (killVertexTriples needs to see
    // it as a live neighbour of itself's own candidate scan) and BEFORE any pair below is
    // touched -- then v is marked dead so the pairChanged calls in the loop below, whose
    // own third-vertex scan iterates only alive vertices, naturally skip v without needing
    // an explicit exclusion (v's triples are already gone).
    killVertexTriples(v);
    alive[v] = false;
    for (int w = 0; w < NV; w++) {
        if (!alive[w] || w == u || w == v) continue;
        int a = s[u][w], b = s[v][w], nv;
        if (a >= INF || b >= INF) {
            nv = INF;
            if (a < INF && a < 0) cost += -a;
            if (b < INF && b < 0) cost += -b;
        } else if (a <= -INF || b <= -INF) {
            nv = -INF;
            if (a > -INF && a > 0) cost += a;
            if (b > -INF && b > 0) cost += b;
        } else {
            nv = a + b;
            if ((a > 0) != (b > 0)) cost += (iabs(a) < iabs(b) ? iabs(a) : iabs(b));
        }
        int old = s[u][w];
        s[u][w] = s[w][u] = nv;
        pairChanged(u, w, old, nv);
    }
    return cost;
}

static void unmerge(int u, int v, const int *saved) {
    // v stays dead through this loop (mirrors tryMerge: pairChanged's scans must not see
    // v until its own pairs are back to their pre-merge values, which is what
    // reviveVertexTriples below assumes).
    for (int w = 0; w < NV; w++) {
        if (w == u) continue;
        int old = s[u][w], nv = saved[w];
        s[u][w] = saved[w]; s[w][u] = saved[w];
        if (alive[w] && w != v) pairChanged(u, w, old, nv);
    }
    s[u][u] = 0;
    alive[v] = true;
    // s[v][*] was never touched by the merge or anything in the subtree below it (v was
    // dead throughout, so nothing could reference it), so it already holds its pre-merge
    // values -- reviveVertexTriples can safely resync straight from current s[][].
    reviveVertexTriples(v);
}

// ---------------------------------------------------------------------------
// Parameter-independent data reduction (Boecker, Briesemeister, Bui, Truss 2009,
// "Going weighted"). These are the rules the merge-based FPT algorithm is designed
// around and which this solver was missing entirely. They matter far more deeper in
// the tree than at the root: on an unweighted input every |s| is 1 and almost nothing
// fires, but every merge sums weights together, so the contracted instances the search
// actually spends its time on are exactly where the rules bite.
//
// Sums below range over vertices w that are alive and outside {u,v}:
//   ppos[u] = sum of max(0, s(u,w))     pabs[u] = sum of |s(u,w)|
// A forbidden pair contributes 0 to ppos and INF to pabs, so it can only ever stop a
// rule from firing, never cause a wrong one -- safe in the conservative direction.
//
//   heavy non-edge   s(u,v) <= 0 and -s(u,v) >= ppos[u]            -> forbid (u,v), free
//   heavy edge, one  s(u,v) >= pabs[u] - s(u,v)                    -> merge  (u,v)
//   heavy edge, both s(u,v) >= (ppos[u]-s) + (ppos[v]-s)           -> merge  (u,v)
//
// Every change is trailed so the branch undo can restore the parent state exactly.

static int g_reduce = 0;              // bitmask: 1 heavy non-edge, 2 heavy edge single, 4 heavy edge both
static long g_redForbid = 0, g_redMerge = 0;

struct RedOp { int kind; int u, v, aux; };   // kind 0: pair value change (aux = old value)
                                             // kind 1: merge (aux = offset into redPool)
static std::vector<RedOp> redLog;
static std::vector<int> redPool;             // saved s-rows, MAXV ints per merge

static void undoReduce(size_t logMark, size_t poolMark) {
    while (redLog.size() > logMark) {
        RedOp op = redLog.back();
        redLog.pop_back();
        if (op.kind == 1) unmerge(op.u, op.v, &redPool[op.aux]);
        else {
            int old = s[op.u][op.v];
            s[op.u][op.v] = op.aux; s[op.v][op.u] = op.aux;
            pairChanged(op.u, op.v, old, op.aux);
        }
    }
    redPool.resize(poolMark);
}

// Applies the enabled rules to a fixpoint. Returns the edit cost the forced merges paid,
// or -1 if the instance is infeasible.
static int reduce() {
    static int act[MAXV];
    static long long ppos[MAXV], pabs[MAXV];
    int total = 0;
    bool changed = true;
    while (changed) {
        changed = false;
        int m = 0;
        for (int i = 0; i < NV; i++) if (alive[i]) act[m++] = i;
        for (int a = 0; a < m; a++) {
            int u = act[a];
            long long p = 0, q = 0;
            for (int b = 0; b < m; b++) {
                if (b == a) continue;
                int x = s[u][act[b]];
                if (x > 0) p += x;
                q += iabs(x);
            }
            ppos[u] = p; pabs[u] = q;
        }
        for (int a = 0; a < m && !changed; a++) {
            for (int b = a + 1; b < m && !changed; b++) {
                int u = act[a], v = act[b], x = s[u][v];
                if (x <= -INF || x >= INF) continue;
                if (x <= 0) {
                    if (!(g_reduce & 1)) continue;
                    // ppos[] already excludes this pair: s(u,v) <= 0 contributes nothing to it.
                    if ((long long)(-x) >= ppos[u] || (long long)(-x) >= ppos[v]) {
                        redLog.push_back({0, u, v, x});
                        s[u][v] = s[v][u] = -INF;
                        pairChanged(u, v, x, -INF);   // both non-positive: this is a no-op, kept for consistency
                        g_redForbid++; changed = true;
                    }
                } else {
                    bool one  = (g_reduce & 2) && 2LL * x >= pabs[u];
                    bool one2 = (g_reduce & 2) && 2LL * x >= pabs[v];
                    bool both = (g_reduce & 4) && 3LL * x >= ppos[u] + ppos[v];
                    if (!(one || one2 || both)) continue;
                    size_t off = redPool.size();
                    redPool.resize(off + MAXV);
                    int cost = tryMerge(u, v, &redPool[off]);
                    if (cost < 0) { redPool.resize(off); return -1; }
                    redLog.push_back({1, u, v, (int)off});
                    total += cost;
                    g_redMerge++; changed = true;
                }
            }
        }
    }
    return total;
}

// ---------------------------------------------------------------------------
// Root phase, modelled on KaPoCE's ExactSolver::solve (external/kapoce/.../exact/solver.cpp):
// an UPPER bound from a clustering heuristic, then forced choices run to a fixpoint with
// that upper bound as the budget, before any branching. On PACE exact033 (70 vertices)
// KaPoCE's verbose log shows this alone takes the instance to n=1 with gap 0 and
// "branching nodes: 0" -- it never searches. startrail had neither piece: no upper bound
// at all (the driver doubled its way up from the lower bound) and no budgeted forcing.

// Cost of a clustering under s[][]: same-cluster non-edges pay -s, cross-cluster edges pay s.
// Greedy agglomeration (merge the two clusters with the largest positive total affinity
// while any exists) followed by vertex-move local search (move a vertex to the cluster it
// has the highest total affinity with, including a fresh singleton, until no move improves),
// with `restarts` random vertex orders. Deliberately simple next to KaPoCE's 200-repetition
// label-propagation refiner; a UB within a few percent already drives forcing hard.
static int ubCluster[MAXV], ubBestCluster[MAXV];
static long long ubAff[MAXV][MAXV];             // ubAff[v][c] = sum of s[v][x] over x in cluster c
static unsigned ubSeed = 0x9E3779B9u;

static long long clusteringCost(const int *act, int m, const int *cl) {
    long long cost = 0;
    for (int a = 0; a < m; a++)
        for (int b = a + 1; b < m; b++) {
            int u = act[a], v = act[b], w = s[u][v];
            if (cl[u] == cl[v]) { if (w < 0) cost += (w <= -INF ? (long long)INF : -w); }
            else                { if (w > 0) cost += (w >= INF ? (long long)INF : w); }
        }
    return cost;
}

static bool ubLive[MAXV];
static inline long long ubW(int x, int v) { int w = s[x][v]; return w >= INF ? (long long)INF : (w <= -INF ? -(long long)INF : w); }
static inline unsigned ubRnd() { ubSeed ^= ubSeed << 13; ubSeed ^= ubSeed >> 17; ubSeed ^= ubSeed << 5; return ubSeed; }

// Rebuild ubAff[][]/ubLive[] from the current ubCluster[] labels.
static void ubRecompute(const int *act, int m) {
    for (int a = 0; a < m; a++) { ubLive[act[a]] = false; for (int b = 0; b < m; b++) ubAff[act[a]][act[b]] = 0; }
    for (int a = 0; a < m; a++) {
        int v = act[a]; ubLive[ubCluster[v]] = true;
        for (int b = 0; b < m; b++) { int x = act[b]; if (x != v) ubAff[x][ubCluster[v]] += ubW(x, v); }
    }
}

// Vertex-move local search: move each vertex to the cluster it has the highest total
// affinity with (a fresh singleton counts as 0), in a random order, until no move improves.
static void ubLocalSearch(const int *act, int m) {
    static int order[MAXV];
    for (int a = 0; a < m; a++) order[a] = act[a];
    for (int i = m - 1; i > 0; i--) { int j = (int)(ubRnd() % (unsigned)(i + 1)); int t = order[i]; order[i] = order[j]; order[j] = t; }
    bool improved = true; int sweeps = 0;
    while (improved && sweeps++ < 100) {
        checkTime();
        improved = false;
        for (int a = 0; a < m; a++) {
            int v = order[a], cv = ubCluster[v];
            long long bestA = ubAff[v][cv]; int bestC = cv;
            for (int b = 0; b < m; b++) { int c = act[b]; if (!ubLive[c] || c == cv) continue; if (ubAff[v][c] > bestA) { bestA = ubAff[v][c]; bestC = c; } }
            if (0 > bestA && !ubLive[v]) { bestA = 0; bestC = v; }
            if (bestC == cv) continue;
            for (int q = 0; q < m; q++) { int x = act[q]; if (x == v) continue; long long w = ubW(x, v); ubAff[x][cv] -= w; ubAff[x][bestC] += w; }
            ubCluster[v] = bestC;
            ubLive[bestC] = true;
            bool empty = true; for (int q = 0; q < m; q++) if (ubCluster[act[q]] == cv) { empty = false; break; }
            if (empty) ubLive[cv] = false;
            improved = true;
        }
    }
}

// Iterated local search: greedy agglomeration + vertex moves for the first solution, then
// repeatedly perturb the best clustering (re-home a random ~1/8 of the vertices), re-run
// the vertex moves, and keep the result when it is no worse. Plain random restarts of the
// agglomeration were measured to converge to the same basin every time (439 on exact033,
// optimum 432, for 8/32/128 restarts alike); perturbing the incumbent is what escapes it.
static int upperBoundHeuristic(int restarts) {
    int act[MAXV], m = 0;
    for (int i = 0; i < NV; i++) if (alive[i]) act[m++] = i;
    if (m == 0) return 0;
    // Greedy agglomeration from singletons. Cluster ids are vertex ids of a representative.
    // clAff[c1][c2] = total affinity between clusters, kept incrementally so each merge step
    // is an O(#clusters^2) scan plus O(#clusters) updates -- O(m^3) overall. The earlier
    // version re-summed cluster membership per pair per step (O(m^4)): 46s at m=620.
    static long long clAff[MAXV][MAXV];
    for (int a = 0; a < m; a++) ubCluster[act[a]] = act[a];
    ubRecompute(act, m);
    for (int a = 0; a < m; a++) for (int b = 0; b < m; b++) clAff[act[a]][act[b]] = ubAff[act[a]][act[b]];
    while (true) {
        checkTime();
        long long bestGain = 0; int bi = -1, bj = -1;
        for (int a = 0; a < m; a++) {
            int c1 = act[a]; if (!ubLive[c1]) continue;
            for (int b = a + 1; b < m; b++) {
                int c2 = act[b]; if (!ubLive[c2]) continue;
                if (clAff[c1][c2] > bestGain) { bestGain = clAff[c1][c2]; bi = c1; bj = c2; }
            }
        }
        if (bi < 0) break;
        for (int q = 0; q < m; q++) if (ubCluster[act[q]] == bj) ubCluster[act[q]] = bi;
        for (int q = 0; q < m; q++) { ubAff[act[q]][bi] += ubAff[act[q]][bj]; ubAff[act[q]][bj] = 0; }
        for (int q = 0; q < m; q++) { int c = act[q]; clAff[bi][c] += clAff[bj][c]; clAff[c][bi] += clAff[c][bj]; clAff[bj][c] = 0; clAff[c][bj] = 0; }
        clAff[bi][bi] = 0;
        ubLive[bj] = false;
    }
    ubLocalSearch(act, m);
    long long best = clusteringCost(act, m, ubCluster);
    for (int a = 0; a < m; a++) ubBestCluster[act[a]] = ubCluster[act[a]];
    for (int r = 1; r < restarts; r++) {
        for (int a = 0; a < m; a++) ubCluster[act[a]] = ubBestCluster[act[a]];
        int kick = m / 8 < 2 ? 2 : m / 8;
        for (int k = 0; k < kick; k++) {
            int v = act[ubRnd() % (unsigned)m];
            int t = act[ubRnd() % (unsigned)m];
            ubCluster[v] = (ubRnd() % 4 == 0) ? v : ubCluster[t];   // sometimes a fresh singleton, usually join another vertex's cluster
        }
        ubRecompute(act, m);
        ubLocalSearch(act, m);
        long long cost = clusteringCost(act, m, ubCluster);
        if (cost <= best) { best = cost; for (int a = 0; a < m; a++) ubBestCluster[act[a]] = ubCluster[act[a]]; }
    }
    return best >= INF ? INF : (int)best;
}

// ---------------------------------------------------------------------------
// Star-packing lower bound with local search, after KaPoCE's star_bound.cpp (Gottesbueren
// et al.). Measured on the unreduced instances this is THE gap to KaPoCE: their raw star
// bound is 428/268/1412 on exact033/107/125 (optima 432/274/1413) against 384/241/1355 for
// our P3-packing + LS + star growth -- within 1-6 of the optimum, which is what lets their
// budgeted forced choices collapse the whole instance at the root with zero branching.
//
// Model: a star is a centre c with leaves L (|L| >= 2), every (c,l) a free edge and every
// (l,l') a free non-edge; it certifies |L|-1 edits and consumes one unit of residual
// capacity on each of its pairs. Weighted pairs are handled as multiplicity: rcap[][] holds
// the remaining units, a pair is "free" while rcap > 0 (INF pairs have ~unlimited units),
// and the same star may be added more than once. Construction: vertices in decreasing
// degree; for each, greedily colour the conflict graph of its free neighbours (two
// neighbours conflict when they are adjacent or their pair is spent) and turn every colour
// class of size >= 2 into a star. Local search on each star in random order: merge with a
// compatible same-centre star (+1), else drop a leaf and try to refill the freed pairs
// with TWO candidates (P3s or extensions of existing stars) for a net +1, else replace with
// one candidate (a plateau move; 80% the candidate whose pairs sit in the fewest conflicts
// so popular pairs stay available, 20% random). Rounds continue while
// 5*improvements >= rounds. Soundness: a star packing is a set of pair-disjoint (per
// capacity unit) structures each needing >= |L|-1 edits, so the sum is a valid lower bound.

static long g_fcInfeasible = 0;
struct SStar { int c; std::vector<int> L; int w; bool dead; };   // w = multiplicity (units)
static std::vector<SStar> sbStars;
static std::vector<int> sbAtC[MAXV];
static std::vector<int> sbAtL[MAXV];    // live stars in which the vertex is a LEAF
static std::unordered_map<unsigned long long, int> sbIndex;   // hash(c, sorted leaves) -> slot of the live star (verified on lookup)
static int sbUse[MAXV][MAXV];           // units of each pair currently consumed by stars
static int srcap[MAXV][MAXV];           // residual capacity |s| - sbUse, the star packing's own (rcap belongs to the P3 packing)
static int sbBound;
static unsigned sbSeed = 0x2545F491u;
static long long g_sbWork = 0;         // deterministic work counter: candidates generated + feasibility checks
static long long g_sbWorkCap = 60000000LL;    // SBWORK (millions): local-search work budget per starBoundLS call; 0 = wall-clock cap instead. Swept 200/150/120/90/60/40: 60 best (more, cheaper forcing rounds beat fewer expensive ones; 40 loses exact199, which needs ~55M to reach LB==UB)
static int g_sbHelpClose = 3;      // SBCLOSE: refill through the endpoints' free edges when a probe lands within this of the budget (0 = off)
static int g_sbCandK = 24;         // SBCANDK: candidates kept per freed pair in the refill (0 = unlimited)
static inline unsigned sbRnd() { sbSeed ^= sbSeed << 13; sbSeed ^= sbSeed >> 17; sbSeed ^= sbSeed << 5; return sbSeed; }
static inline bool sbEF(int u, int v) { return s[u][v] > 0 && srcap[u][v] > 0; }   // free edge
static inline bool sbNF(int u, int v) { return s[u][v] < 0 && srcap[u][v] > 0; }   // free non-edge

static void sbAssertSum(const char *where) {
    static bool on = getenv("SBCHECK") != nullptr;
    if (!on) return;
    int sum = 0; for (size_t i = 0; i < sbStars.size(); i++) if (!sbStars[i].dead) sum += ((int)sbStars[i].L.size() - 1) * sbStars[i].w;
    if (sum != sbBound) { fprintf(stderr, "SBASSERT %s: sum=%d sbBound=%d stars=%zu\n", where, sum, sbBound, sbStars.size()); exit(9); }
}

// Order-independent hash of (c, {L}): centre mixed in separately, leaves as a commutative
// sum of per-leaf mixes, so no sort is needed. A lookup verifies the slot's leaf set before
// trusting it (sbSame), so a collision only costs a missed merge, never a wrong merge.
static inline unsigned long long sbMix(unsigned long long x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static inline unsigned long long sbKey(int c, const std::vector<int> &L) {
    unsigned long long h = sbMix((unsigned long long)c * 0x9E3779B97F4A7C15ULL + 12345);
    for (size_t i = 0; i < L.size(); i++) h += sbMix((unsigned long long)L[i] * 0x9E3779B97F4A7C15ULL + 777) * 0x100000001B3ULL;
    return h ^ ((unsigned long long)L.size() << 56);
}
static inline bool sbSame(const SStar &S, int c, const std::vector<int> &L) {
    if (S.c != c || S.L.size() != L.size()) return false;
    for (size_t i = 0; i < L.size(); i++) { bool f = false; for (size_t j = 0; j < S.L.size(); j++) if (S.L[j] == L[i]) { f = true; break; } if (!f) return false; }
    return true;
}

// Weighted stars, as in KaPoCE: one slot per DISTINCT star with a multiplicity w. Every
// unit consumes one unit of residual capacity on each of the star's pairs and certifies
// |L|-1 edits. The earlier one-slot-per-unit version made the local search visit every
// unit of a heavy star separately every round: on a 40-vertex weighted instance after
// root merges that was 1384 unit-stars and 7.7 s of local search for a bound the weighted
// version reaches in a fraction of the rounds.
//
// Slots are append-only and a star that drops to w=0 stays in its slot (dead, data
// intact) so units can be given back to it AT THE SAME INDEX by sbRestore -- that is
// what keeps outstanding indices (a caller's current star, or an earlier candidate in an
// apply/unapply chain) valid; re-adding under a fresh index was the source of a
// remove-of-dead-star double count that made the bound unsound (13 on an OPT=12 graph).
struct SbKill { int slot, units; };   // journal entry: signed unit delta applied to a slot
static std::vector<SbKill> sbJournal;
static bool g_sbTrack = false;           // journal every unit change (on during search trials only)
static void sbRestore(int idx, int units) {
    if (g_sbTrack) sbJournal.push_back({idx, units});
    SStar &S = sbStars[idx];
    int c = S.c;
    for (size_t i = 0; i < S.L.size(); i++) {
        int l = S.L[i];
        srcap[c][l] -= units; srcap[l][c] -= units; sbUse[c][l] += units; sbUse[l][c] += units;
        for (size_t j = i + 1; j < S.L.size(); j++) { int q = S.L[j]; srcap[l][q] -= units; srcap[q][l] -= units; sbUse[l][q] += units; sbUse[q][l] += units; }
    }
    sbBound += ((int)S.L.size() - 1) * units;
    if (S.dead) {
        S.dead = false;
        sbAtC[c].push_back(idx);
        for (size_t i = 0; i < S.L.size(); i++) sbAtL[S.L[i]].push_back(idx);
        sbIndex[sbKey(c, S.L)] = idx;
    }
    S.w += units;
    sbAssertSum("after sbRestore");
}

// Units the star could still take: the smallest residual capacity over its pairs.
static int sbCapacity(int c, const std::vector<int> &L) {
    int cap = INF;
    for (size_t i = 0; i < L.size(); i++) {
        if (srcap[c][L[i]] < cap) cap = srcap[c][L[i]];
        for (size_t j = i + 1; j < L.size(); j++) if (srcap[L[i]][L[j]] < cap) cap = srcap[L[i]][L[j]];
    }
    return cap;
}

// Adds `units` of star (c,L); units < 0 means "as many as the pairs allow" (KaPoCE's
// default add_star weight). Merges into the existing live slot for the same star if any.
static int sbAdd(int c, const std::vector<int> &L, int units = -1) {
    if (units < 0) units = sbCapacity(c, L);
    if (units <= 0) units = 1;                    // caller guarantees validity; never add zero units
    unsigned long long key = sbKey(c, L);
    auto it = sbIndex.find(key);
    int idx;
    if (it != sbIndex.end() && !sbStars[it->second].dead && sbSame(sbStars[it->second], c, L)) idx = it->second;
    else { idx = (int)sbStars.size(); sbStars.push_back({c, L, 0, true}); }
    sbRestore(idx, units);
    return idx;
}

static const char *g_sbWhere = "?";
// Removes `units` of a star (default 1); returns the units actually removed.
static int sbRemove(int idx, int units = 1) {
    SStar &S = sbStars[idx];
    int c = S.c;
    if (S.dead) { fprintf(stderr, "SBDEAD remove of dead star idx=%d at %s (c=%d |L|=%zu)\n", idx, g_sbWhere, c, S.L.size()); if (getenv("SBCHECK")) exit(9); return 0; }
    if (units > S.w) units = S.w;
    if (g_sbTrack) sbJournal.push_back({idx, -units});
    for (size_t i = 0; i < S.L.size(); i++) {
        int l = S.L[i];
        srcap[c][l] += units; srcap[l][c] += units; sbUse[c][l] -= units; sbUse[l][c] -= units;
        for (size_t j = i + 1; j < S.L.size(); j++) { int q = S.L[j]; srcap[l][q] += units; srcap[q][l] += units; sbUse[l][q] -= units; sbUse[q][l] -= units; }
    }
    sbBound -= ((int)S.L.size() - 1) * units;
    S.w -= units;
    if (S.w == 0) {
        S.dead = true;
        std::vector<int> &v = sbAtC[c];
        for (size_t i = 0; i < v.size(); i++) if (v[i] == idx) { v[i] = v.back(); v.pop_back(); break; }
        for (size_t t = 0; t < S.L.size(); t++) { std::vector<int> &w = sbAtL[S.L[t]]; for (size_t i = 0; i < w.size(); i++) if (w[i] == idx) { w[i] = w.back(); w.pop_back(); break; } }
        sbIndex.erase(sbKey(c, S.L));
    }
    sbAssertSum("after sbRemove");
    return units;
}

static bool sbValid(int c, const std::vector<int> &L) {
    for (size_t i = 0; i < L.size(); i++) {
        if (L[i] == c || !sbEF(c, L[i])) return false;
        for (size_t j = i + 1; j < L.size(); j++) if (L[i] == L[j] || !sbNF(L[i], L[j])) return false;
    }
    return true;
}

// A candidate structure that would use pair (p,q): a fresh P3 (kind 0) or an extension of
// live star `idx` by leaf `ext` (kind 1). `shared` = conflicts through its new pairs.
struct SCand { int kind, c, idx, ext; int a, b; int shared; };

static int sbShared(int x, int y) { return pairConf[x][y]; }

static void sbCandidates(int p, int q, const int *act, int m, std::vector<SCand> &out) {
    g_sbWork += m;
    if (sbEF(p, q)) {
        for (int i = 0; i < m; i++) {
            int y = act[i]; if (y == p || y == q) continue;
            if (sbEF(p, y) && sbNF(q, y)) out.push_back({0, p, -1, -1, q, y, sbShared(p, q) + sbShared(p, y) + sbShared(q, y)});
            if (sbEF(q, y) && sbNF(p, y)) out.push_back({0, q, -1, -1, p, y, sbShared(p, q) + sbShared(q, y) + sbShared(p, y)});
        }
        for (int side = 0; side < 2; side++) {
            int c = side ? q : p, ext = side ? p : q;
            for (size_t k = 0; k < sbAtC[c].size(); k++) {
                int idx = sbAtC[c][k]; const SStar &S = sbStars[idx];
                bool ok = true; int sh = sbShared(c, ext);
                for (size_t t = 0; t < S.L.size() && ok; t++) { if (S.L[t] == ext || !sbNF(ext, S.L[t])) ok = false; else sh += sbShared(ext, S.L[t]); }
                if (ok) out.push_back({1, c, idx, ext, -1, -1, sh});
            }
        }
    } else if (sbNF(p, q)) {
        for (int i = 0; i < m; i++) {
            int y = act[i]; if (y == p || y == q) continue;
            if (sbEF(y, p) && sbEF(y, q)) out.push_back({0, y, -1, -1, p, q, sbShared(y, p) + sbShared(y, q) + sbShared(p, q)});
        }
        for (int side = 0; side < 2; side++) {
            int ext = side ? q : p, ex = side ? p : q;    // extend a star that already has `ex` as a leaf by `ext`
            for (size_t k = 0; k < sbAtL[ex].size(); k++) {
                int idx = sbAtL[ex][k]; const SStar &S = sbStars[idx];
                int c = S.c; if (c == ext || !sbEF(c, ext)) continue;
                bool ok = true; int sh = sbShared(c, ext);
                for (size_t t = 0; t < S.L.size() && ok; t++) { if (S.L[t] == ext || !sbNF(ext, S.L[t])) ok = false; else sh += sbShared(ext, S.L[t]); }
                if (ok) out.push_back({1, c, idx, ext, -1, -1, sh});
            }
        }
    }
}

static bool sbCanAdd(const SCand &C) {
    g_sbWork++;
    if (C.kind == 0) return C.a != C.b && C.a != C.c && C.b != C.c && sbEF(C.c, C.a) && sbEF(C.c, C.b) && sbNF(C.a, C.b);
    const SStar &S = sbStars[C.idx];
    if (S.dead || S.c != C.c || !sbEF(C.c, C.ext)) return false;
    for (size_t t = 0; t < S.L.size(); t++) if (S.L[t] == C.ext || !sbNF(C.ext, S.L[t])) return false;
    return true;
}

// Applies a candidate at full available capacity; returns the new star's index and the
// units added. For an extension ONE unit of the base star is taken (its slot keeps the
// data) so sbUnapply can give it back in place.
static int sbApply(const SCand &C, int *units) {
    if (C.kind == 0) { std::vector<int> L = {C.a, C.b}; int before = sbBound; int idx = sbAdd(C.c, L); *units = (sbBound - before); return idx; }
    std::vector<int> L = sbStars[C.idx].L; L.push_back(C.ext);
    g_sbWhere = "apply-ext"; sbRemove(C.idx, 1);
    int before = sbBound;
    int idx = sbAdd(C.c, L);
    *units = (sbBound - before) / ((int)L.size() - 1);
    return idx;
}

static void sbUnapply(const SCand &C, int newIdx, int units) {
    g_sbWhere = "unapply"; sbRemove(newIdx, units);
    if (C.kind == 1) sbRestore(C.idx, 1);
}

static void sbTryImprove(int idx, const int *act, int m) {
    if (sbStars[idx].dead) return;
    sbAssertSum("enter tryImprove");
    int c = sbStars[idx].c;
    // 1. merge with a compatible star at the same centre
    {
        std::vector<int> others = sbAtC[c];
        for (size_t k = 0; k < others.size(); k++) {
            int j = others[k]; if (j == idx || sbStars[j].dead) continue;
            const std::vector<int> &A = sbStars[idx].L, &B = sbStars[j].L;
            bool ok = true;
            for (size_t x = 0; x < A.size() && ok; x++) for (size_t y = 0; y < B.size() && ok; y++)
                if (A[x] == B[y] || !sbNF(A[x], B[y])) ok = false;
            if (ok) {
                std::vector<int> L = A; L.insert(L.end(), B.begin(), B.end());
                g_sbWhere = "merge"; sbRemove(idx); sbRemove(j); sbAdd(c, L);
                return;
            }
        }
    }
    // 2. drop leaves one at a time and refill
    std::vector<int> leaves = sbStars[idx].L;
    int cur = idx;
    for (size_t li = 0; li < leaves.size(); li++) {
        int v = leaves[li];
        if (sbStars[cur].dead) return;
        std::vector<int> L = sbStars[cur].L;
        bool isP3 = L.size() == 2;
        g_sbWhere = "dropleaf"; sbRemove(cur);
        std::vector<std::pair<int,int>> freed;
        if (isP3) { freed.push_back({c, L[0]}); freed.push_back({c, L[1]}); freed.push_back({L[0], L[1]}); cur = -1; }
        else {
            std::vector<int> L2; for (size_t t = 0; t < L.size(); t++) if (L[t] != v) L2.push_back(L[t]);
            cur = sbAdd(c, L2, 1);
            freed.push_back({c, v});
            for (size_t t = 0; t < L2.size(); t++) freed.push_back({v, L2[t]});
        }
        std::vector<std::vector<SCand>> cands(freed.size());
        for (size_t f = 0; f < freed.size(); f++) {
            sbCandidates(freed[f].first, freed[f].second, act, m, cands[f]);
            // The two-candidate search below is O(C^2) over the candidates of each freed
            // pair. On dense graphs C runs to hundreds (exact199: 620 vertices, 164K edges,
            // ~6 s per local-search round), so keep only the SBCANDK candidates whose new
            // pairs sit in the fewest conflicts -- the same preference the plateau move
            // already uses, and the ones most likely to leave popular pairs free. A
            // heuristic on a heuristic: the packing stays a valid bound whatever is kept.
            if (g_sbCandK > 0 && (int)cands[f].size() > g_sbCandK) {
                std::nth_element(cands[f].begin(), cands[f].begin() + g_sbCandK, cands[f].end(),
                                 [](const SCand &a, const SCand &b) { return a.shared < b.shared; });
                cands[f].resize(g_sbCandK);
            }
        }
        bool two = false;
        for (size_t f = 0; f < freed.size() && !two; f++) {
            for (size_t i = 0; i < cands[f].size() && !two; i++) {
                if (!sbCanAdd(cands[f][i])) continue;
                int u1 = 0; int n1 = sbApply(cands[f][i], &u1);
                for (size_t g = 0; g < freed.size() && !two; g++) {
                    if (g == f) continue;
                    for (size_t j = 0; j < cands[g].size(); j++)
                        if (sbCanAdd(cands[g][j])) { int u2 = 0; sbApply(cands[g][j], &u2); two = true; break; }
                }
                if (!two) sbUnapply(cands[f][i], n1, u1);
            }
        }
        if (two) return;
        std::vector<SCand> all;
        for (size_t f = 0; f < freed.size(); f++) all.insert(all.end(), cands[f].begin(), cands[f].end());
        std::vector<SCand> addable;
        for (size_t i = 0; i < all.size(); i++) if (sbCanAdd(all[i])) addable.push_back(all[i]);
        if (!addable.empty()) {
            size_t pick;
            if ((sbRnd() % 100) < 80) { pick = 0; for (size_t i = 1; i < addable.size(); i++) if (addable[i].shared < addable[pick].shared) pick = i; }
            else pick = sbRnd() % addable.size();
            int up = 0; int ni = sbApply(addable[pick], &up);
            if (addable[pick].kind == 1 && addable[pick].idx == cur) cur = ni;     // our own shrunken star got extended
        } else {
            if (isP3) { sbAdd(c, L, 1); return; }
            g_sbWhere = "putback"; sbRemove(cur); cur = sbAdd(c, L, 1);        // put v back
        }
        if (isP3) return;
    }
}

static int g_starLbRounds = 0;     // STARLB: 0 = off; >0 caps local-search rounds of the star bound
static double g_starLbMs = 0;      // STARLBMS: wall-clock cap (ms) per starBoundLS call; 0 = 25% of TIMELIMIT when set, else unlimited
static long g_sbCalls = 0;

// Greedy construction INTO the current packing: for every centre in decreasing degree,
// colour the conflict graph of its still-free neighbours (adjacent, or pair already spent)
// and add each colour class of size >= 2 as a star at full capacity. From an empty
// packing this is the construction; on a partially-killed packing it is a fill pass that
// regrows what the kills removed (local search alone cannot -- it only merges, extends
// or swaps stars that already exist). ~1 ms at 100 vertices.
static int sbFill(const int *act, int m, int target) {
    static int deg[MAXV], ord[MAXV];
    for (int a = 0; a < m; a++) { int u = act[a]; deg[u] = 0; for (int b = 0; b < m; b++) if (s[u][act[b]] > 0) deg[u]++; ord[a] = u; }
    std::sort(ord, ord + m, [](int x, int y) { return deg[x] > deg[y]; });
    static int cand[MAXV], cdeg[MAXV], color[MAXV], corder[MAXV];
    for (int a = 0; a < m; a++) {
        int u = ord[a];
        int nc = 0;
        for (int b = 0; b < m; b++) { int x = act[b]; if (x != u && sbEF(u, x)) cand[nc++] = x; }
        if (nc < 2) continue;
        for (int i = 0; i < nc; i++) { cdeg[i] = 0; for (int j = 0; j < nc; j++) if (i != j && !sbNF(cand[i], cand[j])) cdeg[i]++; corder[i] = i; }
        std::sort(corder, corder + nc, [](int x, int y) { return cdeg[x] > cdeg[y]; });
        int ncol = 0;
        for (int oi = 0; oi < nc; oi++) {
            int i = corder[oi];
            static bool usedCol[MAXV];
            for (int k = 0; k <= ncol; k++) usedCol[k] = false;
            for (int oj = 0; oj < oi; oj++) { int j = corder[oj]; if (!sbNF(cand[i], cand[j])) usedCol[color[j]] = true; }
            int k = 0; while (usedCol[k]) k++;
            color[i] = k; if (k == ncol) ncol++;
        }
        for (int k = 0; k < ncol; k++) {
            std::vector<int> L;
            for (int i = 0; i < nc; i++) if (color[i] == k) L.push_back(cand[i]);
            if (L.size() >= 2 && sbValid(u, L)) sbAdd(u, L);
            if (sbBound > target) return sbBound;
        }
    }
    return sbBound;
}

// Full star bound on the current live instance. Leaves srcap[][] as the star packing's
// residual capacities and sbStars as the packing (both used by starForcedChoices).
static int starBoundLS(int target, int maxRounds, bool reset = true) {
    int act[MAXV], m = 0;
    for (int i = 0; i < NV; i++) if (alive[i]) act[m++] = i;
    if (reset) {
        for (int a = 0; a < m; a++) for (int b = 0; b < m; b++) { sbUse[act[a]][act[b]] = 0; srcap[act[a]][act[b]] = iabs(s[act[a]][act[b]]); }
        sbStars.clear(); sbIndex.clear();
        for (int a = 0; a < m; a++) { sbAtC[act[a]].clear(); sbAtL[act[a]].clear(); }
        sbBound = 0;
    }
    g_sbCalls++;
    static bool sbTrace = getenv("SBTRACE") != nullptr;
    auto tc0 = std::chrono::steady_clock::now();
    if (sbFill(act, m, target) > target) return sbBound;
    // local search
    int rounds = 0, improvements = 0, old = -1;
    int constrBound = sbBound;
    auto tl0 = std::chrono::steady_clock::now();
    double capMs = g_starLbMs > 0 ? g_starLbMs : (g_timeLimitSec > 0 ? g_timeLimitSec * 250.0 : 0);
    long long work0 = g_sbWork;
    while (5 * improvements >= rounds && rounds < maxRounds) {
        checkTime();
        if (g_sbWorkCap > 0) {
            // Deterministic cap: the wall-clock one made the cut-off round, hence the packing,
            // the forces and the whole solve path vary run to run (exact177: 7.3 s or 15 s).
            long long el = g_sbWork - work0;
            bool almost = target < (1 << 28) && target - sbBound <= g_sbHelpClose;
            if (el > 2 * g_sbWorkCap || (el > g_sbWorkCap && (!almost || rounds == 0 || sbBound == old))) break;
        } else if (capMs > 0) {
            double el = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - tl0).count();
            // Past the cap, stop only once a round fails to improve (or at twice the cap):
            // cutting a still-converging search is the worst use of the budget, because the
            // alternative use of that time -- the O(m^2) forcing probes -- buys far less
            // bound per second (exact199: 2 rounds reached 27072 of 27073, and the probes
            // on 620 vertices then could not finish in the remaining 10 s).
            // ...but only when the bound is already within SBCLOSE of the target: that is the
            // case where one more round can end the whole solve (LB == UB), whereas a bound
            // 10+ short just burns the extension (exact177: root loop 5.3 s -> 12 s).
            bool almost = target < (1 << 28) && target - sbBound <= g_sbHelpClose;
            if (el > 2 * capMs || (el > capMs && (!almost || rounds == 0 || sbBound == old))) break;
        }
        old = sbBound;
        std::vector<int> order;
        for (size_t i = 0; i < sbStars.size(); i++) if (!sbStars[i].dead) order.push_back((int)i);
        for (size_t i = order.size(); i > 1; i--) { size_t j = sbRnd() % i; std::swap(order[i - 1], order[j]); }
        for (size_t i = 0; i < order.size(); i++) {
            if (sbStars[order[i]].dead) continue;
            sbTryImprove(order[i], act, m);
            if (sbBound > target) return sbBound;
        }
        rounds++;
        if (sbBound > old) improvements++;
        if (target < (1 << 28) && sbBound >= target) break;   // LB has met the budget (LB == UB when target is the remaining budget): done
    }
    if (sbTrace) {
        int live = 0; for (size_t i = 0; i < sbStars.size(); i++) live += !sbStars[i].dead;
        fprintf(stderr, "SB m=%d constr=%d (%.0fms) ls rounds=%d impr=%d -> %d (%.0fms, work %lldM) stars=%d target=%d\n", m, constrBound,
                std::chrono::duration<double, std::milli>(tl0 - tc0).count(), rounds, improvements, sbBound,
                std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - tl0).count(), (g_sbWork - work0) / 1000000, live, target);
    }
    if (getenv("SBCHECK")) {
        int bad = 0, sum = 0;
        for (size_t i = 0; i < sbStars.size(); i++) {
            const SStar &S = sbStars[i]; if (S.dead) continue;
            sum += ((int)S.L.size() - 1) * S.w;
            for (size_t x = 0; x < S.L.size(); x++) {
                if (S.L[x] == S.c || s[S.c][S.L[x]] <= 0) { bad++; fprintf(stderr, "SBCHECK bad centre-leaf (%d,%d) s=%d\n", S.c, S.L[x], s[S.c][S.L[x]]); }
                for (size_t y = x + 1; y < S.L.size(); y++)
                    if (S.L[x] == S.L[y] || s[S.L[x]][S.L[y]] >= 0) { bad++; fprintf(stderr, "SBCHECK bad leaf-leaf (%d,%d) s=%d in star c=%d\n", S.L[x], S.L[y], s[S.L[x]][S.L[y]], S.c); }
            }
        }
        for (int a = 0; a < m; a++) for (int b = a + 1; b < m; b++) {
            int u = act[a], v = act[b];
            if (sbUse[u][v] > iabs(s[u][v])) { bad++; fprintf(stderr, "SBCHECK over-used pair (%d,%d) use=%d cap=%d\n", u, v, sbUse[u][v], iabs(s[u][v])); }
            if (srcap[u][v] != iabs(s[u][v]) - sbUse[u][v]) { bad++; fprintf(stderr, "SBCHECK srcap mismatch (%d,%d) srcap=%d cap=%d use=%d\n", u, v, srcap[u][v], iabs(s[u][v]), sbUse[u][v]); }
        }
        int sumIdx = 0, aliveCnt = 0, idxCnt = 0;
        for (int a = 0; a < m; a++) for (size_t k = 0; k < sbAtC[act[a]].size(); k++) { const SStar &S = sbStars[sbAtC[act[a]][k]]; sumIdx += ((int)S.L.size() - 1) * S.w; idxCnt++; if (S.dead) fprintf(stderr, "SBCHECK dead star listed in sbAtC[%d]: idx=%d\n", act[a], sbAtC[act[a]][k]); }
        for (size_t i = 0; i < sbStars.size(); i++) if (!sbStars[i].dead) aliveCnt++;
        if (sum != sbBound) { bad++; fprintf(stderr, "SBCHECK bound mismatch sum(alive flags)=%d sbBound=%d sum(sbAtC)=%d aliveFlags=%d inIndex=%d\n", sum, sbBound, sumIdx, aliveCnt, idxCnt); }
        fprintf(stderr, "SBCHECK stars=%zu bound=%d violations=%d\n", sbStars.size(), sbBound, bad);
    }
    return sbBound;
}

// KaPoCE's forcedChoicesStarBound on the packing left by starBoundLS: for each unfixed pair
// and each way of fixing it, drop the stars that fixing would invalidate, give the pair
// unlimited capacity in its new sign, greedily refill through it (and, when the result is
// within 3 of the budget, through the free edges at both endpoints too), and force the
// opposite fixing if spent + edit + bound exceeds the budget. Everything is reverted
// between probes; the packing is unchanged on return.
static long g_starForced = 0;

// Drop dead slots (append-only allocation leaves thousands behind after local search) and
// reindex sbAtC. Only valid when no caller holds star indices across the call.
static void sbCompact() {
    std::vector<SStar> keep;
    for (size_t i = 0; i < sbStars.size(); i++) if (!sbStars[i].dead) keep.push_back(sbStars[i]);
    sbStars.swap(keep);
    for (int i = 0; i < NV; i++) { sbAtC[i].clear(); sbAtL[i].clear(); }
    sbIndex.clear();
    for (size_t i = 0; i < sbStars.size(); i++) { sbAtC[sbStars[i].c].push_back((int)i); for (size_t t = 0; t < sbStars[i].L.size(); t++) sbAtL[sbStars[i].L[t]].push_back((int)i); sbIndex[sbKey(sbStars[i].c, sbStars[i].L)] = (int)i; }
}

// ---------------------------------------------------------------------------
// Incremental star packing along the search. A branch changes ONE pair (merge or
// forbid); the parent's packing minus every star that pair change can invalidate is a
// valid packing for the child, and a round or two of local search on it recovers most
// of what a from-scratch rebuild would find. KaPoCE rebuilds its star bound from
// scratch at every node (~25 ms at 100 vertices measured here); this is the star-packing
// analogue of the incremental conflict-triple list that made the P3 bound cheap.
//
// Journal: every kill records (slot, units) and every star added below the mark lives in
// a slot >= the slot mark, so undo is: remove all live slots >= slotMark, then restore the
// journaled kills in reverse, then recompute srcap for the rows the change touched.
// Invalidation is deliberately coarse and therefore safe: after merge(u,v) every star
// containing u or v goes (v is dead; u's row was re-weighted, so any star through u could
// be over capacity or on a flipped sign); after forbid(u,v) of an edge every star
// containing both u and v goes (they used (u,v) as an edge). A forbid of a non-edge
// invalidates nothing (the pair stays a non-edge, now with unlimited capacity).
struct SbMark { size_t journal, slots; };
static long g_sbIncKills = 0, g_sbIncRounds = 0, g_sbWarmRounds = 0;
static int g_sbWarm = 0;               // SBWARM=1: warm-start the root star packing across forcing rounds and seed search trials from it. Measured worse: the refilled packing is structurally weaker than a fresh degree-ordered construction and that weakness then seeds every search node (exact099: 2822 -> 3991 nodes, timeout at 15 s).

// Deep copy of the packing state for the live vertices (used to seed search trials from
// the root's final packing).
static std::vector<SStar> svStars; static std::unordered_map<unsigned long long, int> svIndex;
static std::vector<int> svAtC[MAXV], svAtL[MAXV]; static int svUse[MAXV][MAXV], svCap[MAXV][MAXV]; static int svBound;
static void sbSaveState() {
    svStars = sbStars; svIndex = sbIndex; svBound = sbBound;
    for (int i = 0; i < NV; i++) { svAtC[i] = sbAtC[i]; svAtL[i] = sbAtL[i]; for (int j = 0; j < NV; j++) { svUse[i][j] = sbUse[i][j]; svCap[i][j] = srcap[i][j]; } }
}
static void sbRestoreState() {
    sbStars = svStars; sbIndex = svIndex; sbBound = svBound; sbJournal.clear();
    for (int i = 0; i < NV; i++) { sbAtC[i] = svAtC[i]; sbAtL[i] = svAtL[i]; for (int j = 0; j < NV; j++) { sbUse[i][j] = svUse[i][j]; srcap[i][j] = svCap[i][j]; } }
}

static SbMark sbMark() { return { sbJournal.size(), sbStars.size() }; }

static void sbKillSlot(int idx) {
    SStar &S = sbStars[idx];
    if (S.dead) return;
    g_sbWhere = "inc-kill"; sbRemove(idx, S.w);
    g_sbIncKills++;
}

static void sbKillVertex(int x) {
    std::vector<int> cand = sbAtC[x]; cand.insert(cand.end(), sbAtL[x].begin(), sbAtL[x].end());
    for (size_t k = 0; k < cand.size(); k++) sbKillSlot(cand[k]);
}

static void sbKillPair(int u, int v) {
    std::vector<int> cand = sbAtC[u]; cand.insert(cand.end(), sbAtL[u].begin(), sbAtL[u].end());
    for (size_t k = 0; k < cand.size(); k++) {
        int i = cand[k]; const SStar &S = sbStars[i]; if (S.dead) continue;
        bool hv = S.c == v;
        for (size_t t = 0; t < S.L.size() && !hv; t++) if (S.L[t] == v) hv = true;
        if (hv) sbKillSlot(i);
    }
}

static inline void sbRefreshRow(int u) {
    for (int w = 0; w < NV; w++) if (w != u) { srcap[u][w] = srcap[w][u] = iabs(s[u][w]) - sbUse[u][w]; }
}

// Call AFTER tryMerge(u,v) succeeded (s[u][*] holds the merged weights, v is dead).
static void sbOnMerge(int u, int v) {
    if (!g_sbLive) return;
    sbKillVertex(v);
    sbKillVertex(u);
    sbRefreshRow(u);
}

// Call AFTER s[u][v] was set to -INF; `old` is the previous value.
static void sbOnForbid(int u, int v, int old) {
    if (!g_sbLive) return;
    if (old > 0) sbKillPair(u, v);
    srcap[u][v] = srcap[v][u] = INF - sbUse[u][v];
}

// Undo everything since `mk`. `u`,`v` (and any extra rows) must have their s[][] already
// restored by the caller; their srcap rows are recomputed here.
// Every unit change since the mark is journaled, so replaying the inverses in reverse order
// restores the packing exactly -- including units local search added to or took from stars
// that already existed at the mark.
static void sbUndoTo(const SbMark &mk, int u, int v) {
    if (!g_sbLive) return;
    bool track = g_sbTrack; g_sbTrack = false;
    g_sbWhere = "inc-undo";
    for (size_t i = sbJournal.size(); i > mk.journal; i--) {
        const SbKill k = sbJournal[i - 1];
        if (k.units > 0) sbRemove(k.slot, k.units); else sbRestore(k.slot, -k.units);
    }
    sbJournal.resize(mk.journal);
    g_sbTrack = track;
    sbStars.resize(mk.slots);
    if (u >= 0) sbRefreshRow(u);
    if (v >= 0) sbRefreshRow(v);
}

// Local-search rounds on the CURRENT packing (no reconstruction); returns the bound.
static int sbImproveInPlace(int target, int rounds) {
    int act[MAXV], m = 0;
    for (int i = 0; i < NV; i++) if (alive[i]) act[m++] = i;
    if (sbFill(act, m, target) > target) return sbBound;
    for (int r = 0; r < rounds; r++) {
        int old = sbBound;
        std::vector<int> order;
        for (size_t i = 0; i < sbStars.size(); i++) if (!sbStars[i].dead) order.push_back((int)i);
        for (size_t i = order.size(); i > 1; i--) { size_t j = sbRnd() % i; std::swap(order[i - 1], order[j]); }
        for (size_t i = 0; i < order.size(); i++) {
            if (sbStars[order[i]].dead) continue;
            sbTryImprove(order[i], act, m);
            if (sbBound > target) return sbBound;
        }
        g_sbIncRounds++;
        if (sbBound == old) break;
    }
    return sbBound;
}

// Re-seed the packing with fresh P3s/stars for the vertices whose stars were just killed:
// the merged super-vertex u typically has plenty of free edges again. One greedy
// colouring pass for each given centre, as in construction.
static void sbReseedCentre(int u) {
    int act[MAXV], m = 0;
    for (int i = 0; i < NV; i++) if (alive[i]) act[m++] = i;
    static int cand[MAXV], cdeg[MAXV], color[MAXV], corder[MAXV];
    int nc = 0;
    for (int b = 0; b < m; b++) { int x = act[b]; if (x != u && sbEF(u, x)) cand[nc++] = x; }
    if (nc < 2) return;
    for (int i = 0; i < nc; i++) { cdeg[i] = 0; for (int j = 0; j < nc; j++) if (i != j && !sbNF(cand[i], cand[j])) cdeg[i]++; corder[i] = i; }
    std::sort(corder, corder + nc, [](int x, int y) { return cdeg[x] > cdeg[y]; });
    int ncol = 0;
    for (int oi = 0; oi < nc; oi++) {
        int i = corder[oi];
        static bool usedCol[MAXV];
        for (int k = 0; k <= ncol; k++) usedCol[k] = false;
        for (int oj = 0; oj < oi; oj++) { int j = corder[oj]; if (!sbNF(cand[i], cand[j])) usedCol[color[j]] = true; }
        int k = 0; while (usedCol[k]) k++;
        color[i] = k; if (k == ncol) ncol++;
    }
    for (int k = 0; k < ncol; k++) {
        std::vector<int> L;
        for (int i = 0; i < nc; i++) if (color[i] == k) L.push_back(cand[i]);
        if (L.size() >= 2 && sbValid(u, L)) sbAdd(u, L);
    }
}

static long long g_tStarLB = 0, g_tStarProbe = 0, g_tUB = 0;   // ns, root-phase profile (PROFILE=1)
static long g_sbCloseProbes = 0, g_sbClosePushed = 0;
static long g_sbLbHitUb = 0;
static int g_lastStarLB = -1;      // star bound of the CURRENT instance state if known (set by starForcedChoices when it applied nothing)
static int g_sbCloseK = 8;         // SBCLOSEK: free edges per endpoint considered by the close-refill

static int applyForces(int nf, const int *fu, const int *fv, const int *fc, int remaining, int *spent, bool record);

static int starForcedChoices(int remaining, int *spent, bool record) {
    using clk = std::chrono::steady_clock;
    int act[MAXV], m = 0;
    for (int i = 0; i < NV; i++) if (alive[i]) act[m++] = i;
    clk::time_point t0 = clk::now();
    // Warm start across root rounds: the forces applied last round already killed every
    // star they invalidated (sbOnMerge/sbOnForbid), so the surviving packing is valid for
    // the current instance; refill and continue the local search from it instead of
    // rebuilding (exact081: a from-scratch build is 4-7 s at 159 vertices, per round).
    bool warm = g_sbLive && g_sbWarm;
    if (warm) g_sbWarmRounds++;
    int base = starBoundLS(remaining, g_starLbRounds > 0 ? g_starLbRounds : 1000000, !warm);
    sbCompact(); sbJournal.clear();
    if (g_sbWarm) g_sbLive = true;
    if (g_profile) g_tStarLB += std::chrono::duration_cast<std::chrono::nanoseconds>(clk::now() - t0).count();
    g_lastStarLB = -1;
    if (base > remaining) { g_fcInfeasible++; return -1; }
    // Lower bound meets the upper bound: the reduced instance is solved (the driver's
    // bracket collapses to a point). Nothing left to force; skip the probes.
    if (base == remaining) { g_sbLbHitUb++; g_lastStarLB = base; return 0; }
    t0 = clk::now();

    static int fu[MAXV * MAXV / 2 + 1], fv[MAXV * MAXV / 2 + 1], fc[MAXV * MAXV / 2 + 1];
    int nf = 0;
    std::vector<SCand> cands;
    struct Applied { SCand c; int idx, units; };
    std::vector<Applied> applied;
    std::vector<std::pair<int,int>> removed;   // (slot, units removed)
    for (int a = 0; a < m; a++) {
        checkTime();
        for (int b = a + 1; b < m; b++) {
            int u = act[a], v = act[b];
            int suv = s[u][v];
            if (suv >= INF || suv <= -INF) continue;
            for (int choice = 0; choice < 2; choice++) {         // 0: permanent, 1: forbidden
                int edit = 0;
                if (choice == 0 && suv < 0) edit = -suv;
                if (choice == 1 && suv > 0) edit = suv;
                bool flips = (choice == 0 && suv < 0) || (choice == 1 && suv > 0);
                removed.clear();
                if (flips && sbUse[u][v] > 0) {
                    // every live star containing u: centred at u, or with u as a leaf
                    std::vector<int> cand = sbAtC[u]; cand.insert(cand.end(), sbAtL[u].begin(), sbAtL[u].end());
                    for (size_t k = 0; k < cand.size(); k++) {
                        int i = cand[k]; SStar &S = sbStars[i]; if (S.dead) continue;
                        bool hv = S.c == v;
                        for (size_t t = 0; t < S.L.size() && !hv; t++) if (S.L[t] == v) hv = true;
                        if (hv) { int w = S.w; removed.push_back({i, w}); sbRemove(i, w); }
                    }
                }
                int oldS = s[u][v], oldR = srcap[u][v];
                s[u][v] = s[v][u] = choice == 0 ? INF : -INF;
                srcap[u][v] = srcap[v][u] = INF;
                applied.clear();
                cands.clear(); sbCandidates(u, v, act, m, cands);
                for (size_t i = 0; i < cands.size(); i++) if (sbCanAdd(cands[i])) { int un = 0; int ni = sbApply(cands[i], &un); applied.push_back({cands[i], ni, un}); }
                int nb = edit + sbBound;                 // `remaining` already nets out everything spent so far
                if (g_sbHelpClose && nb <= remaining && nb > remaining - g_sbHelpClose) {
                    g_sbCloseProbes++;
                    // Bounded: only the SBCLOSEK free edges at each endpoint with the most
                    // conflicts through them. Unbounded, this was O(m^3) per probe and made a
                    // near-complete 250-vertex graph (exact153, OPT=6, every probe "close")
                    // take 18.9 s at the root instead of 1.9 s, for a marginal gain in forces.
                    for (int side = 0; side < 2; side++) {
                        int z = side ? v : u;
                        static int topX[MAXV], topC[MAXV]; int nt = 0;
                        for (int q = 0; q < m; q++) {
                            int x = act[q]; if (x == u || x == v || !sbEF(z, x)) continue;
                            int pc = pairConf[z][x];
                            if (nt < g_sbCloseK) { topX[nt] = x; topC[nt] = pc; nt++; }
                            else { int w = 0; for (int i = 1; i < nt; i++) if (topC[i] < topC[w]) w = i; if (pc > topC[w]) { topX[w] = x; topC[w] = pc; } }
                        }
                        for (int i = 0; i < nt; i++) {
                            cands.clear(); sbCandidates(topX[i], z, act, m, cands);
                            for (size_t k = 0; k < cands.size(); k++) if (sbCanAdd(cands[k])) { int un = 0; int ni = sbApply(cands[k], &un); applied.push_back({cands[k], ni, un}); }
                        }
                    }
                    nb = edit + sbBound;
                    if (nb > remaining) g_sbClosePushed++;
                }
                for (size_t i = applied.size(); i > 0; i--) sbUnapply(applied[i - 1].c, applied[i - 1].idx, applied[i - 1].units);
                s[u][v] = s[v][u] = oldS; srcap[u][v] = srcap[v][u] = oldR;
                for (size_t i = removed.size(); i > 0; i--) sbRestore(removed[i - 1].first, removed[i - 1].second);
                if (nb > remaining && nf < MAXV * MAXV / 2) { fu[nf] = u; fv[nf] = v; fc[nf] = choice == 0 ? 1 : 0; nf++; }
            }
        }
    }
    if (g_profile) g_tStarProbe += std::chrono::duration_cast<std::chrono::nanoseconds>(clk::now() - t0).count();
    if (nf == 0) { g_lastStarLB = base; return 0; }
    int appliedN = applyForces(nf, fu, fv, fc, remaining, spent, record);
    if (appliedN < 0) return -1;
    g_starForced += appliedN;
    return appliedN;
}

// Applies forces justified against one pre-state (fc 1: forbid, 0: merge). Each is
// individually necessary for every solution within `remaining`, hence jointly sound.
// Returns the number applied, or -1 when two forces contradict or the budget is exceeded.
static int applyForces(int nf, const int *fu, const int *fv, const int *fc, int remaining, int *spent, bool record) {
    int appliedN = 0, before = *spent;
    static int savedRoot[MAXV];
    for (int i = 0; i < nf; i++) {
        int u = fu[i], v = fv[i];
        if (!alive[u] || !alive[v]) continue;
        int cur = s[u][v];
        if (fc[i] == 1) {
            if (cur <= -INF) continue;
            if (cur >= INF) { g_fcInfeasible++; return -1; }
            if (cur > 0) *spent += cur;
            if (record) redLog.push_back({0, u, v, cur});
            s[u][v] = s[v][u] = -INF;
            pairChanged(u, v, cur, -INF);
            sbOnForbid(u, v, cur);
        } else {
            if (cur >= INF) continue;
            if (cur <= -INF) { g_fcInfeasible++; return -1; }
            int c;
            if (record) {
                size_t off = redPool.size(); redPool.resize(off + MAXV);
                c = tryMerge(u, v, &redPool[off]);
                if (c < 0) { redPool.resize(off); g_fcInfeasible++; return -1; }
                redLog.push_back({1, u, v, (int)off});
            } else {
                c = tryMerge(u, v, savedRoot);
                if (c < 0) { g_fcInfeasible++; return -1; }
            }
            sbOnMerge(u, v);
            *spent += c;
        }
        appliedN++;
        if (*spent - before > remaining) { g_fcInfeasible++; return -1; }
    }
    return appliedN;
}

// Re-optimized probing. For every conflicted pair, both decisions are applied for real
// (tryMerge pays the merged neighbourhoods' disagreements; forbid pays the edge), the
// stars they invalidate are killed, the freed capacity is refilled around them, and the
// child's bound is read off; the exact journal then undoes the probe. A decision whose
// child bound exceeds `remaining` appears in no solution within budget, so the opposite
// decision is forced. Unlike starForcedChoices' estimate (pair marked permanent, no merge,
// no refill), this sees both the neighbourhood cost of a merge and the capacity a refill
// recovers -- the two terms that cancel out in the estimate on dense graphs.
static int g_probe = 0;        // PROBE=1: root forcing by re-optimized child bounds
static int g_probeFill = 1;    // PROBEFILL=0: skip the refill (ablation)
static long g_probeMax = 0;    // PROBEMAX: probe only this many randomly chosen pairs (0 = all)
static long g_probeForced = 0;
static int g_probeFull = 0;    // PROBEFULL=1: child bound rebuilt from scratch with full local search (diagnostic)
static int g_probePre = 0;     // PROBEPRE=1: merge probes only where the merge cost exceeds the gap; no forbid probes
static long g_probeSkipped = 0;

// Child bound from a fresh star packing with full local search; the live packing is saved and restored around it.
static long long probeFullChild() {
    bool track = g_sbTrack; g_sbTrack = false;
    sbSaveState();
    starBoundLS(1 << 29, g_starLbRounds > 0 ? g_starLbRounds : 1000000);
    long long b = sbBound;
    sbRestoreState();
    g_sbTrack = track;
    return b;
}

// Refills the packing with every vertex of a star killed since `mk` (plus u, v) as a centre.
static void sbRefillSince(const SbMark &mk, int u, int v) {
    static int seen[MAXV], stamp = 0, deg[MAXV];
    stamp++;
    std::vector<int> cs;
    auto add = [&](int x) { if (x >= 0 && alive[x] && seen[x] != stamp) { seen[x] = stamp; cs.push_back(x); } };
    add(u); add(v);
    for (size_t i = mk.journal; i < sbJournal.size(); i++)
        if (sbJournal[i].units < 0) { const SStar &S = sbStars[sbJournal[i].slot]; add(S.c); for (int l : S.L) add(l); }
    for (int x : cs) { deg[x] = 0; for (int y = 0; y < NV; y++) if (alive[y] && y != x && s[x][y] > 0) deg[x]++; }
    std::sort(cs.begin(), cs.end(), [](int a, int b) { return deg[a] > deg[b]; });
    for (int x : cs) sbReseedCentre(x);
}

// tryMerge/unmerge without the conflict-triple bookkeeping (killVertexTriples/pairChanged):
// a probe reads only s[][], alive[] and the star packing, and restores s[][] exactly, so the
// triple list stays valid across it. On dense graphs that bookkeeping was most of a probe.
static int probeMerge(int u, int v, int *saved) {
    if (s[u][v] <= -INF) return -1;
    for (int w = 0; w < NV; w++) {
        if (!alive[w] || w == u || w == v) continue;
        int a = s[u][w], b = s[v][w];
        if ((a >= INF && b <= -INF) || (a <= -INF && b >= INF)) return -1;
    }
    int cost = s[u][v] < 0 ? -s[u][v] : 0;
    for (int w = 0; w < NV; w++) saved[w] = s[u][w];
    alive[v] = false;
    for (int w = 0; w < NV; w++) {
        if (!alive[w] || w == u) continue;
        int a = s[u][w], b = s[v][w], nv;
        if (a >= INF || b >= INF) {
            nv = INF;
            if (a < INF && a < 0) cost += -a;
            if (b < INF && b < 0) cost += -b;
        } else if (a <= -INF || b <= -INF) {
            nv = -INF;
            if (a > -INF && a > 0) cost += a;
            if (b > -INF && b > 0) cost += b;
        } else {
            nv = a + b;
            if ((a > 0) != (b > 0)) cost += (iabs(a) < iabs(b) ? iabs(a) : iabs(b));
        }
        s[u][w] = s[w][u] = nv;
    }
    return cost;
}
static void probeUnmerge(int u, int v, const int *saved) {
    for (int w = 0; w < NV; w++) { if (w == u) continue; s[u][w] = s[w][u] = saved[w]; }
    s[u][u] = 0;
    alive[v] = true;
}

static int probeForcedChoices(int remaining, int *spent, bool record) {
    using clk = std::chrono::steady_clock;
    clk::time_point t0 = clk::now();
    int base = starBoundLS(remaining, g_starLbRounds > 0 ? g_starLbRounds : 1000000);
    sbCompact(); sbJournal.clear();
    g_lastStarLB = -1;
    if (base > remaining) { g_fcInfeasible++; return -1; }
    if (base == remaining) { g_lastStarLB = base; return 0; }
    std::vector<std::pair<int,int>> pairs;
    for (int u = 0; u < NV; u++) if (alive[u])
        for (int v = u + 1; v < NV; v++)
            if (alive[v] && pairConf[u][v] > 0 && s[u][v] < INF && s[u][v] > -INF) pairs.push_back({u, v});
    if (g_probeMax > 0 && (long)pairs.size() > g_probeMax) {
        for (size_t i = pairs.size(); i > 1; i--) std::swap(pairs[i - 1], pairs[sbRnd() % i]);
        pairs.resize(g_probeMax);
    }
    bool live = g_sbLive, track = g_sbTrack;
    g_sbLive = true; g_sbTrack = true;
    static int fu[MAXV * MAXV / 2 + 1], fv[MAXV * MAXV / 2 + 1], fc[MAXV * MAXV / 2 + 1];
    static int saved[MAXV];
    int nf = 0; long mergeFail = 0, forbidFail = 0; long long closest = -(1LL << 40);
    bool contradiction = false;
    for (size_t k = 0; k < pairs.size() && !contradiction; k++) {
        if ((k & 63) == 0) checkTime();
        int u = pairs[k].first, v = pairs[k].second, suv = s[u][v];
        long long lbM, lbF;
        {
            SbMark mk = sbMark();
            int c = probeMerge(u, v, saved);
            if (c < 0) lbM = 1LL << 40;
            else if (g_probePre && (long long)c + base <= remaining) {
                lbM = (long long)c + base;   // merge cost alone cannot clear the gap: not worth a refill
                probeUnmerge(u, v, saved);
                g_probeSkipped++;
            } else if (g_probeFull) {
                lbM = (long long)c + probeFullChild();
                probeUnmerge(u, v, saved);
            } else {
                sbOnMerge(u, v);
                if (g_probeFill) sbRefillSince(mk, u, -1);
                lbM = (long long)c + sbBound;
                probeUnmerge(u, v, saved);
                sbUndoTo(mk, u, v);
            }
        }
        if (g_probePre) lbF = -(1LL << 40);   // forbid probes have never forced on any instance measured
        else {
            SbMark mk = sbMark();
            s[u][v] = s[v][u] = -INF;
            if (g_probeFull) {
                lbF = (long long)(suv > 0 ? suv : 0) + probeFullChild();
                s[u][v] = s[v][u] = suv;
            } else {
                sbOnForbid(u, v, suv);
                if (g_probeFill) sbRefillSince(mk, u, v);
                lbF = (long long)(suv > 0 ? suv : 0) + sbBound;
                s[u][v] = s[v][u] = suv;
                sbUndoTo(mk, u, v);
            }
        }
        long long hi = lbM > lbF ? lbM : lbF;
        if (hi - remaining > closest) closest = hi - remaining;
        if (lbM > remaining && lbF > remaining) contradiction = true;
        else if (lbM > remaining) { fu[nf] = u; fv[nf] = v; fc[nf] = 1; nf++; mergeFail++; }
        else if (lbF > remaining) { fu[nf] = u; fv[nf] = v; fc[nf] = 0; nf++; forbidFail++; }
    }
    g_sbTrack = track; sbJournal.clear();
    if (getenv("ROOTTRACE"))
        fprintf(stderr, "probe: base=%d remaining=%d pairs=%zu forced=%d (merge-fail %ld, forbid-fail %ld) closest=%lld fill=%d skipped=%ld %.0fms\n",
                base, remaining, pairs.size(), nf, mergeFail, forbidFail, closest, g_probeFill, g_probeSkipped,
                std::chrono::duration<double, std::milli>(clk::now() - t0).count());
    if (contradiction) { g_sbLive = live; g_fcInfeasible++; return -1; }
    if (nf == 0) { g_sbLive = live; g_lastStarLB = base; return 0; }
    int appliedN = applyForces(nf, fu, fv, fc, remaining, spent, record);
    g_sbLive = live;
    if (appliedN > 0) g_probeForced += appliedN;
    return appliedN;
}

// KaPoCE's forcedChoices (external/kapoce/.../exact/reductions.cpp), on our packing state.
// Pack P3s greedily once; `lower` is the packing value and rcap[][] its residual capacities.
// For each unfixed pair (u,v): temporarily lift the packing triples drawn on (u,v) (if
// exactly one: remove it; if several: charge a conservative penalty equal to the capacity
// they consumed), then for each way of fixing the pair -- permanent or forbidden -- count
// the direct edit cost plus every triple (u,v,x) that becomes packable once (u,v) has
// infinite capacity (those are pairwise disjoint on their finite pairs, so summing them is
// a valid packing extension). If lower + increase > remaining budget, that fixing is
// impossible in ANY solution within budget, so the opposite fixing is forced. All forces
// justified against the same pre-state are individually necessary, hence jointly sound;
// they are applied together (forbid: s=-INF and pay the edge; permanent: tryMerge and pay
// its cost) and the caller loops to a fixpoint. O(NV^2 * NV) per call, so the root only.
static long g_rootForced = 0, g_nodeForced = 0;
static int g_rootFcRounds = 0;
static int g_fcNode = 0;          // FCNODE=1 enables per-node P3 forcing (superseded by the per-node star bound: 10 of 13.6 s on exact099 for no gain)
static int g_fcNodeMaxN = 160;    // FCNODEMAX: per-node forcing only while this many vertices are alive (O(n^3) per call)

// `record`: push every applied force onto the reduce() undo trail (redLog/redPool) so the
// enclosing dfs() frame unwinds it on backtrack; false at the root, where the reduced
// instance is simply snapshotted afterwards. Returns forces applied, or -1 when the node
// is infeasible outright (the packing bound alone already exceeds `remaining`, or two
// forces contradict).
static int forcedChoicesPacking(int remaining, int *spent, bool record) {
    int act[MAXV], m = 0;
    for (int i = 0; i < NV; i++) if (alive[i]) act[m++] = i;
    int nt = sourceTriplesFromList();
    if (nt >= MAXTRIP) return 0;
    rcReset(act, m);
    int lower = 0;
    for (int t = 0; t < nt; t++) {
        int u = tripU[t], v = tripV[t], w = tripW[t];
        int a1 = rcap[u][v], a2 = rcap[u][w], a3 = rcap[v][w];
        int mn = a1 < a2 ? a1 : a2; if (a3 < mn) mn = a3;
        tripDrawn[t] = mn;
        if (mn <= 0) continue;
        lower += mn;
        rcap[u][v] -= mn; rcap[v][u] -= mn;
        rcap[u][w] -= mn; rcap[w][u] -= mn;
        rcap[v][w] -= mn; rcap[w][v] -= mn;
    }
    buildPairIndex(act, m, nt);
    // Tighten the base packing with the same local search lowerBound() uses (it edits
    // tripDrawn[]/rcap[] in place, so the residual state below stays consistent with it).
    if (g_lsRounds > 0) lower = localSearch(nt, lower, remaining);
    if (lower > remaining) { g_fcInfeasible++; return -1; }

    static int fu[MAXV * MAXV / 2 + 1], fv[MAXV * MAXV / 2 + 1], fc[MAXV * MAXV / 2 + 1];
    int nf = 0;
    for (int a = 0; a < m; a++) {
        checkTime();
        for (int b = a + 1; b < m; b++) {
            int u = act[a], v = act[b];
            int suv = s[u][v];
            if (suv >= INF || suv <= -INF) continue;
            // lift the packing on (u,v)
            int drawnOn = -1, drawnCnt = 0;
            for (size_t i = 0; i < pairTri[u][v].size(); i++) {
                int t = pairTri[u][v][i];
                if (tripDrawn[t] > 0) { drawnCnt++; drawnOn = t; }
            }
            int lowerHere = lower, penalty = 0;
            if (drawnCnt == 1) {
                int t = drawnOn, mn = tripDrawn[t];
                int x = tripU[t], y = tripV[t], z = tripW[t];
                lowerHere -= mn;
                rcap[x][y] += mn; rcap[y][x] += mn;
                rcap[x][z] += mn; rcap[z][x] += mn;
                rcap[y][z] += mn; rcap[z][y] += mn;
            } else if (drawnCnt > 1) {
                penalty = iabs(suv) - rcap[u][v];          // capacity consumed on (u,v)
            }
            for (int choice = 0; choice < 2; choice++) {       // 0: permanent (merge), 1: forbidden
                long long increase = -penalty;
                if (choice == 0 && suv < 0) increase += -suv;
                if (choice == 1 && suv > 0) increase += suv;
                for (int q = 0; q < m; q++) {
                    int x = act[q];
                    if (x == u || x == v) continue;
                    int a1 = s[u][x], a2 = s[v][x];
                    bool p1 = a1 > 0, p2 = a2 > 0;
                    bool conflict = choice == 0 ? (p1 != p2) : (p1 && p2);
                    if (!conflict) continue;
                    int r1 = rcap[u][x], r2 = rcap[v][x];
                    int mn = r1 < r2 ? r1 : r2;
                    if (mn > 0) increase += mn;
                }
                if (lowerHere + increase > remaining) {
                    if (nf < MAXV * MAXV / 2) { fu[nf] = u; fv[nf] = v; fc[nf] = choice == 0 ? 1 : 0; nf++; }  // force the OPPOSITE
                }
            }
            if (drawnCnt == 1) {
                int t = drawnOn, mn = tripDrawn[t];
                int x = tripU[t], y = tripV[t], z = tripW[t];
                rcap[x][y] -= mn; rcap[y][x] -= mn;
                rcap[x][z] -= mn; rcap[z][x] -= mn;
                rcap[y][z] -= mn; rcap[z][y] -= mn;
            }
        }
    }
    if (nf == 0) return 0;
    int applied = 0, before = *spent;
    static int savedRoot[MAXV];
    for (int i = 0; i < nf; i++) {
        int u = fu[i], v = fv[i];
        if (!alive[u] || !alive[v]) continue;             // merged away by an earlier force this round
        int cur = s[u][v];
        if (fc[i] == 1) {                                  // forbidden
            if (cur <= -INF) continue;
            if (cur >= INF) { g_fcInfeasible++; return -1; }   // contradiction: no solution within budget
            if (cur > 0) *spent += cur;
            if (record) redLog.push_back({0, u, v, cur});
            s[u][v] = s[v][u] = -INF;
            pairChanged(u, v, cur, -INF);
            sbOnForbid(u, v, cur);
        } else {                                           // permanent -> merge now
            if (cur >= INF) continue;
            if (cur <= -INF) { g_fcInfeasible++; return -1; }
            int c;
            if (record) {
                size_t off = redPool.size();
                redPool.resize(off + MAXV);
                c = tryMerge(u, v, &redPool[off]);
                if (c < 0) { redPool.resize(off); g_fcInfeasible++; return -1; }
                redLog.push_back({1, u, v, (int)off});
                sbOnMerge(u, v);
            } else {
                c = tryMerge(u, v, savedRoot);
                if (c < 0) { g_fcInfeasible++; return -1; }
            }
            *spent += c;
        }
        applied++;
        if (*spent - before > remaining) { g_fcInfeasible++; return -1; }
    }
    if (record) g_nodeForced += applied; else g_rootForced += applied;
    return applied;
}

static int g_sbCompare = 0; static long long g_sbCmpInc = 0, g_sbCmpScr = 0; static long g_sbCmpN = 0, g_sbCmpScrWins = 0, g_sbCmpIncWins = 0;
static long g_nodeCount = 0;

// Hard node cap for probe runs. On instances no configuration can finish, an A/B is only
// meaningful if every configuration stops at the same point, so the cap aborts the search
// and dumps the counters instead of running to completion.
static long g_nodeCap = 0;

static bool dfsInner(int cur, int depth);

// Reduction wrapper: apply the data reduction rules, recurse on the reduced instance,
// and roll the trail back if the subtree fails -- the same undo discipline as unmerge().

static int g_maxDepth = 0;
static bool g_depthTrace = false;   // DEPTHTRACE=1: log a new max recursion depth to stderr as it's reached

static bool dfs(int cur, int depth) {
    g_nodeCount++;
    if (depth > g_maxDepth) {
        g_maxDepth = depth;
        if (g_depthTrace && (g_maxDepth & 63) == 0) fprintf(stderr, "DEPTH new max=%d nodes=%ld\n", g_maxDepth, g_nodeCount);
    }
    if ((g_nodeCount & 255) == 0) checkTime();
    if (g_nodeCap && g_nodeCount > g_nodeCap) {
        fprintf(stderr, "NODECAP nodes=%ld depth=%d cur=%d LIMIT=%d\n", g_nodeCount, depth, cur, LIMIT);
        if (g_sbCmpN) fprintf(stderr, "SBCOMPARE n=%ld avg_inc=%.1f avg_scratch=%.1f scratch_wins=%ld inc_wins=%ld\n", g_sbCmpN, (double)g_sbCmpInc / g_sbCmpN, (double)g_sbCmpScr / g_sbCmpN, g_sbCmpScrWins, g_sbCmpIncWins);
        if (g_profile && g_profCalls > 0) {
            double us = 1e-3;
            fprintf(stderr, "profile calls=%ld  source=%.1fus reset=%.1fus sweep=%.1fus ls=%.1fus star=%.1fus restarts=%.1fus  (avg/call)\n",
                    g_profCalls, g_profSource * us / g_profCalls, g_profReset * us / g_profCalls,
                    g_profSweep * us / g_profCalls, g_profLS * us / g_profCalls,
                    g_profStar * us / g_profCalls, g_profRestarts * us / g_profCalls);
        }
        exit(3);
    }
    int aliveN = 0;
    if (g_fcNode) for (int i = 0; i < NV; i++) aliveN += alive[i];
    bool fcHere = g_fcNode && aliveN <= g_fcNodeMaxN;
    if (!g_reduce && !fcHere) return dfsInner(cur, depth);
    size_t lm = redLog.size(), pm = redPool.size();
    SbMark smk = sbMark();
    int rc = g_reduce ? reduce() : 0;
    // Per-node forced choices with the remaining budget, to a fixpoint -- KaPoCE applies
    // its forcedChoices at every branching node, not just the root; deeper nodes carry a
    // weighted (merged) instance and a small remaining budget, which is exactly where the
    // packing-plus-local-modification test fires most. Forces go on the same trail as
    // reduce()'s edits, so one undoReduce() unwinds both.
    int fcSpent = 0;
    bool fcOk = rc >= 0 && cur + rc <= LIMIT;
    if (fcOk && fcHere) {
        for (int round = 0; round < 50; round++) {
            int f = forcedChoicesPacking(LIMIT - cur - rc - fcSpent, &fcSpent, true);
            if (f < 0) { fcOk = false; break; }
            if (f == 0) break;
        }
    }
    bool ok = fcOk && cur + rc + fcSpent <= LIMIT && dfsInner(cur + rc + fcSpent, depth);
    if (!ok) { undoReduce(lm, pm); if (g_sbLive) { sbUndoTo(smk, -1, -1); for (int i = 0; i < NV; i++) if (alive[i]) sbRefreshRow(i); } }
    return ok;
}

// Branching-pair rule. 0: the original -- an arbitrary conflict triple (the last one in
// the list) and its heaviest unfixed pair. 1: KaPoCE's selectBranchingEdge order -- over
// all unfixed pairs in >=1 conflict, max (s[u][v], #conflicts through the pair), i.e.
// heaviest pair first, most-constrained as tie-break. 2: most-constrained first,
// heaviest as tie-break. Both 1 and 2 are O(NV^2) per node from pairConf[][].
static int g_branchRule = 1;

// Per-node star bound: NODESTAR=-1 off; 0 = greedy construction only; k = k local-search
// rounds. The star construction alone (one greedy colouring per centre, ~1 ms at 100
// vertices) sits within ~5% of the full star local search, while the P3 packing bound
// we branch on -- even with its own local search and star growth -- is ~12% below it
// (root of exact099 after reductions: P3 297 vs star 336). At gap 7-8 that difference is
// the whole search: with the weaker bound nothing prunes. KaPoCE's per-node bound is the
// star bound and nothing else. Only tried when the P3 bound did not already prune.
static int g_nodeStar = 1;
static int g_sbInc = 1;            // SBINC=0: rebuild the star packing from scratch per node instead
static int g_sbReseed = 1;         // SBRESEED=0: no re-seeding of the merged centre after a merge
static int g_nodeStarMaxN = 200;   // NODESTARMAX: only while this many vertices are alive
static long g_nodeStarCalls = 0, g_nodeStarWins = 0, g_nodeStarPrunes = 0;

static bool dfsInner(int cur, int depth) {
    int u, v, w;
    if (!findConflict(u, v, w)) return true;
    int lb = lowerBound(LIMIT - cur);
    if (cur + lb > LIMIT) return false;
    if (g_nodeStar >= 0) {
        int aliveN = 0; for (int i = 0; i < NV; i++) aliveN += alive[i];
        if (aliveN <= g_nodeStarMaxN) {
            g_nodeStarCalls++;
            int sb = g_sbLive ? sbImproveInPlace(LIMIT - cur, g_nodeStar) : starBoundLS(LIMIT - cur, g_nodeStar);
            if (g_sbCompare && g_sbLive && g_nodeStarCalls <= 400) {
                // Diagnostic: compare the incremental bound with a from-scratch one on the
                // same node, then restore the incremental packing (SBCOMPARE=1).
                int incB = sb;
                std::vector<SStar> keep = sbStars; std::vector<SbKill> keepJ = sbJournal; int keepBound = sbBound;
                static int keepUse[MAXV][MAXV], keepCap[MAXV][MAXV];
                for (int i = 0; i < NV; i++) for (int j = 0; j < NV; j++) { keepUse[i][j] = sbUse[i][j]; keepCap[i][j] = srcap[i][j]; }
                int scr = starBoundLS(1 << 29, 3);
                g_sbCmpInc += incB; g_sbCmpScr += scr; g_sbCmpN++; if (scr > incB) g_sbCmpScrWins++; if (incB > scr) g_sbCmpIncWins++;
                sbStars = keep; sbJournal = keepJ; sbBound = keepBound;
                for (int i = 0; i < NV; i++) for (int j = 0; j < NV; j++) { sbUse[i][j] = keepUse[i][j]; srcap[i][j] = keepCap[i][j]; }
                for (int i = 0; i < NV; i++) { sbAtC[i].clear(); sbAtL[i].clear(); }
                sbIndex.clear();
                for (size_t i = 0; i < sbStars.size(); i++) if (!sbStars[i].dead) { sbAtC[sbStars[i].c].push_back((int)i); for (size_t t = 0; t < sbStars[i].L.size(); t++) sbAtL[sbStars[i].L[t]].push_back((int)i); sbIndex[sbKey(sbStars[i].c, sbStars[i].L)] = (int)i; }
            }
            if (sb > lb) { g_nodeStarWins++; lb = sb; }
            if (cur + lb > LIMIT) { g_nodeStarPrunes++; return false; }
        }
    }

    int px = -1, py = -1;
    if (g_branchRule == 0) {
        int best = -1;
        int cand[3][2] = {{u, v}, {u, w}, {v, w}};
        for (int i = 0; i < 3; i++) {
            int x = cand[i][0], y = cand[i][1], a = iabs(s[x][y]);
            if (a >= INF) continue;              // already permanent or forbidden
            if (a > best) { best = a; px = x; py = y; }
        }
    } else {
        long long bestKey = -1;
        for (int x = 0; x < NV; x++) {
            if (!alive[x]) continue;
            for (int y = x + 1; y < NV; y++) {
                if (!alive[y] || pairConf[x][y] <= 0) continue;
                int wgt = s[x][y];
                if (wgt >= INF || wgt <= -INF) continue;
                long long key = g_branchRule == 1
                    ? ((long long)(wgt + INF) << 24) | pairConf[x][y]
                    : ((long long)pairConf[x][y] << 24) | (long long)(wgt + INF);
                if (key > bestKey) { bestKey = key; px = x; py = y; }
            }
        }
    }
    if (px < 0) return false;                // every conflicting pair already fixed: infeasible

    // The merged row goes on the heap-side redPool trail rather than a per-frame array:
    // a stack-resident int[MAXV] per level overflowed Windows' default 2MB stack on deep
    // search trees (exact053/exact081). Re-derive the pointer after the subtree returns --
    // the child's own pushes may have reallocated the pool.
    size_t off = redPool.size();
    redPool.resize(off + NV);
    SbMark smk = sbMark();
    int c = tryMerge(px, py, &redPool[off]);
    if (getenv("BTRACE")) fprintf(stderr, "BRANCH depth=%d cur=%d LIMIT=%d px=%d py=%d mergecost=%d\n", depth, cur, LIMIT, px, py, c);
    if (c >= 0) {
        sbOnMerge(px, py);
        if (g_sbLive && g_sbReseed) sbReseedCentre(px);
        if (cur + c <= LIMIT && dfs(cur + c, depth + 1)) return true;
        unmerge(px, py, &redPool[off]);
        sbUndoTo(smk, px, py);
    }
    redPool.resize(off);
    int old = s[px][py];
    if (old < INF) {
        int c2 = old > 0 ? old : 0;
        s[px][py] = s[py][px] = -INF;
        pairChanged(px, py, old, -INF);
        sbOnForbid(px, py, old);
        if (cur + c2 <= LIMIT && dfs(cur + c2, depth + 1)) return true;
        s[px][py] = s[py][px] = old;
        pairChanged(px, py, -INF, old);
        sbUndoTo(smk, px, py);
    }
    return false;
}

static int snap[MAXV][MAXV];
static bool snapAlive[MAXV];
static int g_rootPhase = 1;      // ROOT=0 disables the upper bound + root forced choices
static int g_ubRestarts = 8;     // UBK: random restarts of the upper-bound heuristic
static int g_starFc = 1;         // STARFC=0 disables star-bound forced choices at the root
static int g_rootRounds = 200;   // ROOTROUNDS: max forcing rounds at the root
static int g_ubRefresh = 1;      // UBREFRESH=0: compute the upper bound once instead of after every forcing round
static long g_ubRefreshWins = 0;

}  // namespace MG

static int grid[660][660];
static int comp[660], stk[660], members[660];

static void readGrCase(FILE *f, int &N) {
    char line[256];
    int m = -1; N = -1;
    while (fgets(line, sizeof(line), f)) {
        if (line[0] == 'c') continue;
        if (line[0] == 'p') { sscanf(line, "p cep %d %d", &N, &m); break; }
    }
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) grid[i][j] = (i == j) ? 0 : -1;
    for (int k = 0; k < m; k++) {
        int u, v;
        if (fscanf(f, "%d %d", &u, &v) != 2) break;
        u--; v--;
        grid[u][v] = grid[v][u] = 1;
    }
}

static void readOracleAll(int &T) {
    scanf("%d", &T);
}
static int readOracleN() {
    int N; scanf("%d", &N);
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) {
            int x; scanf("%d", &x);
            grid[i][j] = (i == j) ? 0 : (x ? 1 : -1);
        }
    return N;
}

namespace MG {

static int solveLoadedInstance(int m, int depth);

// KaPoCE's force_small_components: after forbids have split the live instance into
// several positive-edge components, every component of <= maxSize vertices (leaving at
// least one) is solved EXACTLY by a nested solve and removed, its exact cost added to
// spent. Converting a component's lower-bound share into its exact cost tightens the
// remaining budget for everything else, which is what lets the next forcing round fire
// again (on exact143 KaPoCE's "small clean up" steps are the largest single reductions:
// n=83 -> 42 in one step). Components split only on positive edges, so cross pairs are
// all <= 0 and separating them is free -- the decomposition is exact. The solver state
// is global, so the nested solve saves and restores it around itself.
static int g_smallCompMax = 20;     // SMALLCOMP: 0 disables
static long g_smallCompSolved = 0;

static int forceSmallComponents(int depth) {
    if (g_smallCompMax <= 0 || depth > 6) return 0;
    static int compId[MAXV], stk2[MAXV];
    int act[MAXV], m = 0;
    for (int i = 0; i < NV; i++) if (alive[i]) act[m++] = i;
    for (int i = 0; i < NV; i++) compId[i] = -1;
    int nc = 0;
    std::vector<std::vector<int>> comps;
    for (int a = 0; a < m; a++) {
        int r = act[a]; if (compId[r] != -1) continue;
        std::vector<int> C; int top = 0; stk2[top++] = r; compId[r] = nc;
        while (top) {
            int x = stk2[--top]; C.push_back(x);
            for (int b = 0; b < m; b++) { int y = act[b]; if (compId[y] == -1 && s[x][y] > 0) { compId[y] = nc; stk2[top++] = y; } }
        }
        comps.push_back(C); nc++;
    }
    if (nc <= 1) return 0;
    int gained = 0, remaining = nc;
    for (int c = 0; c < nc && remaining > 1; c++) {
        if ((int)comps[c].size() > g_smallCompMax) continue;
        remaining--;
        const std::vector<int> &V = comps[c];
        int k = (int)V.size();
        int cost = 0;
        if (k >= 3) {
            int savedNV = NV;
            std::vector<int> savedS((size_t)savedNV * savedNV);
            for (int i = 0; i < savedNV; i++) for (int j = 0; j < savedNV; j++) savedS[(size_t)i * savedNV + j] = s[i][j];
            std::vector<char> savedAlive(savedNV);
            for (int i = 0; i < savedNV; i++) savedAlive[i] = alive[i];
            std::vector<RedOp> savedLog = redLog; std::vector<int> savedPool = redPool;
            std::vector<int> subS((size_t)k * k);
            for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) subS[(size_t)a * k + b] = (a == b) ? 0 : s[V[a]][V[b]];
            NV = k;
            for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) s[a][b] = subS[(size_t)a * k + b];
            for (int i = 0; i < k; i++) alive[i] = true;
            redLog.clear(); redPool.clear();
            rebuildConflictList();
            cost = solveLoadedInstance(k, depth + 1);
            NV = savedNV;
            for (int i = 0; i < savedNV; i++) for (int j = 0; j < savedNV; j++) s[i][j] = savedS[(size_t)i * savedNV + j];
            for (int i = 0; i < savedNV; i++) alive[i] = savedAlive[i];
            redLog = savedLog; redPool = savedPool;
        }
        // k <= 2: a single vertex or an edge is already a valid cluster, cost 0
        for (int a = 0; a < k; a++) alive[V[a]] = false;
        gained += cost;
        g_smallCompSolved++;
    }
    rebuildConflictList();
    return gained;
}

// Solves the instance currently loaded in s[][]/alive[]/NV (m = its vertex count) to
// optimality: root phase (upper bound, budgeted forced choices, small components), then a
// binary search over the edit budget on the reduced instance. Re-entrant via
// forceSmallComponents' save/restore.
static inline double elapsedMs() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - g_t0).count(); }
static bool g_phaseTrace = false;   // PHASETRACE=1
#define PHASE(tag) do { if (g_phaseTrace && depth == 0) fprintf(stderr, "phase %-14s t=%.0fms\n", tag, elapsedMs()); } while (0)

static int solveLoadedInstance(int m, int depth) {
    LIMIT = 1 << 29;
    // Root phase (KaPoCE-style): upper bound, then forced choices to a fixpoint with the
    // upper bound as budget. Every force is a necessary condition for any solution of
    // cost <= ub, so the optimum survives it; rootSpent is the cost those forces paid.
    int ub = INF, rootSpent = 0;
    // Automatic D: the best total bound so far, and the state to return to if a doubling does not pay.
    long long bestTotal = 0;
    double prevGap = -1;
    int prevAlive = 0, savedUb = 0, savedSpent = 0, savedLB = 0;
    long long savedTotal = 0;
    static int autoS[MAXV][MAXV];
    static bool autoAlive[MAXV];
rootPass:
    g_lastStarLB = -1;
    g_sbLive = false;
    PHASE("start");
    if (g_rootPhase) {
        auto tUB = std::chrono::steady_clock::now();
        if (ub >= INF) ub = upperBoundHeuristic(g_ubRestarts);
        PHASE("ub");
        g_tUB += std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - tUB).count();
        if (ub < INF) {
            // STRICT: the incumbent ub is already achieved, so forces only need to keep the
            // solutions STRICTLY better than it (cost <= ub - D). Forcing that turns out
            // infeasible under that budget proves ub optimal.
            auto budget = [&]() { return ub - rootSpent - (g_strict ? g_capScale : 0); };
            for (int round = 0; round < g_rootRounds; round++) {
                int before = rootSpent;
                size_t lm = redLog.size(), pm = redPool.size();
                checkTime();
                // KaPoCE's order: small components, star-based forcing, then P3-based forcing.
                int f = forceSmallComponents(depth);
                PHASE("  smallcomp");
                if (f > 0) { rootSpent += f; g_rootFcRounds++; g_lastStarLB = -1; g_sbLive = false; if (rootSpent >= ub) break; continue; }
                if (g_strict && budget() < 0) { redLog.clear(); redPool.clear(); g_sbLive = false; return ub; }
                f = g_starFc ? starForcedChoices(budget(), &rootSpent, true) : 0;
                PHASE("  starforce");
                if (f == 0 && g_lastStarLB >= 0 && g_lastStarLB >= ub - rootSpent) break;   // LB == UB: solved, skip P3 forcing
                if (f == 0) f = forcedChoicesPacking(budget(), &rootSpent, true);
                PHASE("  p3force");
                if (f == 0 && g_probe) { f = probeForcedChoices(budget(), &rootSpent, true); PHASE("  probe"); }
                if (f < 0 && g_strict) { redLog.clear(); redPool.clear(); g_sbLive = false; return ub; }   // no strictly better solution: ub is optimal
                if (f < 0) { undoReduce(lm, pm); rootSpent = before; g_lastStarLB = -1; break; }   // impossible with an achievable ub; unwind and stop
                if (f == 0) break;
                g_lastStarLB = -1;
                g_rootFcRounds++;
                g_rootForced += f; g_nodeForced -= f;
                if (rootSpent >= ub) break;
                // Re-run the upper-bound heuristic on the REDUCED instance: the forced
                // merges/forbids fix much of the structure, so the contracted graph is an
                // easier heuristic problem, and rootSpent + its cost is a valid upper bound
                // for the original. (KaPoCE computes its upper bound once, up front.)
                if (g_ubRefresh) {
                    auto tUB2 = std::chrono::steady_clock::now();
                    int h = upperBoundHeuristic(g_ubRestarts);
                    g_tUB += std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - tUB2).count();
                    if (h < INF && rootSpent + h < ub) { ub = rootSpent + h; g_ubRefreshWins++; }
                }
                PHASE("  ubrefresh");
            }
            redLog.clear(); redPool.clear();   // root forces are permanent: the instance is snapshotted below
        }
    }
    // Keep the root's final packing (if it is valid for the reduced instance) to seed every
    // search trial instead of rebuilding it per trial.
    bool rootPackingValid = g_sbLive && g_lastStarLB >= 0;
    if (rootPackingValid) sbSaveState();
    g_sbLive = false;
    PHASE("rootloop");
    int aliveNow = 0; for (int i = 0; i < NV; i++) aliveNow += alive[i];
    if (aliveNow == 0) return rootSpent < ub ? rootSpent : ub;
    int startLB = lowerBound(1 << 29);
    PHASE("p3bound");
    if (depth == 0 && (getenv("BTRACE") || getenv("ROOTTRACE"))) {
        int sbNow = starBoundLS(1 << 29, 1000000);
        fprintf(stderr, "root: n=%d -> alive=%d ub=%d rootSpent=%d packLB=%d starLB=%d remainingUB=%d gap=%d forced=%ld (star %ld) rounds=%d smallcomps=%ld [ub %.0fms starLB %.0fms probes %.0fms; close-refills %ld pushed %ld; ub-refresh wins %ld]\n",
                m, aliveNow, ub, rootSpent, startLB, sbNow, ub < INF ? ub - rootSpent : -1,
                ub < INF ? (ub - rootSpent) - (startLB > sbNow ? startLB : sbNow) : -1, g_rootForced, g_starForced, g_rootFcRounds, g_smallCompSolved,
                g_tUB * 1e-6, g_tStarLB * 1e-6, g_tStarProbe * 1e-6, g_sbCloseProbes, g_sbClosePushed, g_ubRefreshWins);
    }
    // The star bound is a valid lower bound too; the driver's bracket can start at the larger.
    // The star bound is a valid lower bound too; the driver's bracket can start at the
    // larger. Reuse the value the last (no-op) forcing round computed on this exact state
    // rather than paying for the bound again -- at 620 vertices that is several seconds.
    if (g_starLbRounds >= 0) {
        int sb = g_lastStarLB >= 0 ? g_lastStarLB : starBoundLS(ub < INF ? ub - rootSpent : (1 << 29), 1000000);
        if (sb > startLB) startLB = sb;
    }
    PHASE("starlb");
    // Any solution of the reduced instance plus rootSpent is a solution of the input, so a
    // total bound found at an earlier pass stays valid here.
    if (ub < INF) {
        if ((long long)rootSpent + startLB > bestTotal) bestTotal = (long long)rootSpent + startLB;
        if (bestTotal - rootSpent > startLB) startLB = (int)(bestTotal - rootSpent);
    }
    // Costs are multiples of D, so a bound above ub - rootSpent - D leaves nothing strictly
    // better than the incumbent. (Needed once strict forcing may have cut the incumbent away.)
    if (ub < INF && startLB > ub - rootSpent - g_capScale) return ub;

    if (depth == 0 && g_rootPhase && ub < INF && g_autoD > 1) {
        double gap = (double)(ub - rootSpent - startLB) / g_capScale;
        if (getenv("ROOTTRACE")) fprintf(stderr, "autoD: D=%d alive=%d gap=%.2f\n", g_capScale, aliveNow, gap);
        bool paid = prevGap < 0 || gap <= 0.9 * prevGap || aliveNow <= 0.95 * prevAlive;
        if (!paid) {
            g_capScale /= 2;
            memcpy(s, autoS, sizeof(s));
            memcpy(alive, autoAlive, sizeof(alive));
            ub = savedUb; rootSpent = savedSpent; startLB = savedLB; bestTotal = savedTotal;
            rebuildConflictList();
            g_lastStarLB = -1;
            rootPackingValid = false;
        } else if (g_capScale * 2 <= g_autoD && aliveNow <= g_autoDMaxN
                   && (long long)NV * (NV - 1) / 2 * g_capScale * 2 < INF) {
            memcpy(autoS, s, sizeof(s));
            memcpy(autoAlive, alive, sizeof(alive));
            savedUb = ub; savedSpent = rootSpent; savedLB = startLB; savedTotal = bestTotal;
            prevGap = gap; prevAlive = aliveNow;
            for (int i = 0; i < NV; i++) for (int j = 0; j < NV; j++)
                if (s[i][j] < INF && s[i][j] > -INF) s[i][j] *= 2;
            g_capScale *= 2;
            ub *= 2; rootSpent *= 2; bestTotal *= 2;
            rebuildConflictList();
            goto rootPass;
        }
    }

    memcpy(snap, s, sizeof(s));
    memcpy(snapAlive, alive, sizeof(alive));
    int res = -1;
    auto feasible = [&](int l) {
        memcpy(s, snap, sizeof(s));
        memcpy(alive, snapAlive, sizeof(alive));
        rebuildConflictList();
        LIMIT = l;
        g_sbLive = false;
        if (g_nodeStar >= 0 && g_sbInc) {
            // The trial's star packing: the root's final packing when it is valid for this
            // (identical) instance, else built once here. The search maintains it
            // incrementally. A packing above l already decides the trial.
            int sb;
            if (rootPackingValid) { sbRestoreState(); sb = sbBound; }
            else { sb = starBoundLS(l, g_nodeStar > 0 ? g_nodeStar : 1); sbCompact(); sbJournal.clear(); }
            if (sb > l) return false;
            g_sbLive = true;
        }
        bool track = g_sbTrack; g_sbTrack = g_sbLive;
        bool ok = dfs(0, 0);
        g_sbTrack = track;
        g_sbLive = false;
        return ok;
    };
    if (depth == 0) if (const char *fl = getenv("DUAL_FIXLEVEL")) {
        int l = atoi(fl);
        bool ok = feasible(l);
        fprintf(stderr, "fixlevel l=%d startLB=%d feasible=%d nodes=%ld\n", l, startLB, (int)ok, g_nodeCount);
        return rootSpent + l;
    }
    // The heuristic clustering costs ub on the original instance and every root force is a
    // necessary condition for any solution <= ub, so ub-rootSpent is feasible on the reduced
    // instance without a trial: the driver is a straight binary search on (startLB-1, ub-rootSpent].
    // Every achievable cost is a multiple of D (all pair weights are), so the search runs in
    // units of D: level u means budget D*u, and a bound b rules out every u < ceil(b/D).
    const long long D = g_capScale;
    long long lo = ((long long)startLB + D - 1) / D - 1;
    long long hi;
    if (ub < INF) {
        hi = (ub - rootSpent) / D;
        if (hi <= lo) hi = lo + 1;
    } else if (getenv("IDALINEAR")) {
        for (long long u = lo + 1;; u++) if (feasible((int)(D * u))) { res = (int)(D * u); break; }
        return rootSpent + res;
    } else {
        long long step = 1; hi = lo + 1;
        while (!feasible((int)(D * hi))) { lo = hi; step *= 2; hi = lo + step; }
    }
    while (hi - lo > 1) {
        long long mid = lo + (hi - lo) / 2;
        if (feasible((int)(D * mid))) hi = mid; else lo = mid;
    }
    res = (int)(D * hi);
    PHASE("search");
    return rootSpent + res;
}

}  // namespace MG

static int solveOneGraph(int N) {
    for (int i = 0; i < N; i++) comp[i] = -1;
    int total = 0;
    for (int r = 0; r < N; r++) {
        if (comp[r] != -1) continue;
        int top = 0, m = 0;
        stk[top++] = r; comp[r] = 1;
        while (top) {
            int x = stk[--top];
            members[m++] = x;
            for (int y = 0; y < N; y++)
                if (comp[y] == -1 && y != x && grid[x][y] > 0) { comp[y] = 1; stk[top++] = y; }
        }
        if (m < 3) continue;
        if (m > MG::MAXV) {
            fprintf(stderr, "FATAL: component size %d exceeds MAXV=%d -- refusing to silently "
                            "corrupt the answer (this used to overflow MG::s[][]/rcap[][] and "
                            "return a wrong near-zero result instead of erroring).\n", m, MG::MAXV);
            exit(2);
        }
        MG::g_capScale = MG::g_fixedD;
        if ((long long)m * (m - 1) / 2 * MG::g_capScale >= MG::INF) {
            fprintf(stderr, "FATAL: CAPSCALE=%d on a %d-vertex component can exceed INF\n", MG::g_capScale, m);
            exit(2);
        }
        MG::NV = m;
        memset(MG::s, 0, sizeof(MG::s));
        for (int a = 0; a < m; a++)
            for (int b = 0; b < m; b++)
                if (a != b) MG::s[a][b] = grid[members[a]][members[b]] * MG::g_capScale;
        if (getenv("BTRACE")) { fprintf(stderr, "members map:"); for (int a = 0; a < m; a++) fprintf(stderr, " %d->%d", a, members[a]); fprintf(stderr, "\n"); }
        for (int i = 0; i < m; i++) MG::alive[i] = true;
        MG::rebuildConflictList();
        total += MG::solveLoadedInstance(m, 0) / MG::g_capScale;
        fprintf(stderr, "component n=%d finalD=%d\n", m, MG::g_capScale);
    }
    return total;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: startrail <oracle|gr> [root_budget_ms] [file] [node_slack] [node_budget_ms]\n");
        return 1;
    }
    // root_budget_ms/node_slack/node_budget_ms positions are accepted but unused now
    // that the root and per-node dual bounds are gone -- kept so existing invocations
    // (headtohead.sh, fc_hardset.sh, etc.) don't need their argv layout updated.
    if (const char *e = getenv("DUAL_NODECAP")) MG::g_nodeCap = atol(e);
    if (const char *e = getenv("RED")) MG::g_reduce = atoi(e);
    if (const char *e = getenv("LBK")) MG::g_lbRestarts = atoi(e);
    if (const char *e = getenv("LS")) MG::g_lsRounds = atoi(e);
    if (const char *e = getenv("LSF")) MG::g_lsFactor = atof(e);
    if (const char *e = getenv("LSMODE")) MG::g_lsMode = atoi(e);
    if (const char *e = getenv("STARROUNDS")) MG::g_starRounds = atoi(e);
    if (getenv("PROFILE")) MG::g_profile = true;
    if (const char *e = getenv("BRANCH")) MG::g_branchRule = atoi(e);
    if (const char *e = getenv("ROOT")) MG::g_rootPhase = atoi(e);
    if (const char *e = getenv("UBK")) MG::g_ubRestarts = atoi(e);
    if (const char *e = getenv("FCNODE")) MG::g_fcNode = atoi(e);
    if (const char *e = getenv("FCNODEMAX")) MG::g_fcNodeMaxN = atoi(e);
    if (const char *e = getenv("STARFC")) MG::g_starFc = atoi(e);
    if (const char *e = getenv("STARLB")) MG::g_starLbRounds = atoi(e);
    if (const char *e = getenv("STARLBMS")) MG::g_starLbMs = atof(e);
    if (const char *e = getenv("SBWORK")) MG::g_sbWorkCap = atoll(e) * 1000000LL;
    if (getenv("DEPTHTRACE")) MG::g_depthTrace = true;
    if (const char *e = getenv("SMALLCOMP")) MG::g_smallCompMax = atoi(e);
    if (const char *e = getenv("SBCANDK")) MG::g_sbCandK = atoi(e);
    if (getenv("PHASETRACE")) MG::g_phaseTrace = true;
    if (const char *e = getenv("NODESTAR")) MG::g_nodeStar = atoi(e);
    if (const char *e = getenv("NODESTARMAX")) MG::g_nodeStarMaxN = atoi(e);
    if (const char *e = getenv("SBINC")) MG::g_sbInc = atoi(e);
    if (const char *e = getenv("SBWARM")) MG::g_sbWarm = atoi(e);
    if (const char *e = getenv("ROOTROUNDS")) MG::g_rootRounds = atoi(e);
    if (getenv("SBCOMPARE")) MG::g_sbCompare = 1;
    if (const char *e = getenv("SBRESEED")) MG::g_sbReseed = atoi(e);
    if (const char *e = getenv("SBCLOSE")) MG::g_sbHelpClose = atoi(e);
    if (const char *e = getenv("SBCLOSEK")) MG::g_sbCloseK = atoi(e);
    if (const char *e = getenv("UBREFRESH")) MG::g_ubRefresh = atoi(e);
    if (const char *e = getenv("TIMELIMIT")) MG::g_timeLimitSec = atof(e);
    if (const char *e = getenv("AUTOD")) MG::g_autoD = atoi(e);
    if (const char *e = getenv("AUTODMAXN")) MG::g_autoDMaxN = atoi(e);
    if (const char *e = getenv("CAPSCALE")) { MG::g_fixedD = atoi(e) > 1 ? atoi(e) : 1; MG::g_autoD = 1; }
    if (const char *e = getenv("PROBE")) MG::g_probe = atoi(e);
    if (const char *e = getenv("STRICT")) MG::g_strict = atoi(e);
    if (const char *e = getenv("PROBEFILL")) MG::g_probeFill = atoi(e);
    if (const char *e = getenv("PROBEMAX")) MG::g_probeMax = atol(e);
    if (const char *e = getenv("PROBEFULL")) MG::g_probeFull = atoi(e);
    if (const char *e = getenv("PROBEPRE")) MG::g_probePre = atoi(e);
    MG::g_t0 = std::chrono::steady_clock::now();

    if (!strcmp(argv[1], "oracle")) {
        int T; readOracleAll(T);
        while (T--) {
            int N = readOracleN();
            printf("%d\n", solveOneGraph(N));
        }
        fprintf(stderr, "nodestar_calls=%ld nodestar_wins=%ld nodestar_prunes=%ld root_forced=%ld node_forced=%ld fc_infeasible=%ld red_forbid=%ld red_merge=%ld ls_tried=%ld ls_accept=%ld ls_reject=%ld dfs_nodes=%ld\n",
                MG::g_nodeStarCalls, MG::g_nodeStarWins, MG::g_nodeStarPrunes, MG::g_rootForced, MG::g_nodeForced, MG::g_fcInfeasible, MG::g_redForbid, MG::g_redMerge, MG::g_lsTried, MG::g_lsAccept, MG::g_lsReject, MG::g_nodeCount);
    } else {
        FILE *f = argc > 3 ? fopen(argv[3], "r") : stdin;
        if (!f) { fprintf(stderr, "cannot open %s\n", argv[3]); return 1; }
        int N; readGrCase(f, N);
        int res = solveOneGraph(N);
        fprintf(stderr, "nodestar_calls=%ld nodestar_wins=%ld nodestar_prunes=%ld root_forced=%ld node_forced=%ld fc_infeasible=%ld red_forbid=%ld red_merge=%ld ls_tried=%ld ls_accept=%ld ls_reject=%ld dfs_nodes=%ld\n",
                MG::g_nodeStarCalls, MG::g_nodeStarWins, MG::g_nodeStarPrunes, MG::g_rootForced, MG::g_nodeForced, MG::g_fcInfeasible, MG::g_redForbid, MG::g_redMerge, MG::g_lsTried, MG::g_lsAccept, MG::g_lsReject, MG::g_nodeCount);
        printf("%d\n", res);
    }
    fprintf(stderr, "ls_cand_hist(0..6,7+):");
    for (int i = 0; i < 8; i++) fprintf(stderr, " %ld", MG::g_lsCandHist[i]);
    fprintf(stderr, "\n");
    if (MG::g_profile && MG::g_profCalls > 0) {
        double us = 1e-3;   // ns -> us
        fprintf(stderr, "profile calls=%ld  source=%.1fus reset=%.1fus sweep=%.1fus ls=%.1fus star=%.1fus restarts=%.1fus  (avg/call)\n",
                MG::g_profCalls,
                MG::g_profSource * us / MG::g_profCalls, MG::g_profReset * us / MG::g_profCalls,
                MG::g_profSweep * us / MG::g_profCalls, MG::g_profLS * us / MG::g_profCalls,
                MG::g_profStar * us / MG::g_profCalls, MG::g_profRestarts * us / MG::g_profCalls);
    }
    return 0;
}
