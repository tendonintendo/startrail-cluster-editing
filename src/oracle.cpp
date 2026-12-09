// Exact cluster editing by subset-partition DP.  Independent of every other solver
// here; used only as a correctness oracle for small n.
#include <cstdio>
static int e[1 << 15], g[1 << 15];
static int adj[16];
int main() {
    int T;
    if (scanf("%d", &T) != 1) return 0;
    while (T--) {
        int n;
        scanf("%d", &n);
        for (int i = 0; i < n; i++) adj[i] = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                int x;
                scanf("%d", &x);
                if (x && i != j) adj[i] |= 1 << j;
            }
        int FULL = (1 << n) - 1;
        e[0] = 0;
        for (int S = 1; S <= FULL; S++) {
            int v = __builtin_ctz(S), R = S & (S - 1);
            e[S] = e[R] + __builtin_popcount(adj[v] & R);
        }
        g[0] = 0;
        for (int S = 1; S <= FULL; S++) {
            int low = S & (-S), best = 1 << 29;
            for (int Q = S; Q; Q = (Q - 1) & S) {
                if (!(Q & low)) continue;
                int k = __builtin_popcount(Q);
                int c = k * (k - 1) / 2 - 2 * e[Q] + g[S ^ Q];
                if (c < best) best = c;
            }
            g[S] = best;
        }
        printf("%d\n", e[FULL] + g[FULL]);
    }
    return 0;
}
