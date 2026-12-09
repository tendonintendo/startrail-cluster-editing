#!/bin/bash
# Resumable validation of the benchmark: (1) the D=2 solves rerun with AUTOD=1 on the same binary,
# (2) KaPoCE rerun on all 100 instances under the same setup as benchmark.sh.
# usage: ./validate.sh [-P parallel] [-T seconds] [-F] [-s] [-d dir]
#   -P  concurrent runs (default 4, the same as the benchmark)
#   -T  time limit per instance (default 1800)
#   -F  set earlier results aside and start over
#   -s  print the summary and exit
#   -d  results folder (default results/validate)
# Stop any time with Ctrl-C, or shut the laptop down: rerunning continues where it stopped.
cd "$(dirname "$0")" || exit 1

P=4; TL=1800; FRESH=0; STATUS=0; DIR=results/validate
while getopts "P:T:Fsd:" o; do
  case $o in P) P=$OPTARG ;; T) TL=$OPTARG ;; F) FRESH=1 ;; s) STATUS=1 ;; d) DIR=$OPTARG ;; *) exit 1 ;; esac
done

BENCH=results/benchmark/results.tsv
CSV=results/overnight_run/results.csv
ABL=$DIR/autod1.tsv
KAP=$DIR/kapoce.tsv
SUMS=$DIR/binaries.md5
mkdir -p "$DIR"

# Prints both comparisons from whatever has finished so far.
summary() {
  awk 'FILENAME == ARGV[1] { split($0, r, "\t"); rc[r[1]] = r[2]; ans[r[1]] = r[3]; cpu[r[1]] = r[5]; d[r[1]] = r[7]; next }
    { split($0, a, "\t"); n = a[1]; t++
      if (a[2] == 0) { s++; c = sprintf("%ss", a[5]) } else c = "TIMEOUT"
      if (a[2] == 0 && a[3] != ans[n]) bad = bad " " n
      line = line sprintf("  %-9s D=2 %9ss   AUTOD=1 %s\n", n, cpu[n], c) }
    END { printf "\nAUTOD=1 on the D=2 solves: %d finished, %d still solved\n%s", t, s, line
          if (bad != "") printf "  ANSWER MISMATCH:%s\n", bad }' "$BENCH" "$ABL"
  awk 'FILENAME == ARGV[1] { split($0, r, "\t"); seen[r[1]] = 1; if (r[2] == 0 && r[3] != "-") { ans[r[1]] = r[3]; cpu[r[1]] = r[5] }; next }
    FILENAME == ARGV[2] { split($0, k, ","); if (FNR > 1 && k[7] != "") old++; next }
    { split($0, a, "\t"); n = a[1]; t++
      if (a[2] == 0) { kap++; kc[n] = a[5] }
      if (a[2] == 0 && (n in ans) && a[3] != ans[n]) bad = bad " " n
      if (a[2] == 0 && !(n in ans)) ko = ko " " n
      if (a[2] != 0 && (n in ans)) oo = oo " " n
      if (a[2] == 0 && (n in ans)) { both++; ours += cpu[n]; them += a[5]
        if (cpu[n] + 1 < a[5]) f++; else if (a[5] + 1 < cpu[n]) l++; else e++ } }
    END { ot = 0; for (x in ans) ot++
      printf "\nKaPoCE rerun: %d of 100 finished\n  startrail %d of 100   KaPoCE rerun %d so far   KaPoCE in September %d\n", t, ot, kap, old
      printf "  ours only so far:%s\n  KaPoCE only:%s\n", oo, ko
      printf "  both solved %d: CPU ours %.0fs, KaPoCE %.0fs; ours faster by >1s %d, KaPoCE faster by >1s %d, within 1s %d\n", both, ours, them, f, l, e
      if (bad != "") printf "  ANSWER MISMATCH:%s\n", bad }' "$BENCH" "$CSV" "$KAP"
}

touch "$ABL" "$KAP"
if [ "$STATUS" = 1 ]; then summary; exit 0; fi

[ -f bin/kapoce_exact ] || { echo "bin/kapoce_exact not found: run 'wsl -e bash scripts/build_kapoce.sh' first"; exit 1; }
DUALSUM=$(md5sum bin/startrail | cut -d' ' -f1)
if [ "$DUALSUM" != "$(cat results/benchmark/binary.md5)" ]; then
  echo "bin/startrail is not the binary that produced the benchmark: this comparison needs the same one."
  exit 1
fi
SUM="$DUALSUM $(md5sum bin/kapoce_exact | cut -d' ' -f1) $TL"
if [ "$FRESH" = 1 ]; then
  stamp=$(date +%Y%m%d-%H%M%S)
  [ -s "$ABL" ] && mv "$ABL" "$ABL.$stamp.bak"
  [ -s "$KAP" ] && mv "$KAP" "$KAP.$stamp.bak"
  rm -f "$SUMS"; touch "$ABL" "$KAP"
fi
if { [ -s "$ABL" ] || [ -s "$KAP" ]; } && [ -f "$SUMS" ] && [ "$(cat "$SUMS")" != "$SUM" ]; then
  echo "Binaries or time limit changed since these results were recorded. Use -F to start over."
  exit 1
fi
echo "$SUM" > "$SUMS"

wsl -e pkill -f bin/startrail 2>/dev/null
wsl -e pkill -f bin/kapoce_exact 2>/dev/null

stop_all() {
  echo; echo "stopping -- rerun ./validate.sh to continue"
  kill $(jobs -p) 2>/dev/null
  sleep 1
  wsl -e pkill -f bin/startrail 2>/dev/null
  wsl -e pkill -f bin/kapoce_exact 2>/dev/null
  exit 130
}
trap stop_all INT TERM

# Runs one case and records it only if it reached a real result.
run_case() {
  local mode=$1 i=$2 idx=$3 total=$4 tsv=$5 t0 t1 secs rc ans nodes cpu maxd what ours
  t0=$(date +%s)
  read -r rc ans nodes cpu maxd < <(wsl -e bash scripts/validate_one.sh "$mode" "$i" "$TL" "$DIR")
  t1=$(date +%s)
  secs=$((t1 - t0))
  ours=$(awk -F'\t' -v n="exact$i" '$1 == n { print ($2 == 0 ? $3 : "timeout") }' "$BENCH")
  case "$rc" in
    0) what="SOLVED $ans"
       if [ "$ours" != timeout ] && [ "$ours" != "$ans" ]; then what="$what MISMATCH vs startrail $ours !!!"; fi ;;
    4|124) what="TIMEOUT" ;;
    134|137|139) what="KILLED rc=$rc" ;;
    *) echo "[$idx/$total] exact$i interrupted (rc=${rc:-none}), will rerun"; return ;;
  esac
  printf "exact%s\t%s\t%s\t%s\t%s\t%s\t%s\n" "$i" "$rc" "$ans" "$secs" "$cpu" "$nodes" "$maxd" >> "$tsv"
  printf "[%3d/%d] %-6s exact%s  %-24s %6ss wall  %7ss cpu  startrail: %s\n" "$idx" "$total" "$mode" "$i" "$what" "$secs" "$cpu" "$ours"
}

# Runs the unfinished instances of one phase, P at a time.
run_phase() {
  local mode=$1 tsv=$2 list=$3 todo=() i idx total=0
  for i in $list; do
    total=$((total + 1))
    grep -q "^exact$i"$'\t' "$tsv" || todo+=("$i")
  done
  idx=$((total - ${#todo[@]}))
  echo "$mode: $idx already done, ${#todo[@]} to run, $P at a time, ${TL}s limit ($(date '+%H:%M:%S'))"
  for i in "${todo[@]}"; do
    while [ "$(jobs -rp | wc -l)" -ge "$P" ]; do wait -n; done
    idx=$((idx + 1))
    run_case "$mode" "$i" "$idx" "$total" "$tsv" &
  done
  wait
}

D2=$(awk -F'\t' '$2 == 0 && $7 == 2 { print $5, substr($1, 6) }' "$BENCH" | sort -n | cut -d' ' -f2)
ALL=$(awk -F, 'NR > 1 { t = ($7 != "") ? $6 : 99999999; print t, substr($1, 6) }' "$CSV" | sort -n | cut -d' ' -f2)
run_phase autod1 "$ABL" "$D2"
run_phase kapoce "$KAP" "$ALL"
summary
echo "finished $(date '+%H:%M:%S')"
