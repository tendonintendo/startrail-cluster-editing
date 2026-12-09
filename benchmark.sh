#!/bin/bash
# Resumable benchmark of bin/startrail over all 100 public PACE exact instances, from Git Bash.
# usage: ./benchmark.sh [-P parallel] [-T seconds] [-F] [-s]
#   -P  concurrent runs (default 4; WSL has about 7.8 GB)
#   -T  time limit per instance (default 1800)
#   -F  set earlier results aside and start over
#   -s  print the scoreboard and exit
# Stop any time with Ctrl-C, or just shut the laptop down: rerunning continues where it stopped.
# An instance is recorded only once it has a real result, so anything cut off is simply rerun.
# Results are tied to one binary: resuming with a different bin/startrail is refused.
cd "$(dirname "$0")" || exit 1

P=4; TL=1800; FRESH=0; STATUS=0
while getopts "P:T:Fs" o; do
  case $o in P) P=$OPTARG ;; T) TL=$OPTARG ;; F) FRESH=1 ;; s) STATUS=1 ;; *) exit 1 ;; esac
done

CSV=results/overnight_run/results.csv
DIR=results/benchmark
TSV=$DIR/results.tsv
BINSUM=$DIR/binary.md5
mkdir -p "$DIR"

# Scoreboard: this run against KaPoCE's answers in the earlier 30-minute benchmark.
scoreboard() {
  awk 'FILENAME == ARGV[1] { split($0, r, "\t"); if (r[2] == 0 && r[3] != "-") ans[r[1]] = r[3]; seen[r[1]] = 1; next }
    FNR > 1 { split($0, c, ",")
      n = c[1]; k = c[7]; total++
      if (n in seen) done++
      if (n in ans) ours++
      if (k != "") kap++
      if ((n in ans) && k == "") oo = oo " " n
      if (k != "" && !(n in ans) && (n in seen)) ko = ko " " n
      if ((n in ans) && k != "" && ans[n] != k) bad = bad " " n }
    END { printf "\nscoreboard: %d of %d instances finished\n  ours %d   KaPoCE (earlier benchmark) %d\n", done, total, ours, kap
          printf "  ours only:%s\n  KaPoCE only so far:%s\n", oo, ko
          if (bad != "") printf "  MISMATCH WITH KAPOCE:%s\n", bad }' "$TSV" "$CSV"
}

touch "$TSV"
if [ "$STATUS" = 1 ]; then scoreboard; exit 0; fi

[ -f bin/startrail ] || { echo "bin/startrail not found: run ./build.sh --check first"; exit 1; }
SUM=$(md5sum bin/startrail | cut -d' ' -f1)
if [ "$FRESH" = 1 ]; then
  [ -s "$TSV" ] && mv "$TSV" "$TSV.$(date +%Y%m%d-%H%M%S).bak"
  rm -f "$BINSUM"; touch "$TSV"
fi
if [ -s "$TSV" ] && [ -f "$BINSUM" ] && [ "$(cat "$BINSUM")" != "$SUM" ]; then
  echo "bin/startrail changed since these results were recorded."
  echo "Rebuild the original, or use -F to start over: mixing binaries would defeat the point of this run."
  exit 1
fi
echo "$SUM" > "$BINSUM"

# Clear solvers left behind by an interrupted run.
wsl -e pkill -f bin/startrail 2>/dev/null

stop_all() {
  echo; echo "stopping -- rerun ./benchmark.sh to continue"
  kill $(jobs -p) 2>/dev/null
  sleep 1
  wsl -e pkill -f bin/startrail 2>/dev/null
  exit 130
}
trap stop_all INT TERM

# Quick instances first, unsolved ones last, so an early stop loses as little as possible.
ORDER=$(awk -F, 'NR > 1 { t = ($4 != "") ? $3 : 99999999; print t, substr($1, 6) }' "$CSV" | sort -n | cut -d' ' -f2)

run_case() {
  local i=$1 idx=$2 total=$3 t0 t1 secs rc ans nodes cpu maxd kap what
  t0=$(date +%s)
  read -r rc ans nodes cpu maxd < <(wsl -e bash scripts/bench_one.sh "$i" "$TL")
  t1=$(date +%s)
  secs=$((t1 - t0))
  kap=$(awk -F, -v n="exact$i" '$1 == n { print ($7 == "" ? "failed" : $7) }' "$CSV")
  case "$rc" in
    0) if [ "$ans" = "-" ]; then echo "[$idx/$total] exact$i interrupted, will rerun"; return; fi
       what="SOLVED $ans"
       if [ "$kap" != "failed" ] && [ "$kap" != "$ans" ]; then what="$what MISMATCH vs KaPoCE $kap !!!"; fi ;;
    4|124) what="TIMEOUT" ;;
    134|137|139) what="KILLED rc=$rc" ;;
    *) echo "[$idx/$total] exact$i interrupted (rc=${rc:-none}), will rerun"; return ;;
  esac
  printf "exact%s\t%s\t%s\t%s\t%s\t%s\t%s\n" "$i" "$rc" "$ans" "$secs" "$cpu" "$nodes" "$maxd" >> "$TSV"
  printf "[%3d/%d] exact%s  %-24s %6ss wall  %7ss cpu  nodes=%-8s D=%-2s KaPoCE: %s\n" "$idx" "$total" "$i" "$what" "$secs" "$cpu" "$nodes" "$maxd" "$kap"
}

todo=()
for i in $ORDER; do
  grep -q "^exact$i"$'\t' "$TSV" || todo+=("$i")
done
total=100
done_n=$((total - ${#todo[@]}))
echo "binary $SUM"
echo "$done_n already done, ${#todo[@]} to run, $P at a time, ${TL}s limit ($(date '+%H:%M:%S'))"

idx=$done_n
for i in "${todo[@]}"; do
  while [ "$(jobs -rp | wc -l)" -ge "$P" ]; do wait -n; done
  idx=$((idx + 1))
  run_case "$i" "$idx" "$total" &
done
wait
scoreboard
echo "finished $(date '+%H:%M:%S')"
