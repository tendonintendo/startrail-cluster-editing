#!/bin/bash
# Runs one instance with bin/startrail inside WSL; prints "rc answer nodes cpu_seconds max_D" on one line
# usage: bench_one.sh <NNN> <timelimit-sec>
cd "$(dirname "$0")/.." || exit 1
i=$1; tl=$2
out=results/benchmark/logs; mkdir -p "$out"
TIMEFORMAT='%U %S'
cpu=$( { time { timeout $((tl + 60)) env TIMELIMIT=$tl bin/startrail gr 1 data/pace/exact/exact$i.gr -1 0 > $out/$i.out 2> $out/$i.err; echo "$?" > $out/$i.rc; }; } 2>&1 | awk '{printf "%.1f", $1 + $2}')
rc=$(cat $out/$i.rc)
ans=$(tail -1 $out/$i.out)
nodes=$(grep -o "dfs_nodes=[0-9]*" $out/$i.err | cut -d= -f2 | tail -1)
maxd=$(grep -o "finalD=[0-9]*" $out/$i.err | cut -d= -f2 | sort -n | tail -1)
echo "$rc ${ans:--} ${nodes:--} ${cpu:--} ${maxd:--}"
