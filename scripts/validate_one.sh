#!/bin/bash
# Runs one validation case inside WSL; prints "rc answer nodes cpu_seconds max_D" on one line
# usage: validate_one.sh <autod1|kapoce> <NNN> <timelimit-sec> <output-dir>
cd "$(dirname "$0")/.." || exit 1
mode=$1; i=$2; tl=$3; dir=$4
out=$dir/logs/$mode; mkdir -p "$out"
g=data/pace/exact/exact$i.gr
TIMEFORMAT='%U %S'
if [ "$mode" = autod1 ]; then
  cpu=$( { time { timeout $((tl + 60)) env AUTOD=1 TIMELIMIT=$tl bin/startrail gr 1 $g -1 0 > $out/$i.out 2> $out/$i.err; echo "$?" > $out/$i.rc; }; } 2>&1 | awk '{printf "%.1f", $1 + $2}')
  ans=$(tail -1 $out/$i.out)
  nodes=$(grep -o "dfs_nodes=[0-9]*" $out/$i.err | cut -d= -f2 | tail -1)
  maxd=$(grep -o "finalD=[0-9]*" $out/$i.err | cut -d= -f2 | sort -n | tail -1)
else
  cpu=$( { time { timeout $tl bin/kapoce_exact < $g > $out/$i.out 2> $out/$i.err; echo "$?" > $out/$i.rc; }; } 2>&1 | awk '{printf "%.1f", $1 + $2}')
  ans=-
  [ "$(cat $out/$i.rc)" = 0 ] && ans=$(grep -cE '^[0-9]+ [0-9]+$' $out/$i.out)
  nodes=-; maxd=-
fi
echo "$(cat $out/$i.rc) ${ans:--} ${nodes:--} ${cpu:--} ${maxd:--}"
