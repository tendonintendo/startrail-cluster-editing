#!/bin/bash
# Exactness gate for the SPOJ build: uncapped against the 1200 oracle answers, capped against the same answers with >12 mapped to -1
cd "$(dirname "$0")/.." || exit 1
tr -d '\r' < data/gate/oracle_test.exp > bin/o.exp
s=$(date +%s.%N); bin/startrail_spoj_nocap < data/gate/oracle_test.in > bin/o.nc 2>/dev/null; rc1=$?; e=$(date +%s.%N)
echo "uncapped rc=$rc1 mismatches=$(diff bin/o.exp bin/o.nc | grep -c '^<') of $(wc -l < bin/o.nc) in $(echo "$e-$s"|bc)s"
awk '{print ($1>12)?-1:$1}' bin/o.exp > bin/o.exp12
s=$(date +%s.%N); bin/startrail_spoj < data/gate/oracle_test.in > bin/o.c 2>/dev/null; rc2=$?; e=$(date +%s.%N)
echo "capped   rc=$rc2 mismatches=$(diff bin/o.exp12 bin/o.c | grep -c '^<') of $(wc -l < bin/o.c) in $(echo "$e-$s"|bc)s"
rm -f bin/o.exp bin/o.exp12 bin/o.nc bin/o.c
