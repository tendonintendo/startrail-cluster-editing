#!/bin/bash
# Builds the single solver binary bin/startrail from src/startrail.cpp (Linux build, compiled under WSL).
# usage: ./build.sh          build only
#        ./build.sh --check  build, then run the 1200-case exactness gate
# The binary needs no environment variables: automatic D and all solver settings are built in.
cd "$(dirname "$0")" || exit 1
mkdir -p bin
echo "building bin/startrail ..."
wsl -e g++ -O2 -march=native -std=c++17 -w -o bin/startrail src/startrail.cpp || { echo "build failed"; exit 1; }
echo "built: $(md5sum bin/startrail | cut -d' ' -f1)"
if [ "$1" = "--check" ]; then
  wsl -e bash -c "bin/startrail oracle < data/gate/oracle_test.in > bin/oracle.out 2>/dev/null"
  bad=$(diff <(tr -d '\r' < data/gate/oracle_test.exp) bin/oracle.out | grep -c '^<')
  echo "exactness gate: $bad mismatches of $(wc -l < bin/oracle.out) answers"
  rm -f bin/oracle.out
  [ "$bad" = 0 ] || exit 1
fi
