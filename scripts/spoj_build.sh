#!/bin/bash
# Regenerates src/startrail_spoj.cpp (short, for submission) and startrail_spoj_full.cpp, then builds test binaries
cd "$(dirname "$0")/.." || exit 1
python3 scripts/make_spoj.py || exit 1
g++ -O2 -std=c++14 -w -o bin/startrail_spoj src/startrail_spoj.cpp || exit 1
g++ -O2 -std=c++14 -w -DSPOJ_CAP=100000 -o bin/startrail_spoj_nocap src/startrail_spoj.cpp || exit 1
echo built
