#!/bin/bash
# Builds a Linux KaPoCE exact binary with its Release flags, using MSYS2's header-only Boost, into bin/kapoce_exact
export PATH=/usr/bin:/bin
cd "$(dirname "$0")/../external/kapoce" || exit 1
B=$HOME/kapoce-build; rm -rf "$B"; mkdir -p "$B/inc/cluster_editing" "$B/obj"
ln -s /mnt/c/msys64/ucrt64/include/boost "$B/inc/boost"
sed 's/@[A-Za-z_]*@//g' cluster_editing/data_path.h.in > "$B/inc/cluster_editing/data_path.h"
FLAGS="-O3 -DNDEBUG -mtune=native -march=native -std=c++17 -pthread -w -I. -I$B/inc -Igoogletest/googletest/include -Igoogletest/googlemock/include"
SRC="cluster_editing/application/exact.cc $(find cluster_editing -name '*.cpp' | grep -v 'application/\|command_line')"
printf '%s\n' $SRC | xargs -P 6 -I{} bash -c 'o='"$B"'/obj/$(echo {} | tr / _).o; g++ '"$FLAGS"' -c {} -o $o || echo FAILED {}' 2>&1 | tail -12
g++ -O3 -pthread "$B"/obj/*.o -o "$B/exact" 2>&1 | tail -8 || exit 1
cp "$B/exact" ../../bin/kapoce_exact && md5sum ../../bin/kapoce_exact
