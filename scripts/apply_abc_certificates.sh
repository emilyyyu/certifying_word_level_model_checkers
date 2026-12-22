#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  echo "usage: $0 ABC_SOURCE_DIRECTORY" >&2
  exit 2
fi

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
expected=4669be7aff551411bb05fe724389300818625205
actual=$(git -C "$1" rev-parse HEAD)
if [ "$actual" != "$expected" ]; then
  echo "warning: patch was generated against ABC commit $expected (found $actual); attempting to apply anyway" >&2
fi
patch="$script_dir/../abc/patches/abc-pdr-witness.patch"
git -C "$1" apply --check "$patch"
git -C "$1" apply "$patch"
