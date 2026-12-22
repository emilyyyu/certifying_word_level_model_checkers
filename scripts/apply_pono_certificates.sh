#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  echo "usage: $0 PONO_SOURCE_DIRECTORY" >&2
  exit 2
fi

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
expected=fe3f751590262d12e420ea810af7d22eb74020c5
actual=$(git -C "$1" rev-parse HEAD)
if [ "$actual" != "$expected" ]; then
  echo "certificate patch requires Pono commit $expected (found $actual)" >&2
  exit 2
fi

base_patch="$script_dir/../pono/certifying-pono.patch"
ufar_patch="$script_dir/../pono/certified-ufar.patch"

git -C "$1" apply --check "$base_patch"
git -C "$1" apply "$base_patch"
git -C "$1" apply --check "$ufar_patch"
git -C "$1" apply "$ufar_patch"
