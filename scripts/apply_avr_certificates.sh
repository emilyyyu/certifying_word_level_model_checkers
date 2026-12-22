#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  echo "usage: $0 AVR_SOURCE_DIRECTORY" >&2
  exit 2
fi

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
expected=9a76dc632066c4416cebccda3a4974a4f8adede8
actual=$(git -C "$1" rev-parse HEAD)
if [ "$actual" != "$expected" ]; then
  echo "certificate patch requires AVR commit $expected (found $actual)" >&2
  exit 2
fi
patch="$script_dir/../avr/certifying-avr.patch"
git -C "$1" apply --check "$patch"
git -C "$1" apply "$patch"
