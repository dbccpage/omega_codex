#!/usr/bin/env bash
# one Lean build at a time: mkdir is atomic
cd "$(dirname "$0")"
until mkdir .buildlock 2>/dev/null; do sleep 5; done
trap 'rmdir .buildlock' EXIT
timeout 900 lake build "$@" 2>&1
