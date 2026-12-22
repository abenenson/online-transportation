#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if (( $# > 1 )) || [[ $# == 1 && $1 != --wfail ]]; then
  echo "Usage: $0 [--wfail]" >&2
  exit 2
fi

if grep -nE '\b(axiom|sorry|admit|native_decide|unsafe|extern|implemented_by)\b' \
    OnlineTransportation.lean OnlineTransportation/*.lean; then
  exit 1
else
  test "$?" = 1
fi
lake build --wfail OnlineTransportation \
  OnlineTransportation.MatchingChecks OnlineTransportation.CompanionChecks
python3 -IB scripts/audit.py
