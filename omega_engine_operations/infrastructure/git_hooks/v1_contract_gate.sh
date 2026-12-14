#!/usr/bin/env sh
# omega.contract.v1 pre-push gate (POSIX fallback for the pwsh script).
#
# Runs the REAL v1 contract corpus gate (omega_contracts/tests/v1_corpus_gate.rs)
# and exits with its status. `.git/hooks/pre-push` calls this when pwsh is absent.
# It was missing on disk, which made the hook fail on every push.
#
# Emergency skip: export OMEGA_SKIP_V1_GATE=1 (prints a residual line so a
# caller can tell a skip from a pass).
#
# Exit codes: 0 pass or operator skip; 1 not a git repository; 3 cargo not on
# PATH; any other nonzero is the corpus gate's own failure.

if [ "$OMEGA_SKIP_V1_GATE" = "1" ]; then
  echo "v1 gate: SKIPPED (OMEGA_SKIP_V1_GATE=1)."
  echo "OMEGA_V1_GATE_RESIDUAL=SKIPPED_BY_OPERATOR"
  exit 0
fi

repo_root="$(git rev-parse --show-toplevel 2>/dev/null)"
if [ -z "$repo_root" ]; then
  echo "v1 gate: REFUSED NOT_A_REPOSITORY: not inside a git work tree." 1>&2
  exit 1
fi

if ! command -v cargo >/dev/null 2>&1; then
  echo "v1 gate: REFUSED CARGO_UNAVAILABLE: cargo not found on PATH; contracts not validated." 1>&2
  exit 3
fi

cd "$repo_root/omega_engine/crates_rs" || exit 1
cargo test -j 1 -p omega_contracts --test v1_corpus_gate --quiet
status=$?
if [ "$status" -ne 0 ]; then
  echo "v1 gate: FAILED (exit $status) — a v1 contract did not validate." 1>&2
fi
exit $status
