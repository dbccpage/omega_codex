# Force-push the REBASED rename over PR #2006's branch
# Run from the root of your omega_codex checkout (PowerShell).
# If the execution policy blocks running this file, run the three git commands directly.
#
# The v2 bundle contains exactly one commit (3742d87ab) on top of d92acfec2
# (current main, PR #2005) - the same rename as 79400f117, replayed on current
# main so PR #2006 no longer conflicts. The push is a force-push, leased
# against the old head 79400f117: it will refuse if the branch moved since.

$Bundle = "$PSScriptRoot\rename-lggr-coda-v2.bundle"

git fetch origin
git fetch $Bundle arlo/rename-lggr-coda-012-013
git push "--force-with-lease=arlo/rename-lggr-coda-012-013:79400f117e08bff26a7502aa021bba476ed85e8f" origin FETCH_HEAD:refs/heads/arlo/rename-lggr-coda-012-013

# PR #2006 follows the branch automatically:
#   https://github.com/dbccpage/omega_codex/pull/2006
