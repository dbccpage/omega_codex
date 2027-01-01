# Push the ANA-090-LGGR -> ANA-012-LGGR / ANA-100-CODA -> ANA-013-CODA rename branch
# Run from the root of your omega_codex checkout (PowerShell).
# The bundle contains exactly one commit (79400f117) on top of cfd7a26fc (main, PR #1971).

$Bundle = "$PSScriptRoot\rename-lggr-coda.bundle"

git fetch origin
git fetch $Bundle arlo/rename-lggr-coda-012-013
git push origin FETCH_HEAD:refs/heads/arlo/rename-lggr-coda-012-013

# Then open the PR (body is in PR_BODY.md next to this script):
#   gh pr create --base main --head arlo/rename-lggr-coda-012-013 `
#     --title "Rename ANA-090-LGGR -> ANA-012-LGGR and ANA-100-CODA -> ANA-013-CODA; fix all references" `
#     --body-file "$PSScriptRoot\PR_BODY.md"
# or open it in the browser:
#   https://github.com/dbccpage/omega_codex/compare/main...arlo/rename-lggr-coda-012-013?expand=1
