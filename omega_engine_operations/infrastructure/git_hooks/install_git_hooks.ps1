#!/usr/bin/env pwsh
# Installs the repo's tracked git hooks by pointing core.hooksPath at .githooks/.
# Idempotent; run once per clone AND after `git worktree add` (see below).
# Because hooksPath tracks the directory, future updates to the tracked hooks
# apply automatically -- no re-install needed for hook CONTENT changes.
#
# Why the path is RELATIVE (".githooks", not an absolute path): git runs hooks
# with the working directory at the top of the INVOKING worktree, so a relative
# hooksPath makes each worktree run its own checked-out tracked hooks rather
# than the main checkout's copy (which may sit on an unrelated branch).
#
# Why this clears worktree-scoped config: when extensions.worktreeConfig is on,
# `.git/config.worktree` and `.git/worktrees/<name>/config.worktree` OVERRIDE the
# local config this script writes. A stale core.hooksPath there silently wins.
# 2026-07-18: every worktree carried exactly such an override, pinning hooks to
# `<main>/.git/hooks` -- a directory containing no gates -- so the pre-commit,
# commit-msg AND pre-push gates were dead repo-wide while still appearing
# installed. Clearing the overrides on every run is what makes this convergent.

$ErrorActionPreference = 'Stop'

$repoRoot = (git rev-parse --show-toplevel 2>$null)
if (-not $repoRoot) {
    Write-Error 'install_git_hooks: not a git repo.'
    exit 1
}

Push-Location $repoRoot
try {
    $required = @('pre-commit', 'commit-msg', 'pre-push', 'prepare-commit-msg')

    # Refuse to install a hole. A deleted gate must fail loudly here rather than
    # install as a silent no-op (2026-07-17: an unrelated docs commit deleted
    # .githooks/pre-commit and nothing surfaced it for a day).
    $missing = @($required | Where-Object { -not (Test-Path (Join-Path '.githooks' $_)) })
    if ($missing.Count -gt 0) {
        Write-Error ("install_git_hooks: BLOCKED -- tracked hook(s) missing from .githooks/: {0}. " -f ($missing -join ', ') +
                     "Restore them (e.g. `git checkout <last-good> -- .githooks/<hook>`) before installing.")
        exit 1
    }

    git config core.hooksPath .githooks

    # Clear stale worktree-scoped overrides in EVERY worktree -- they outrank the
    # value just written. `git config --unset` exits 5 when the key is absent,
    # which is the normal healthy case, not an error.
    foreach ($line in (git worktree list --porcelain)) {
        if ($line -notmatch '^worktree (.+)$') { continue }
        $wt = $Matches[1]
        git -C $wt config --worktree --unset core.hooksPath 2>$null
        if ($LASTEXITCODE -eq 0) {
            Write-Host "  cleared stale hooksPath override: $wt"
        }
        elseif ($LASTEXITCODE -ne 5) {
            Write-Warning "install_git_hooks: could not clear core.hooksPath override in $wt (exit $LASTEXITCODE)."
        }
    }

    # Make the hooks executable (matters on POSIX; harmless/no-op on Windows).
    if (Get-Command chmod -ErrorAction SilentlyContinue) {
        chmod +x @($required | ForEach-Object { Join-Path '.githooks' $_ })
    }

    # Self-check: confirm nothing still outranks us anywhere.
    $stale = @()
    foreach ($line in (git worktree list --porcelain)) {
        if ($line -notmatch '^worktree (.+)$') { continue }
        $wt = $Matches[1]
        $effective = (git -C $wt config --get core.hooksPath 2>$null)
        if ($effective -ne '.githooks') { $stale += "$wt -> '$effective'" }
    }
    if ($stale.Count -gt 0) {
        Write-Error ("install_git_hooks: FAILED self-check -- core.hooksPath does not resolve to .githooks in: {0}" -f ($stale -join '; '))
        exit 1
    }

    Write-Host 'git hooks installed: core.hooksPath -> .githooks (verified in every worktree)'
    Write-Host '  pre-commit  = contract gate trio when contract-governed paths are staged.'
    Write-Host '  commit-msg  = GTOC packet-promotion gate (ODP standard section 6).'
    Write-Host '  pre-push    = local_ci.py gate (cargo check --workspace + fmt + v1 contracts).'
    Write-Host '  prepare-commit-msg = Claude co-author trailer.'
    Write-Host '  Re-run after `git worktree add` if the tool that created it wrote a hooksPath override.'
    Write-Host '  HUMAN emergency hatches: --no-verify / OMEGA_SKIP_V1_GATE=1 / OMEGA_SKIP_PACKET_GATE=1.'
    Write-Host '  Agents (Claude/Codex) are denied the hatches (Claude PreToolUse guard + /github skill).'
}
finally {
    Pop-Location
}
