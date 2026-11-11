<#
.SYNOPSIS
  Local CI for omega_codex: run only the checks a commit's changes reach, in Linux containers.
  Never talks to GitHub Actions; nothing here can bill.

.EXAMPLE
  scripts/local_ci/run.ps1                 # HEAD vs origin/main, affected checks only
  scripts/local_ci/run.ps1 -PlanOnly       # show what would run and why, run nothing
  scripts/local_ci/run.ps1 -Ref my-branch  # test another branch without checking it out
  scripts/local_ci/run.ps1 -All            # full sweep (explicit only)
  scripts/local_ci/run.ps1 -DiskReport     # sizes of the omega-ci images and volumes
#>
param(
  [string]$Ref = "HEAD",
  [string]$Base = "origin/main",
  [switch]$All,
  [switch]$PlanOnly,
  [switch]$DiskReport,
  [int]$TimeoutSeconds = 3600
)
$ErrorActionPreference = "Stop"
$repo = (git rev-parse --show-toplevel).Trim()
$ctx  = Join-Path $repo "scripts/local_ci"
$out  = Join-Path ([IO.Path]::GetTempPath()) "omega-ci-out"
New-Item -ItemType Directory -Force $out | Out-Null
Remove-Item (Join-Path $out "*.json") -ErrorAction SilentlyContinue

if ($DiskReport) {
  docker image ls "omega-ci" --format "{{.Repository}}:{{.Tag}}  {{.Size}}"
  docker system df -v | Select-String "omega-ci"
  exit 0
}

function Ensure-Image([string]$target) {
  docker image inspect "omega-ci:$target" *> $null
  if ($LASTEXITCODE -ne 0) {
    Write-Host "Building omega-ci:$target (first use only)..."
    docker build --target $target -t "omega-ci:$target" $ctx
    if ($LASTEXITCODE -ne 0) { throw "image build failed: $target" }
  }
}

function Invoke-Ci([string]$image, [string[]]$ciArgs) {
  docker run --rm `
    --mount "type=bind,src=$repo,dst=/src,readonly" `
    --mount "type=volume,src=omega-ci-work,dst=/work" `
    --mount "type=bind,src=$out,dst=/out" `
    "omega-ci:$image" @ciArgs | Out-Host   # stream output; keep the return value a single exit code
  return [int]$LASTEXITCODE
}

$sha = (git rev-parse $Ref).Trim()
Write-Host "omega_codex local CI: $Ref = $($sha.Substring(0,10)) vs $Base"

Ensure-Image "py"
$planArgs = @("plan", "--sha", $sha, "--base", $Base)
if ($All) { $planArgs += "--all" }
if ((Invoke-Ci "py" $planArgs) -ne 0) { throw "planning failed" }
$plan = Get-Content (Join-Path $out "plan.json") -Raw | ConvertFrom-Json

Write-Host ""
Write-Host ("{0} changed files -> {1} checks" -f $plan.changed.Count, $plan.plan.Count)
foreach ($p in $plan.plan) {
  Write-Host ("  [{0,-6}] {1}" -f $p.toolchain, $p.check)
  foreach ($w in ($p.why | Select-Object -First 2)) { Write-Host "            because $w" -ForegroundColor DarkGray }
}
if ($plan.unwatched_code_or_data.Count -gt 0) {
  Write-Host "UNWATCHED (changed, but no check looks at it):" -ForegroundColor Yellow
  $plan.unwatched_code_or_data | ForEach-Object { Write-Host "    $_" -ForegroundColor Yellow }
}
if ($PlanOnly) { exit 0 }

$need = $plan.plan | ForEach-Object { $_.toolchain } | Sort-Object -Unique
$rc = 0
# Python items run in the Lean image when Lean is needed anyway (it is a superset), else in py.
if ($need -contains "lean") {
  Ensure-Image "lean"
  $rc = $rc -bor (Invoke-Ci "lean" @("run", "--sha", $sha, "--toolchains", "lean,python", "--timeout", $TimeoutSeconds))
} elseif ($need -contains "python") {
  $rc = $rc -bor (Invoke-Ci "py" @("run", "--sha", $sha, "--toolchains", "python", "--timeout", $TimeoutSeconds))
}
if ($need -contains "rust") {
  Ensure-Image "rust"
  $rc = $rc -bor (Invoke-Ci "rust" @("run", "--sha", $sha, "--toolchains", "rust", "--timeout", $TimeoutSeconds))
}

$results = Get-ChildItem $out -Filter "results-*.json" | ForEach-Object { (Get-Content $_ -Raw | ConvertFrom-Json).results }
$fails = @($results | Where-Object { -not $_.ok })
Write-Host ""
Write-Host ("RESULT {0}: {1} passed, {2} failed  (sha {3})" -f ($(if ($fails.Count) {"FAIL"} else {"PASS"})), ($results.Count - $fails.Count), $fails.Count, $sha.Substring(0,10))
$fails | ForEach-Object { Write-Host "  FAIL $($_.check) rc=$($_.rc)" -ForegroundColor Red }
Remove-Item (Join-Path $out "results-*.json") -ErrorAction SilentlyContinue
exit $(if ($fails.Count -or $rc) { 1 } else { 0 })
