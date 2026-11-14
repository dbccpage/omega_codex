param(
  [string]$ImportCache = '',
  [string]$LockPath = 'C:\Users\a343o\source\repos\.lean_build.lock'
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$c1Root = (Resolve-Path (Join-Path $PSScriptRoot '../../..')).Path
$c1Relative = 'research/unnamed_structure/C1'
$c1LocalCache = Join-Path $c1Root '.lake/build/lib/lean'
if (-not $ImportCache) { $ImportCache = $c1LocalCache }
$c1Cache = (Resolve-Path -LiteralPath $ImportCache).Path
$c1Log = [Collections.Generic.List[string]]::new()
$c1Cases = [Collections.Generic.List[object]]::new()
$c1PriorLeanPath = $env:LEAN_PATH
$c1Lock = $null
Push-Location $c1Root
try {
  # Atomic creation: an existing lock is never removed or replaced by this script.
  $c1Lock = [IO.File]::Open($LockPath, [IO.FileMode]::CreateNew,
    [IO.FileAccess]::ReadWrite, [IO.FileShare]::Read)
  $c1Bytes = [Text.Encoding]::UTF8.GetBytes(
    'C1 single-file checks; PID=' + $PID + '; ' + [DateTime]::UtcNow.ToString('o'))
  $c1Lock.Write($c1Bytes, 0, $c1Bytes.Length)
  $c1Lock.Flush()
  $env:LEAN_PATH = $c1Cache
  $c1ToolVersion = ((& lake env lean --version 2>&1) -join "`n")
  if ($LASTEXITCODE -ne 0 -or $c1ToolVersion -notmatch 'version 4\.33\.0') {
    throw ('Pinned Lean 4.33.0 required: ' + $c1ToolVersion)
  }
  $c1Log.Add($c1ToolVersion)
  New-Item -ItemType Directory -Path (Join-Path $c1LocalCache 'research/unnamed_structure/C1') -Force | Out-Null
  # Compile only the pinned C2 dependency. No checkout, merge, or sibling-file edit.
  $c1C2Revision = '589516215f268ba600eee672fb5055997e0f5063'
  $c1C2Relative = 'research/unnamed_structure/C2/UnnamedStructure.lean'
  $c1C2Text = @(& git show ($c1C2Revision + ':' + $c1C2Relative))
  if ($LASTEXITCODE -ne 0) {
    throw 'Fetch codex/unnamed-c2 to obtain the pinned dependency; no automatic network access is used.'
  }
  $c1C2Root = Join-Path $c1Root '.lake/c1-dependencies'
  $c1C2Source = Join-Path $c1C2Root $c1C2Relative
  New-Item -ItemType Directory -Path (Split-Path $c1C2Source) -Force | Out-Null
  [IO.File]::WriteAllText($c1C2Source, (($c1C2Text -join "`n") + "`n"),
    [Text.UTF8Encoding]::new($false))
  $c1C2Olean = Join-Path $c1LocalCache 'research/unnamed_structure/C2/UnnamedStructure.olean'
  New-Item -ItemType Directory -Path (Split-Path $c1C2Olean) -Force | Out-Null
  $c1C2Output = @(& lake env lean $c1C2Source -R $c1C2Root -o $c1C2Olean 2>&1)
  $c1C2Exit = $LASTEXITCODE
  if ($c1C2Exit -ne 0 -or ($c1C2Output -join "`n") -match 'sorryAx|Classical\.choice|warning:') {
    throw ('Pinned C2 dependency failed: ' + ($c1C2Output -join "`n"))
  }
  $c1Log.Add("PASS-DEPENDENCY C2@$c1C2Revision exit=$c1C2Exit")
  foreach ($c1Line in $c1C2Output) { $c1Log.Add([string]$c1Line) }
  [IO.File]::WriteAllLines((Join-Path $PSScriptRoot 'C2Dependency.axioms.txt'),
    [string[]]$c1C2Output, [Text.UTF8Encoding]::new($false))
  Write-Output 'Pinned C2 dependency: PASS'

  foreach ($c1Name in @('Yardstick', 'Mutants')) {
    $c1Path = "$c1Relative/$c1Name.lean"
    $c1Olean = Join-Path $c1LocalCache "$c1Relative/$c1Name.olean"
    $c1Output = @(& lake env lean $c1Path -o $c1Olean 2>&1)
    $c1Exit = $LASTEXITCODE
    $c1Log.Add("PASS-FILE $c1Path exit=$c1Exit")
    foreach ($c1Line in $c1Output) { $c1Log.Add([string]$c1Line) }
    if ($c1Exit -ne 0) { throw ($c1Output -join "`n") }
    if (($c1Output -join "`n") -match 'sorryAx|Classical\.choice|warning:') {
      throw ("Unexpected axiom or warning in $c1Name`n" + ($c1Output -join "`n"))
    }
    $c1Expected = 15
    $c1Reports = @($c1Output | Where-Object {
      [string]$_ -match "^'UnnamedStructure\.C1\..*(does not depend|depends on axioms)"
    })
    if ($c1Reports.Count -ne $c1Expected) {
      throw "Expected $c1Expected axiom reports for $c1Name; got $($c1Reports.Count)"
    }
    foreach ($c1Line in $c1Reports) {
      if ([string]$c1Line -match 'depends on axioms: \[(.*)\]') {
        foreach ($c1Ax in $Matches[1].Split(',').Trim()) {
          if ($c1Ax -notin @('propext', 'Quot.sound')) { throw "Forbidden axiom: $c1Ax" }
        }
      }
    }
    [IO.File]::WriteAllLines((Join-Path $PSScriptRoot "$c1Name.axioms.txt"),
      [string[]]$c1Reports, [Text.UTF8Encoding]::new($false))
    Write-Output "$c1Name.lean: PASS; 15 axiom reports"
  }
  foreach ($c1Mutant in Get-ChildItem -LiteralPath (Join-Path $PSScriptRoot 'mutants') -Filter 'M*.lean' | Sort-Object Name) {
    $c1Path = "$c1Relative/mutants/$($c1Mutant.Name)"
    $c1Output = @(& lake env lean $c1Path 2>&1)
    $c1Exit = $LASTEXITCODE
    $c1Text = $c1Output -join "`n"
    if ($c1Exit -eq 0 -or $c1Text -notmatch 'error:' -or
      $c1Text -match 'unknown module|unknown identifier|object file.*does not exist') {
      throw "Mutant $($c1Mutant.Name) did not fail with the expected type-check rejection: $c1Text"
    }
    $c1Cases.Add([ordered]@{mutant=$c1Mutant.BaseName; exit_code=$c1Exit; rejected=$true})
    $c1Log.Add("REJECTED $c1Path exit=$c1Exit")
    foreach ($c1Line in $c1Output) { $c1Log.Add([string]$c1Line) }
    Write-Output "$($c1Mutant.Name): REJECTED; falsity certified in Mutants.lean"
  }
  if ($c1Cases.Count -ne 15) { throw "Expected 15 mutants; got $($c1Cases.Count)" }
  [IO.File]::WriteAllLines((Join-Path $PSScriptRoot 'checks.txt'),
    $c1Log, [Text.UTF8Encoding]::new($false))
  $c1Receipt = [ordered]@{
    baseline='0fe1da579f0bb67baf650fe6ee79447f995c61bc'
    toolchain=$c1ToolVersion
    checked_utc=[DateTime]::UtcNow.ToString('o')
    yardstick_sha256=(Get-FileHash -LiteralPath "$c1Relative/Yardstick.lean").Hash.ToLowerInvariant()
    mutants_sha256=(Get-FileHash -LiteralPath "$c1Relative/Mutants.lean").Hash.ToLowerInvariant()
    c2_revision=$c1C2Revision
    c2_source_sha256=(Get-FileHash -LiteralPath $c1C2Source).Hash.ToLowerInvariant()
    theorem_count=15
    falsity_certificate_count=15
    certified_false_mutants=15
    allowed_axioms=@('propext','Quot.sound')
    results=$c1Cases
  }
  [IO.File]::WriteAllText((Join-Path $PSScriptRoot 'verification.json'),
    ($c1Receipt | ConvertTo-Json -Depth 5) + "`n", [Text.UTF8Encoding]::new($false))
} finally {
  $env:LEAN_PATH = $c1PriorLeanPath
  if ($null -ne $c1Lock) {
    $c1Lock.Dispose()
    Remove-Item -LiteralPath $LockPath
  }
  Pop-Location
}
