param([string]$BuildDir = 'lib', [string]$Base = $env:A309027_LEAN_BASE)
$ErrorActionPreference = 'Stop'
if ([string]::IsNullOrWhiteSpace($Base)) { throw "Pass -Base or set A309027_LEAN_BASE." }
$source = $PSScriptRoot
$lib = Join-Path $source $BuildDir
$m = Join-Path $Base 'm434'
$ml = Join-Path $source 'mathlib-cache'
if (!(Test-Path "$ml\Mathlib")) { $ml = "$m\.lake\build\lib\lean" }
$paths = @($lib, "$Base\verified434\lib", $ml)
$paths += Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" }
$env:LEAN_PATH = $paths -join ';'
$env:LEAN_NUM_THREADS = '1'
$lean = "$Base\lean-4.34.1-windows\bin\lean.exe"
Push-Location $source
try {
  & $lean --version
  & $lean -j1 -s65536 --run Audit.lean Main OMA.solution 2>&1 | Tee-Object "$BuildDir-audit.log"
  exit $LASTEXITCODE
} finally { Pop-Location }

