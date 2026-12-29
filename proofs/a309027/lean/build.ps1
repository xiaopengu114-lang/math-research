param([string[]]$Module=@('Spectral','Local','OddLocal','Frame','Arch','LocalFrame','Height','Small','Cube','Sieve','Main'), [string]$BuildDir='lib', [string]$Base=$env:A309027_LEAN_BASE)
$ErrorActionPreference = 'Stop'
if ([string]::IsNullOrWhiteSpace($Base)) { throw "Pass -Base or set A309027_LEAN_BASE." }
$source = $PSScriptRoot
$lib = Join-Path $source $BuildDir
$logs = Join-Path $source "$BuildDir-logs"
New-Item -ItemType Directory -Force $lib | Out-Null
New-Item -ItemType Directory -Force $logs | Out-Null
$m = Join-Path $base 'm434'
$ml = Join-Path $source 'mathlib-cache'
if (!(Test-Path "$ml\Mathlib")) { $ml = "$m\.lake\build\lib\lean" }
$paths = @($lib, "$base\verified434\lib", $ml)
$paths += Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" }
$env:LEAN_PATH = $paths -join ';'
$env:LEAN_NUM_THREADS = '2'
$lean = "$base\lean-4.34.1-windows\bin\lean.exe"
Push-Location $source
try {
  foreach ($name in $Module) {
    Write-Output "Checking $name"
    & $lean -j2 -s65536 --root=. "$name.lean" -o "$lib\$name.olean" 2>&1 | Tee-Object "$logs\$name.log"
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
  }
} finally { Pop-Location }

