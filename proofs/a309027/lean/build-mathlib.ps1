param([string[]]$Module=@('Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity','Mathlib.Algebra.IsPrimePow','Mathlib.RingTheory.UniqueFactorizationDomain.Basic'), [string]$Base=$env:A309027_LEAN_BASE)
$ErrorActionPreference = 'Stop'
if ([string]::IsNullOrWhiteSpace($Base)) { throw "Pass -Base or set A309027_LEAN_BASE." }
$source = $PSScriptRoot
$m = Join-Path $base 'm434'
$lib = Join-Path $source 'lib'
$ml = Join-Path $source 'mathlib-cache'
if (!(Test-Path "$ml\Mathlib")) {
  New-Item -ItemType Directory -Force "$ml\Mathlib" | Out-Null
  & robocopy "$m\.lake\build\lib\lean\Mathlib" "$ml\Mathlib" /E /MT:16 /NFL /NDL /NJH /NJS /NP /R:1 /W:1
  if ($LASTEXITCODE -ge 8) { throw 'Could not copy the original Mathlib cache.' }
}
$env:LEAN_PATH = (@($lib, "$base\verified434\lib", $ml) + @(Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" })) -join ';'
$env:LEAN_NUM_THREADS = '2'
$lean = "$base\lean-4.34.1-windows\bin\lean.exe"
function Build-Module([string]$moduleName) {
  $rel = $moduleName.Replace('.','\')
  if ((Test-Path "$ml\$rel.olean") -or (Test-Path "$lib\$rel.olean")) { return }
  $path = "$m\$rel.lean"
  if (!(Test-Path $path)) { throw "Missing source: $moduleName" }
  foreach ($line in (Get-Content $path)) {
    if ($line -match '^(?:public )?(?:meta )?import (?:all )?(Mathlib\.[A-Za-z0-9_.]+)') {
      Build-Module $Matches[1]
    }
  }
  New-Item -Force -ItemType Directory (Split-Path -Parent "$ml\$rel.olean") | Out-Null
  Write-Output "Building $moduleName"
  & $lean -j2 -s65536 "--root=$m" $path -o "$ml\$rel.olean"
  if ($LASTEXITCODE -ne 0) { throw "Failed $moduleName" }
}
foreach ($name in $Module) { Build-Module $name }

