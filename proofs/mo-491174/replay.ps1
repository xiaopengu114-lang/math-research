param(
  [Parameter(Mandatory=$true)][string]$Repo,
  [Parameter(Mandatory=$true)][string]$Bin,
  [ValidateSet('base','final','both')][string]$Mode='both'
)
$ErrorActionPreference='Stop'
$exe=Join-Path $Bin 'lean.exe'
$old=$env:LEAN_PATH
$lib=@($PSScriptRoot,(Join-Path $Repo '.lake\build\lib\lean')) + @(Get-ChildItem -LiteralPath (Join-Path $Repo '.lake\packages') -Directory | ForEach-Object {Join-Path $_.FullName '.lake\build\lib\lean'})
Push-Location $PSScriptRoot
try {
  $env:LEAN_PATH=$lib -join [IO.Path]::PathSeparator
  if((git -C $Repo rev-parse HEAD) -cne '0ab1014590b54c25ad1ccee5bb29ad43281ac785'){throw 'Wrong commit'}
  $names=switch ($Mode) {'base' {'MO491174'} 'final' {'Final'} 'both' {'MO491174'; 'Final'}}
  foreach ($name in $names) {
    $file="$name.lean"
    $log="$name.log"
    $contents=Get-Content $file -Encoding utf8 -Raw
    if ($contents -match '\b(sorry|admit|sorryAx)\b|(?m)^\s*(axiom|opaque|unsafe|extern)\b'){throw "Forbidden declaration in $name"}
    & $exe --version | Set-Content $log -Encoding utf8
    "Dependency HEAD $(git -C $Repo rev-parse HEAD)" | Add-Content $log
    Get-FileHash $file | ForEach-Object { "SHA256 $($_.Hash) $file" } | Add-Content $log
    & $exe -j2 -o "$name.olean" $file 2>&1 | Tee-Object -FilePath $log -Append
    $rc=$LASTEXITCODE
    "LEAN_EXIT_CODE=$rc" | Tee-Object -FilePath $log -Append
    $s=Get-Content $log -Raw -Encoding utf8
    if($rc -ne 0 -or $s -match 'sorryAx|error[:(]'){throw "Verification failed on $name"}
    $ax=[regex]::Matches($s,'depends on axioms: \[([^\]]*)\]|does not depend on any axioms')
    if (!$ax.Count -or $ax.Count -ne [regex]::Matches($contents,'(?m)^#print axioms ').Count) {throw "Incomplete axiom report in $name"}
    foreach ($entry in $ax) {
      foreach ($item in $entry.Groups[1].Value.Split(',')) {
        if ($item.Trim() -notin @('','propext','Classical.choice','Quot.sound')) {throw "Unexpected $item in $name"}
      }
    }
    "Verified $name, axiom checks = $($ax.Count)"
  }
} finally { Pop-Location; $env:LEAN_PATH=$old }
