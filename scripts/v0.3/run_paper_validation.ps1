param([string]$Julia = '')
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
if ([string]::IsNullOrWhiteSpace($Julia)) {
    $candidate = 'C:\Users\pc\.julia\juliaup\julia-1.13.0+0.x64.w64.mingw32\bin\julia.exe'
    if (Test-Path -LiteralPath $candidate) { $Julia = $candidate }
    else { $Julia = (Get-Command julia -ErrorAction Stop).Source }
}
$depot = Join-Path $repo ('.paper-validation-depot-' + [guid]::NewGuid().ToString('N'))
$savedDepot = $env:JULIA_DEPOT_PATH
$savedLoad = $env:JULIA_LOAD_PATH
$runCode = 0
try {
    New-Item -ItemType Directory -Path $depot | Out-Null
    $env:JULIA_DEPOT_PATH = $depot
    $env:JULIA_LOAD_PATH = '@;@stdlib'
    & $Julia "--project=$repo" --startup-file=no --compiled-modules=no (Join-Path $repo 'test\papers\runtests.jl')
    $runCode = $LASTEXITCODE
}
finally {
    $env:JULIA_DEPOT_PATH = $savedDepot
    $env:JULIA_LOAD_PATH = $savedLoad
    $resolved = [IO.Path]::GetFullPath($depot)
    $prefix = [IO.Path]::GetFullPath($repo).TrimEnd('\') + '\'
    if (-not $resolved.StartsWith($prefix,[StringComparison]::OrdinalIgnoreCase) -or
        -not (Split-Path -Leaf $resolved).StartsWith('.paper-validation-depot-')) { throw 'Unsafe cleanup target' }
    if (Test-Path -LiteralPath $resolved) { Remove-Item -LiteralPath $resolved -Recurse -Force }
}
if ($runCode -ne 0) { exit $runCode }
