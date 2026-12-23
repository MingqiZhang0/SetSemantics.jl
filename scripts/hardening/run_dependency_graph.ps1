param([string]$Julia = '')
$ErrorActionPreference = 'Stop'

$repo = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
if ([string]::IsNullOrWhiteSpace($Julia)) {
    $candidates = @(
        (Join-Path $env:USERPROFILE '.julia\juliaup\julia-1.13.0+0.x64.w64.mingw32\bin\julia.exe'),
        'C:\Users\pc\.julia\juliaup\julia-1.13.0+0.x64.w64.mingw32\bin\julia.exe'
    )
    $candidate = $candidates | Where-Object { Test-Path -LiteralPath $_ } | Select-Object -First 1
    if ($null -ne $candidate) {
        $Julia = $candidate
    }
    else {
        $command = Get-Command julia -ErrorAction SilentlyContinue
        if ($null -ne $command) { $Julia = $command.Source }
        else { throw 'Julia was not found. Pass -Julia with the Julia executable path.' }
    }
}

$runner = Join-Path $repo 'test\governance\runtests.jl'
$depot = Join-Path $repo ('.dependency-graph-depot-' + [guid]::NewGuid().ToString('N'))
$savedDepot = $env:JULIA_DEPOT_PATH
$runCode = 0
try {
    New-Item -ItemType Directory -Path $depot | Out-Null
    $env:JULIA_DEPOT_PATH = $depot
    Write-Output 'Running manifest validation and focused governance edge contracts.'
    & $Julia "--project=$repo" --startup-file=no $runner
    $runCode = $LASTEXITCODE
}
finally {
    $env:JULIA_DEPOT_PATH = $savedDepot
    $resolvedDepot = [IO.Path]::GetFullPath($depot)
    $repoPrefix = [IO.Path]::GetFullPath($repo).TrimEnd('\') + '\'
    if (-not $resolvedDepot.StartsWith($repoPrefix, [StringComparison]::OrdinalIgnoreCase)) {
        throw "Refusing to remove a dependency-graph depot outside the repository: $resolvedDepot"
    }
    if (Test-Path -LiteralPath $resolvedDepot) {
        Remove-Item -LiteralPath $resolvedDepot -Recurse -Force
    }
}
if ($runCode -ne 0) { exit $runCode }
