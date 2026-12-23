param([string]$Julia = 'C:\Users\pc\.julia\juliaup\julia-1.13.1+0.x64.w64.mingw32\bin\julia.exe')
$ErrorActionPreference = 'Stop'
# NON-PRODUCTION / EXPERIMENTAL / DESIGN PROTOTYPE / NOT PUBLIC API — Campaign 3B1 R design evidence.
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
$depot = Join-Path $repo ('.campaign3b1-r-depot-' + [guid]::NewGuid().ToString('N'))
$savedDepot = $env:JULIA_DEPOT_PATH
$savedLoad = $env:JULIA_LOAD_PATH
try {
    New-Item -ItemType Directory -Path $depot | Out-Null
    $env:JULIA_DEPOT_PATH = $depot
    $env:JULIA_LOAD_PATH = '@;@stdlib'
    $file = Join-Path $repo 'test\design\campaign3b1_range_independent_family_prototype.jl'
    & $Julia "--project=$repo" --startup-file=no --compiled-modules=no $file
    if ($LASTEXITCODE -ne 0) { throw 'Campaign 3B1 R prototype failed' }
    $replayFile = Join-Path $depot 'replay.toml'
    $runs = @()
    foreach ($mode in @('--write-replay', '--read-replay')) {
        $output = & $Julia "--project=$repo" --startup-file=no --compiled-modules=no $file $mode $replayFile
        if ($LASTEXITCODE -ne 0) { throw "Campaign 3B1 R replay failed: $mode" }
        $output | Write-Output
        $runs += ,@($output | Where-Object { $_ -like '3B1-R REPLAY IDENTITY *' })
    }
    if ($runs[0].Count -eq 0 -or $runs[0].Count -ne $runs[1].Count) { throw 'Replay identity line count mismatch' }
    for ($i = 0; $i -lt $runs[0].Count; $i++) {
        if ($runs[0][$i] -cne $runs[1][$i]) { throw 'Fresh-process replay identity mismatch' }
    }
    Write-Output 'CAMPAIGN3B1 R FRESH-PROCESS REPLAY PASS'
}
finally {
    $env:JULIA_DEPOT_PATH = $savedDepot
    $env:JULIA_LOAD_PATH = $savedLoad
    $resolved = [IO.Path]::GetFullPath($depot)
    $prefix = [IO.Path]::GetFullPath($repo).TrimEnd('\') + '\'
    if (-not $resolved.StartsWith($prefix, [StringComparison]::OrdinalIgnoreCase) -or
        -not (Split-Path -Leaf $resolved).StartsWith('.campaign3b1-r-depot-')) { throw 'Unsafe cleanup target' }
    if (Test-Path -LiteralPath $resolved) { Remove-Item -LiteralPath $resolved -Recurse -Force }
}
