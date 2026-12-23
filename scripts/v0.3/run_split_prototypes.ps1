param([string]$Julia = 'C:\Users\pc\.julia\juliaup\julia-1.13.0+0.x64.w64.mingw32\bin\julia.exe')
$ErrorActionPreference = 'Stop'
# NON-PRODUCTION / EXPERIMENTAL / DESIGN PROTOTYPE / NOT PUBLIC API.
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
$depot = Join-Path $repo ('.split-prototype-depot-' + [guid]::NewGuid().ToString('N'))
$savedDepot = $env:JULIA_DEPOT_PATH
$savedLoad = $env:JULIA_LOAD_PATH
try {
    New-Item -ItemType Directory -Path $depot | Out-Null
    $env:JULIA_DEPOT_PATH = $depot
    $env:JULIA_LOAD_PATH = '@;@stdlib'
    foreach ($file in @('presentation_evidence_audit.jl', 'carrier_origin_audit.jl',
        'carrier_authority_protocol_prototype.jl', 'functional_support_foundation_prototype.jl',
        'set_valued_family_representation_prototype.jl', 'scoped_setkind_binder_audit.jl')) {
        & $Julia "--project=$repo" --startup-file=no --compiled-modules=no (Join-Path $repo "test\design\$file")
        if ($LASTEXITCODE -ne 0) { throw "Design audit failed: $file" }
    }
    $identities = @()
    $replayFile = Join-Path $depot 'replay.toml'
    for ($run = 0; $run -lt 2; $run++) {
        $mode = if ($run -eq 0) { '--write-replay' } else { '--read-replay' }
        $output = & $Julia "--project=$repo" --startup-file=no --compiled-modules=no (Join-Path $repo 'test\design\campaign3b0_integration_prototype.jl') $mode $replayFile
        if ($LASTEXITCODE -ne 0) { throw 'Integrated prototype failed' }
        $output | Write-Output
        $identity = @($output | Where-Object { $_ -like '3B0 REPLAY IDENTITY *' })
        if ($identity.Count -ne 1) { throw 'Missing replay identity' }
        $identities += $identity[0]
    }
    if ($identities[0] -cne $identities[1]) { throw 'Fresh-process replay identity mismatch' }
    Write-Output 'SPLIT PROTOTYPE FRESH-PROCESS REPLAY PASS'
}
finally {
    $env:JULIA_DEPOT_PATH = $savedDepot
    $env:JULIA_LOAD_PATH = $savedLoad
    $resolved = [IO.Path]::GetFullPath($depot)
    $prefix = [IO.Path]::GetFullPath($repo).TrimEnd('\') + '\'
    if (-not $resolved.StartsWith($prefix,[StringComparison]::OrdinalIgnoreCase) -or
        -not (Split-Path -Leaf $resolved).StartsWith('.split-prototype-depot-')) { throw 'Unsafe cleanup target' }
    if (Test-Path -LiteralPath $resolved) { Remove-Item -LiteralPath $resolved -Recurse -Force }
}
