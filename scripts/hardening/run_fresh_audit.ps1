param([string]$Julia = 'julia')
$ErrorActionPreference='Stop'
$repo=(Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
$tempPrefix=[IO.Path]::GetFullPath([IO.Path]::GetTempPath())
$root=Join-Path $tempPrefix ('setsemantics-fresh-audit-'+[guid]::NewGuid().ToString('N'))
$project=Join-Path $root 'project'
$depot=Join-Path $root 'depot'
$savedDepot=$env:JULIA_DEPOT_PATH
$savedPrecompile=$env:JULIA_NUM_PRECOMPILE_TASKS
try {
    New-Item -ItemType Directory -Path $project,$depot | Out-Null
    foreach ($directory in @('src','test','examples')) { Copy-Item -LiteralPath (Join-Path $repo $directory) -Destination $project -Recurse }
    Copy-Item -LiteralPath (Join-Path $repo 'Project.toml') -Destination $project
    foreach ($file in Get-ChildItem -LiteralPath (Join-Path $repo 'src'),(Join-Path $repo 'test'),(Join-Path $repo 'examples') -Recurse -File) {
        $relative=$file.FullName.Substring($repo.Length+1)
        if ((Get-FileHash -LiteralPath $file.FullName).Hash -ne (Get-FileHash -LiteralPath (Join-Path $project $relative)).Hash) { throw "Copy mismatch: $relative" }
    }
    Write-Output 'FINAL SOURCE/TEST/EXAMPLE COPY HASHES VERIFIED'
    $registry=Join-Path $depot 'registries\AuditEmpty'
    New-Item -ItemType Directory -Path $registry | Out-Null
    $registryLines=@('name = "AuditEmpty"','uuid = "71aa3a4b-0d35-499c-82ae-5ef953f4bd0a"','repo = ""','description = "Empty offline audit registry; project uses only bundled stdlibs."','[packages]')
    $registryLines | Set-Content -LiteralPath (Join-Path $registry 'Registry.toml')
    $env:JULIA_DEPOT_PATH=$depot
    $env:JULIA_NUM_PRECOMPILE_TASKS='1'
    foreach ($stage in @('instantiate','precompile','test')) {
        $driver=Join-Path $root ($stage+'.jl')
        $action = if ($stage -eq 'instantiate') { 'Pkg.instantiate(update_registry=false)' } elseif ($stage -eq 'precompile') { 'Pkg.precompile()' } else { 'Pkg.test(; allow_reresolve=false, julia_args=["--startup-file=no"])' }
        [IO.File]::WriteAllText($driver,('using Pkg; '+$action),[Text.UTF8Encoding]::new($false))
        Write-Output "START FRESH $stage"
        & $Julia "--project=$project" --startup-file=no $driver
        if ($LASTEXITCODE -ne 0) { throw "Fresh $stage failed: $LASTEXITCODE" }
        Write-Output "PASS FRESH $stage"
    }
    if (Test-Path -LiteralPath (Join-Path $repo 'Manifest.toml')) { throw 'Unexpected repository Manifest' }
}
finally {
    $env:JULIA_DEPOT_PATH=$savedDepot
    $env:JULIA_NUM_PRECOMPILE_TASKS=$savedPrecompile
    $resolved=[IO.Path]::GetFullPath($root)
    if (-not $resolved.StartsWith($tempPrefix,[StringComparison]::OrdinalIgnoreCase)) { throw 'Unsafe cleanup target' }
    if (Test-Path -LiteralPath $resolved) {
        Remove-Item -LiteralPath $resolved -Recurse -Force
    }
    Write-Output 'DISPOSABLE PROJECT/DEPOT CLEANED'
}
