param([string]$Julia = 'C:\Users\pc\.julia\juliaup\julia-1.13.0+0.x64.w64.mingw32\bin\julia.exe')
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
$logs = Join-Path $repo 'docs\triage'
New-Item -ItemType Directory -Path $logs -Force | Out-Null
$tempPrefix = [IO.Path]::GetFullPath([IO.Path]::GetTempPath())
$root = Join-Path $tempPrefix ('setsemantics-bind13-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $root | Out-Null
try {
    $bundle = Join-Path $root 'identity.bundle'
    & $Julia --startup-file=no "--project=$repo" (Join-Path $PSScriptRoot 'bind13_probe.jl') $bundle *> (Join-Path $logs 'bind13_probe.log')
    if ($LASTEXITCODE -ne 0) { throw 'Candidate probe setup/runtime error' }
    $replay = Join-Path $root 'replay.jl'
    [IO.File]::WriteAllText($replay, 'using SetSemantics; bytes=read(ARGS[1]); b=replay_bundle(bytes); @assert encode_bundle(b)==bytes; println("fresh-process replay: bytes equal; digest=",theory_digest(b.theory))', [Text.UTF8Encoding]::new($false))
    & $Julia --startup-file=no "--project=$repo" $replay $bundle *> (Join-Path $logs 'bind13_replay.log')
    if ($LASTEXITCODE -ne 0) { throw 'Fresh process replay failed' }
    $historic = Join-Path $root 'sealed'
    New-Item -ItemType Directory -Path $historic | Out-Null
    $archive = Join-Path $root 'sealed.tar'
    & git -C $repo -c "safe.directory=$($repo.Replace('\','/'))" archive --format=tar -o $archive 38f6e69a55d0c83e6d3fc7d6d80392f9550f01a6
    if ($LASTEXITCODE -ne 0) { throw 'Sealed archive failed' }
    & tar -xf $archive -C $historic
    if ($LASTEXITCODE -ne 0) { throw 'Sealed extraction failed' }
    & $Julia --startup-file=no "--project=$historic" (Join-Path $PSScriptRoot 'bind13_history_probe.jl') *> (Join-Path $logs 'bind13_sealed.log')
    if ($LASTEXITCODE -ne 0) { throw 'Sealed history probe failed' }
    Write-Output 'Triage observations recorded. These are not repaired-behavior qualification results.'
    Get-Content (Join-Path $logs 'bind13_sealed.log')
    Get-Content (Join-Path $logs 'bind13_replay.log')
} finally {
    $resolved = [IO.Path]::GetFullPath($root)
    if (-not $resolved.StartsWith($tempPrefix, [StringComparison]::OrdinalIgnoreCase)) { throw 'Unsafe cleanup target' }
    if (Test-Path -LiteralPath $resolved) { Remove-Item -LiteralPath $resolved -Recurse -Force }
    Write-Output 'Disposable sealed checkout and bundle cleaned.'
}