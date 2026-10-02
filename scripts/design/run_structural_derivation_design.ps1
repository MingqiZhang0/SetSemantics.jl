param([string]$Julia = 'C:\Users\pc\.julia\juliaup\julia-1.13.0+0.x64.w64.mingw32\bin\julia.exe')
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
$logDir = Join-Path $repo 'docs\design'
New-Item -ItemType Directory -Path $logDir -Force | Out-Null
$wire = Join-Path ([IO.Path]::GetTempPath()) ('structural-design-' + [guid]::NewGuid().ToString('N') + '.wire')
try {
    & $Julia --startup-file=no "--project=$repo" (Join-Path $repo 'test\design\structural_derivation_lifecycle.jl') $wire *> (Join-Path $logDir 'prototypes.log')
    if ($LASTEXITCODE -ne 0) { throw 'Design prototypes failed' }
    & $Julia --startup-file=no "--project=$repo" (Join-Path $repo 'test\design\structural_derivation_lifecycle.jl') --fresh $wire *> (Join-Path $logDir 'fresh-process.log')
    if ($LASTEXITCODE -ne 0) { throw 'Fresh process model failed' }
    & $Julia --startup-file=no "--project=$repo" (Join-Path $repo 'scripts\triage\bind13_existing_owners.jl') *> (Join-Path $logDir 'owners.log')
    if ($LASTEXITCODE -ne 0) { throw 'Unchanged owner sanity failed' }
    & $Julia --startup-file=no "--project=$repo" (Join-Path $repo 'scripts\triage\bind13_probe.jl') *> (Join-Path $logDir 'characterization.log')
    if ($LASTEXITCODE -ne 0) { throw 'BIND-13 characterization runtime failed' }
    & $Julia --startup-file=no "--project=$repo" -e 'using Test, SetSemantics; a=Test.detect_ambiguities(SetSemantics; recursive=true); println("ambiguities = ", length(a)); @assert isempty(a)' *> (Join-Path $logDir 'ambiguities.log')
    if ($LASTEXITCODE -ne 0) { throw 'Ambiguity sanity failed' }
    Get-Content (Join-Path $logDir 'prototypes.log')
    Get-Content (Join-Path $logDir 'fresh-process.log')
    Write-Output 'Design results only. Production BIND-13 remains unrepaired.'
} finally {
    if (Test-Path -LiteralPath $wire) { Remove-Item -LiteralPath $wire -Force }
}
