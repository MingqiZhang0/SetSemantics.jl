param([string]$Julia = '')
$ErrorActionPreference = 'Stop'

if ([string]::IsNullOrWhiteSpace($Julia)) {
    $candidate = 'C:\Users\pc\.julia\juliaup\julia-1.13.0+0.x64.w64.mingw32\bin\julia.exe'
    if (Test-Path -LiteralPath $candidate) { $Julia = $candidate }
    else {
        $command = Get-Command julia -ErrorAction SilentlyContinue
        if ($null -ne $command) { $Julia = $command.Source }
        else { throw 'Julia was not found. Pass -Julia with the Julia executable path.' }
    }
}

foreach ($phase in @('A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I')) {
    Write-Output "FOCUSED PHASE $phase"
    & $Julia --project=. --startup-file=no test/hardening/phase_runner.jl $phase
    if ($LASTEXITCODE -ne 0) {
        exit $LASTEXITCODE
    }
}
