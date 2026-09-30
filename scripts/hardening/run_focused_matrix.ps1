$ErrorActionPreference = 'Stop'

foreach ($phase in @('A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I')) {
    Write-Output "FOCUSED PHASE $phase"
    & julia --project=. --startup-file=no test/hardening/phase_runner.jl $phase
    if ($LASTEXITCODE -ne 0) {
        exit $LASTEXITCODE
    }
}
