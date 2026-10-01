param([string]$Julia = '')
$ErrorActionPreference = 'Stop'

# Exercise the actual process boundary, rather than resetting a caller's code.
$engine = (Get-Process -Id $PID).Path
$runner = Join-Path $PSScriptRoot 'run_mutation_campaign.ps1'
if ([string]::IsNullOrWhiteSpace($Julia)) {
    & $engine -NoProfile -File $runner
}
else {
    & $engine -NoProfile -File $runner -Julia $Julia
}
$campaignExit = $LASTEXITCODE
if ($campaignExit -ne 0) {
    throw "Mutation campaign process must exit zero after all expected kills; got $campaignExit"
}
Write-Output 'MUTATION RUNNER PROCESS EXIT REGRESSION PASS: 0'
