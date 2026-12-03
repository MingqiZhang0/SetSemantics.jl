# Campaign 3B1-RP — Independent Semantic Mutation Verification Runner
# Tests 6 semantic mutants on an isolated temporary copy of SetSemantics
# against test/verification/campaign3b1_rp_independent_oracle.jl.

param(
    [string]$JuliaExe = "C:\Users\pc\.julia\juliaup\julia-1.13.1+0.x64.w64.mingw32\bin\julia.exe"
)

$ErrorActionPreference = "Stop"
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..\..")).Path
$TargetRel = "src\formal\range_independent_families.jl"
$OracleRel = "test\verification\campaign3b1_rp_independent_oracle.jl"

$Mutants = @(
    @{
        Id = "IV-MUT-01"
        Desc = "Skip parent_digest validation in _validate_rif_descriptor"
        Find = 'descriptor.parent_digest == state.parent_digest || throw(ArgumentError('
        Replace = 'true || descriptor.parent_digest == state.parent_digest || throw(ArgumentError('
    },
    @{
        Id = "IV-MUT-02"
        Desc = "Skip foundation_digest validation in _validate_rif_descriptor"
        Find = 'descriptor.foundation_digest == state.foundation_digest || throw(ArgumentError('
        Replace = 'true || descriptor.foundation_digest == state.foundation_digest || throw(ArgumentError('
    },
    @{
        Id = "IV-MUT-03"
        Desc = "Treat unmet membership requirement as satisfied in _rif_family_value (self-authorization)"
        Find = '_has_formation_fact(facts, transported) ||'
        Replace = 'true || _has_formation_fact(facts, transported) ||'
    },
    @{
        Id = "IV-MUT-04"
        Desc = "Skip respectfulness completeness check in _validate_rif_descriptor"
        Find = 'required in descriptor.respectfulness_requirements || throw(ArgumentError('
        Replace = 'true || required in descriptor.respectfulness_requirements || throw(ArgumentError('
    },
    @{
        Id = "IV-MUT-05"
        Desc = "Allow session-local descriptors to be encoded in _encode_rif_descriptor"
        Find = '_rif_session_local(descriptor) && throw(ArgumentError('
        Replace = 'false && _rif_session_local(descriptor) && throw(ArgumentError('
    },
    @{
        Id = "IV-MUT-06"
        Desc = "Skip equality interpretation known-id check in _validate_rif_descriptor"
        Find = 'descriptor.equality_interpretation.id in state.known_equality_interpretations ||'
        Replace = 'true || descriptor.equality_interpretation.id in state.known_equality_interpretations ||'
    },
    @{
        Id = "IV-MUT-07"
        Desc = "Reintroduce IV-3B1RP-01: bypass session-local rejection in _parse_rif_descriptor"
        Find = '_rif_syntax_session_local(body, membership_requirements) && throw('
        Replace = 'false && _rif_syntax_session_local(body, membership_requirements) && throw('
    }
)

$TmpDir = Join-Path ([System.IO.Path]::GetTempPath()) ("setsemantics_iv_mut_" + [guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Path $TmpDir | Out-Null

try {
    Copy-Item -Path (Join-Path $RepoRoot "Project.toml") -Destination $TmpDir
    Copy-Item -Path (Join-Path $RepoRoot "src") -Destination $TmpDir -Recurse
    Copy-Item -Path (Join-Path $RepoRoot "test") -Destination $TmpDir -Recurse

    $TargetFile = Join-Path $TmpDir $TargetRel
    $OracleFile = Join-Path $TmpDir $OracleRel
    $Original = Get-Content -Path $TargetFile -Raw

    # Control run on pristine copy
    & $JuliaExe --project=$TmpDir --startup-file=no $OracleFile 2>&1 | Out-Null
    if ($LASTEXITCODE -ne 0) {
        throw "Pristine control failed with exit code $LASTEXITCODE"
    }
    Write-Output "CONTROL_PRISTINE=PASS"

    $Killed = 0
    $Survived = 0
    foreach ($m in $Mutants) {
        if (-not $Original.Contains($m.Find)) {
            Write-Output "$($m.Id) INVALID (anchor not found)"
            continue
        }
        $Mutated = $Original.Replace($m.Find, $m.Replace)
        Set-Content -Path $TargetFile -Value $Mutated -NoNewline
        $prev = $ErrorActionPreference
        $ErrorActionPreference = "Continue"
        & $JuliaExe --project=$TmpDir --startup-file=no $OracleFile 2>&1 | Out-Null
        $rc = $LASTEXITCODE
        $ErrorActionPreference = $prev
        if ($rc -ne 0) {
            Write-Output "$($m.Id) KILLED ($($m.Desc))"
            $Killed++
        } else {
            Write-Output "$($m.Id) SURVIVED ($($m.Desc))"
            $Survived++
        }
        Set-Content -Path $TargetFile -Value $Original -NoNewline
    }
    Write-Output "SUMMARY killed=$Killed survived=$Survived total=$($Mutants.Count)"
} finally {
    Remove-Item -Path $TmpDir -Recurse -Force -ErrorAction SilentlyContinue
}
