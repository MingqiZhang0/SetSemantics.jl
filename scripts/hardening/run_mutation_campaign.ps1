$ErrorActionPreference = 'Stop'

$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
$tempRoot = Join-Path ([IO.Path]::GetTempPath()) `
    ("setsemantics-mutants-" + [Guid]::NewGuid().ToString('N'))
$tempPrefix = [IO.Path]::GetFullPath([IO.Path]::GetTempPath())

function Copy-CampaignTree([string]$destination) {
    New-Item -ItemType Directory -Path $destination | Out-Null
    Copy-Item -LiteralPath (Join-Path $repoRoot 'src') -Destination $destination -Recurse
    Copy-Item -LiteralPath (Join-Path $repoRoot 'test') -Destination $destination -Recurse
    Copy-Item -LiteralPath (Join-Path $repoRoot 'Project.toml') -Destination $destination
}

function Replace-First([string]$path, [string]$oldText, [string]$newText) {
    $oldText = $oldText.Replace('`n', "`n")
    $newText = $newText.Replace('`n', "`n")
    $content = [IO.File]::ReadAllText($path).Replace("`r`n", "`n")
    $position = $content.IndexOf($oldText, [StringComparison]::Ordinal)
    if ($position -lt 0) { throw "Mutation anchor was not found in $path" }
    $updated = $content.Substring(0, $position) + $newText + `
        $content.Substring($position + $oldText.Length)
    [IO.File]::WriteAllText($path, $updated, [Text.UTF8Encoding]::new($false))
}

function Invoke-Mutant(
    [string]$name,
    [string]$relativeSource,
    [string]$oldText,
    [string]$newText,
    [string]$phase,
    [string]$expectedTestset) {
    $destination = Join-Path $tempRoot $name
    Copy-CampaignTree $destination
    Replace-First (Join-Path $destination $relativeSource) $oldText $newText

    Push-Location $destination
    $savedErrorPreference = $ErrorActionPreference
    try {
        # A failing suite is the expected mutant-kill signal, so capture native
        # Julia stderr without treating the nonzero process exit as a script error.
        $ErrorActionPreference = 'Continue'
        $output = & julia --project=. --startup-file=no `
            test/hardening/phase_runner.jl $phase 2>&1
        $exitCode = $LASTEXITCODE
    }
    finally {
        $ErrorActionPreference = $savedErrorPreference
        Pop-Location
    }

    $report = $output -join "`n"
    if ($exitCode -eq 0) {
        throw "SURVIVED: $name produced a passing Phase $phase suite"
    }
    if (-not $report.Contains($expectedTestset) -or
            $report -notmatch '(?i)Test Failed|Fail|Test Error|Error During Test') {
        throw "INVALID MUTATION RESULT: $name failed outside its expected regression testset`n$report"
    }
    Write-Output "KILLED: $name by Phase $phase regression"
}

New-Item -ItemType Directory -Path $tempRoot | Out-Null
try {
    Invoke-Mutant 'A-binder-kind' 'src/formal/binders.jl' `
        '_check_bound_kinds(body, (binder_kind,))' 'nothing' 'A' `
        'Phase A hardening: IR identity, kinds, and nesting'
    Invoke-Mutant 'B-formation-qualification' 'src/formal/scoped.jl' `
        '(_has_formation_fact(facts, fact) || structurally_qualified) || throw(ArgumentError(' `
        'true || throw(ArgumentError(' 'B' `
        'formal map application requires actual-domain qualification'
    Invoke-Mutant 'C-exact-kernel-target' 'src/proof/kernel.jl' `
        '_kernel_same_formula(conclusion, goal, 0, budget) || throw(_KernelReject())' `
        'nothing' 'C' 'closed-world natural-deduction proof kernel'
    Invoke-Mutant 'D-unknown-portable-tag' 'src/portable/codec.jl' `
        'throw(PortableArtifactParseError("unknown formal IR tag"))' `
        'return BottomFormula()' 'D' 'Phase D hardening: exact identity, proof basis, and replay'
    Invoke-Mutant 'G-surface-substitution' 'src/formal/set_calculus.jl' `
        'return substitute_bound(set.body, replacement)' `
        '        return substitute_bound(set.body, element)' 'G' `
        'Phase G deterministic signature, calculus, and theorem-target hardening'
    Invoke-Mutant 'H-trace-target-binding' 'src/reasoning/finite_reasoning.jl' `
        'event.kind === :witness && _ir_equal(event.formula, result.target)' `
        'event.kind === :witness' 'H' `
        'Phase H trace extraction is bound to the top-level target'
}
finally {
    $resolvedTempRoot = [IO.Path]::GetFullPath($tempRoot)
    if (-not $resolvedTempRoot.StartsWith($tempPrefix,
            [StringComparison]::OrdinalIgnoreCase)) {
        throw "Refusing to remove path outside the system temp directory: $resolvedTempRoot"
    }
    Remove-Item -LiteralPath $resolvedTempRoot -Recurse -Force
}
