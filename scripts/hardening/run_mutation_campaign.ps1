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

$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
$repoPrefix = [IO.Path]::GetFullPath($repoRoot).TrimEnd('\') + '\'
$tempRoot = Join-Path $repoRoot `
    (".mutation-campaign-" + [Guid]::NewGuid().ToString('N'))
$savedLoadPath = $env:JULIA_LOAD_PATH
$env:JULIA_LOAD_PATH = '@;@stdlib'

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
    [string]$runner,
    [string]$expectedTestset) {
    $destination = Join-Path $tempRoot $name
    Copy-CampaignTree $destination
    $loader = 'using SetSemantics; @assert realpath(pathof(SetSemantics)) == realpath(joinpath(pwd(), "src", "SetSemantics.jl")); println("SOURCE VERIFIED: ", pathof(SetSemantics)); include(ARGS[1])'
    $loaderPath = Join-Path $destination 'audit_loader.jl'
    [IO.File]::WriteAllText($loaderPath, $loader, [Text.UTF8Encoding]::new($false))
    $controlErrorPreference = $ErrorActionPreference
    Push-Location $destination
    try {
        $ErrorActionPreference = 'Continue'
        $control = & $Julia --compiled-modules=no --project=. --startup-file=no $loaderPath $runner 2>&1
        $controlExit = $LASTEXITCODE
    }
    finally {
        $ErrorActionPreference = $controlErrorPreference
        Pop-Location
    }
    if ($controlExit -ne 0 -or ($control -join "`n").Contains('Error During Test')) {
        throw "INVALID CONTROL: $name pristine owner failed`n$($control -join "`n")"
    }
    Replace-First (Join-Path $destination $relativeSource) $oldText $newText

    Push-Location $destination
    $savedErrorPreference = $ErrorActionPreference
    try {
        $ErrorActionPreference = 'Continue'
        $output = & $Julia --compiled-modules=no --project=. --startup-file=no $loaderPath $runner 2>&1
        $exitCode = $LASTEXITCODE
    }
    finally {
        $ErrorActionPreference = $savedErrorPreference
        Pop-Location
    }

    $report = $output -join "`n"
    if ($exitCode -eq 0) {
        throw "SURVIVED: $name passed its isolated owning regression"
    }
    if (-not $report.Contains('SOURCE VERIFIED:') -or
            -not $report.Contains('Test Summary:') -or
            -not $report.Contains($expectedTestset) -or
            -not $report.Contains('Test Failed at') -or
            $report.Contains('Error During Test')) {
        throw "INVALID MUTATION RESULT: $name did not fail in its isolated owning testset`n$report"
    }
    Write-Output "KILLED: $name by isolated testset '$expectedTestset' (pristine control passed; disposable source verified; assertion failure)"
}

New-Item -ItemType Directory -Path $tempRoot | Out-Null
try {
    Invoke-Mutant 'A-binder-kind' 'src/formal/binders.jl' `
        '_check_bound_kinds(body, (binder_kind,))' 'nothing' `
        'test/hardening/mutation/mut_a_binder_kind.jl' `
        'MUTATION KILLER A-BINDER-KIND'
    Invoke-Mutant 'B-formation-qualification' 'src/formal/scoped.jl' `
        '_has_formation_fact(facts, required) || throw(ArgumentError(' `
        'true || throw(ArgumentError(' `
        'test/hardening/mutation/mut_b_formation.jl' `
        'MUTATION KILLER B-FORMATION-QUALIFICATION'
    Invoke-Mutant 'C-exact-kernel-target' 'src/proof/kernel.jl' `
        '_kernel_same_formula(conclusion, goal, 0, budget) || throw(_KernelReject())' `
        'nothing' `
        'test/hardening/mutation/mut_c_kernel_target.jl' `
        'MUTATION KILLER C-KERNEL-TARGET'
    Invoke-Mutant 'D-unknown-portable-tag' 'src/portable/codec.jl' `
        'throw(PortableArtifactParseError("unknown formal IR tag"))' `
        'return BottomFormula()' `
        'test/hardening/mutation/mut_d_codec_tag.jl' `
        'MUTATION KILLER D-UNKNOWN-CODEC-TAG'
    Invoke-Mutant 'F-product-recursion' 'src/formal/set_calculus.jl' `
        'return _is_core_formation_domain(term.left_set) &&`n            _is_core_formation_domain(term.right_set)' `
        'return formal_kind(term.left_set) === SetKind &&`n            formal_kind(term.right_set) === SetKind' `
        'test/hardening/mutation/mut_f_product_formation.jl' `
        'MUTATION KILLER F-PRODUCT-FORMATION'
    Invoke-Mutant 'F-set-map-result-domain' 'src/formal/set_calculus.jl' `
        'return term isa Union{BoundVariableTerm,ParameterTerm,DeclaredConstantTerm,`n        RuntimeConstantTerm,_SurfaceVariableTerm}' `
        'return term isa Union{BoundVariableTerm,ParameterTerm,DeclaredConstantTerm,`n        RuntimeConstantTerm,_SurfaceVariableTerm} || term isa MapApplicationTerm' `
        'test/hardening/mutation/mut_f_map_result_domain.jl' `
        'MUTATION KILLER F-SETKIND-MAP-RESULT'
    Invoke-Mutant 'G-surface-substitution' 'src/formal/set_calculus.jl' `
        'return substitute_bound(set.body, replacement)' `
        'return set.body' `
        'test/hardening/mutation/mut_g_substitution.jl' `
        'MUTATION KILLER G-SURFACE-SUBSTITUTION'
    Invoke-Mutant 'G-compound-lowering' 'src/formal/set_calculus.jl' `
        'return _canonicalize_term(term, binders)' 'return term' `
        'test/hardening/final_integration.jl' `
        'External audit compound substitution boundaries'
    Invoke-Mutant 'H-trace-target-binding' 'src/reasoning/finite_reasoning.jl' `
        'event.kind === :witness && _ir_equal(event.formula, result.target)' `
        'event.kind === :witness' `
        'test/hardening/mutation/mut_h_trace_target.jl' `
        'MUTATION KILLER H-TRACE-TARGET'
}
finally {
    $env:JULIA_LOAD_PATH = $savedLoadPath
    $resolvedTempRoot = [IO.Path]::GetFullPath($tempRoot)
    if ($resolvedTempRoot -eq [IO.Path]::GetFullPath($repoRoot) -or
            -not $resolvedTempRoot.StartsWith($repoPrefix, [StringComparison]::OrdinalIgnoreCase) -or
            -not (Split-Path -Leaf $resolvedTempRoot).StartsWith('.mutation-campaign-', [StringComparison]::OrdinalIgnoreCase)) {
        throw "Refusing to remove an unsafe mutation-campaign path: $resolvedTempRoot"
    }
    Remove-Item -LiteralPath $resolvedTempRoot -Recurse -Force
}

# Reached only after every control and assertion-attributed kill succeeded.
# Do not leak the last intentionally failing native mutant's status to callers.
$global:LASTEXITCODE = 0
exit 0
