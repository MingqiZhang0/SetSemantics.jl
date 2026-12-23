param([string]$Julia = '', [string]$Only = '')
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
    if ($content.IndexOf($oldText, $position + $oldText.Length, [StringComparison]::Ordinal) -ge 0) { throw "Mutation anchor is ambiguous in $path" }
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
    if ($Only -and $name -ne $Only) { return }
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
    Write-Output "PRISTINE OWNER: $name"
    Write-Output ($control -join "`n")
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
    $resolvedDestination = [IO.Path]::GetFullPath($destination)
    if (-not $resolvedDestination.StartsWith($tempRoot + [IO.Path]::DirectorySeparatorChar, [StringComparison]::OrdinalIgnoreCase)) { throw "Unsafe mutant cleanup target" }
    Remove-Item -LiteralPath $resolvedDestination -Recurse -Force
}

New-Item -ItemType Directory -Path $tempRoot | Out-Null
try {
    Invoke-Mutant 'A-binder-kind' 'src/formal/binders.jl' `
        '_require_kind(domain, SetKind, "universal binder domain")`n        _require_term_kind(binder_kind)`n        _check_bound_kinds(body, (binder_kind,))' `
        '_require_kind(domain, SetKind, "universal binder domain")`n        _require_term_kind(binder_kind)`n        nothing' `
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
        'return _canonicalize_term(term, binders, context)' 'return term' `
        'test/hardening/final_integration.jl' `
        'External audit compound substitution boundaries'
    Invoke-Mutant 'M10-drop-capture-provenance' 'src/formal/set_calculus.jl' `
        'recipe = _ScopedSetFamily(index_set, index_kind, ambient, element_kind, variable, body)`n    _has_contextual_source_dependencies(recipe) && return recipe' `
        'recipe = _ScopedSetFamily(index_set, index_kind, ambient, element_kind, variable, body)`n    nothing' `
        'test/hardening/mutation/mut_provenance_escape.jl' `
        'MUTATION KILLER BIND-02 FOREIGN CAPTURE'
    Invoke-Mutant 'M11-positional-rebinding' 'src/formal/binders.jl' `
        'return findfirst(id -> id === identity, binders)' `
        'return isempty(binders) ? nothing : 1' `
        'test/hardening/mutation/mut_provenance_escape.jl' `
        'MUTATION KILLER BIND-02 FOREIGN CAPTURE'
    Invoke-Mutant 'M12-reduction-before-validation' 'src/formal/binder_recipes.jl' `
        'required = membership_formula(element, _phase_f_ambient(set))`n        retained = _ScopedMembershipFormula(element, set, required)' `
        'required = membership_formula(element, _phase_f_ambient(set))`n        set isa _ScopedIndexedSet && set.family.body isa EmptySetTerm && return BottomFormula()`n        retained = _ScopedMembershipFormula(element, set, required)' `
        'test/hardening/mutation/mut_provenance_reduction.jl' `
        'MUTATION KILLER PROV-14 SOURCE BEFORE REDUCTION'
    Invoke-Mutant 'N-BIND11-zero-capture-dispatch' 'src/formal/set_calculus.jl' `
        'return set_membership_formula(element, normalization.value; context)' `
        'return membership_formula(element, normalization.value)' `
        'test/hardening/mutation/mut_bind11_zero_capture_dispatch.jl' `
        'V03-BIND-11 capture elimination restores comprehension semantics'
    Invoke-Mutant 'V03-BIND12-membership-self-authority' 'src/formal/binder_recipes.jl' `
        'value=canonicalize(recipe; context)' `
        'value=canonicalize(recipe; context=(context === nothing && recipe isa _ScopedMembershipFormula ? FormationContext(recipe.qualification) : context))' `
        'test/hardening/mutation/mut_bind12_membership_self_authority.jl' `
        'V03-BIND-12 transformed membership requirement stays deferred'
    Invoke-Mutant 'V03-BIND12-family-self-authority' 'src/formal/binder_recipes.jl' `
        'return family_value(family, index; context=current)' `
        'return family_value(family, index; context=(index isa ParameterTerm ?`n            extend_formation_context(current, membership_formula(index,`n                _semantic_domain(family.index_set, family.index_kind).formation_domain)) : current))' `
        'test/hardening/mutation/mut_bind12_family_self_authority.jl' `
        'V03-BIND-12 family index requirement stays deferred'
    Invoke-Mutant 'H-trace-target-binding' 'src/reasoning/finite_reasoning.jl' `
        'event.kind === :witness && _ir_equal(event.formula, result.target)' `
        'event.kind === :witness' `
        'test/hardening/mutation/mut_h_trace_target.jl' `
        'MUTATION KILLER H-TRACE-TARGET'
    Invoke-Mutant 'BIND13-map-unconditional-conclusion' 'src/formal/scoped.jl' `
        '_check_scoped_term(term, facts)`n    if term isa MapApplicationTerm' `
        'term isa MapApplicationTerm || _check_scoped_term(term, facts)`n    if term isa MapApplicationTerm' `
        'test/hardening/bind13_structural_authority.jl' `
        'BIND-13 contextual map and pair derivation'
    Invoke-Mutant 'BIND13-pair-unconditional-conclusion' 'src/formal/scoped.jl' `
        '_check_scoped_term(term, facts)`n    if term isa MapApplicationTerm' `
        'term isa PairTerm || _check_scoped_term(term, facts)`n    if term isa MapApplicationTerm' `
        'test/hardening/bind13_structural_authority.jl' `
        'BIND-13 contextual map and pair derivation'
    Invoke-Mutant 'BIND14-family-index-premature-structural-demand' 'src/formal/set_calculus.jl' '_contains_deferred_reduction_source(index)' 'false' 'test/hardening/bind14_family_index_integration.jl' 'IV-021-01 deferred structural family index'
    Invoke-Mutant 'BIND14-open-bv-source-erasure' 'src/formal/binder_recipes.jl' `
        'for dependency in _open_bound_dependencies(source)`n        index, kind = dependency[2], dependency[3]' `
        'for dependency in ()`n        index, kind = dependency[2], dependency[3]' `
        'test/hardening/bind14_contextual_reduction.jl' `
        'V03-BIND-14 contextual reduction / source retention'
    Invoke-Mutant 'FP3B001-forall-stale-source' 'src/formal/binders.jl' `
        'elseif formula isa _SurfaceForAllInFormula`n        domain = canonicalize_term(formula.domain)`n        local_fact = _binder_local_membership_fact(formula.variable, domain)' `
        'elseif formula isa _SurfaceForAllInFormula`n        domain = canonicalize_term(formula.domain)`n        local_fact = membership_formula(formula.variable,`n            formula.variable.binder_domain)' `
        'test/hardening/mutation/mut_fp3b001_binder_domain.jl' `
        'FP-3B0-01 nested forall over deferred map domain'
    Invoke-Mutant 'FP3B001-exists-stale-source' 'src/formal/binders.jl' `
        'elseif formula isa _SurfaceExistsInFormula`n        domain = canonicalize_term(formula.domain)`n        local_fact = _binder_local_membership_fact(formula.variable, domain)' `
        'elseif formula isa _SurfaceExistsInFormula`n        domain = canonicalize_term(formula.domain)`n        local_fact = membership_formula(formula.variable,`n            formula.variable.binder_domain)' `
        'test/hardening/mutation/mut_fp3b001_binder_domain.jl' `
        'FP-3B0-01 nested exists over deferred map domain'
    # FP3B001-comprehension-stale-source and FP3B001-family-stale-source:
    # the implementation campaign believed these site mutants semantically
    # unkillable (nominal-only coincidence). Independent verification
    # (942d60c, R2 LEGAL_DISTINGUISHING_INPUT_FOUND) refuted that with
    # BV-carrying legal public inputs; both mutants flip their positive BV
    # owner rows VALUE -> REJECT and die as ordinary assertion failures.
    Invoke-Mutant 'FP3B001-comprehension-stale-source' 'src/formal/binder_recipes.jl' `
        'local_fact = _binder_local_membership_fact(recipe.variable, ambient)' `
        'local_fact = membership_formula(recipe.variable, recipe.variable.binder_domain)' `
        'test/hardening/mutation/mut_fp3b001_binder_domain.jl' `
        'FP-3B0-01 comprehension BV ambient uses shifted validated domain'
    Invoke-Mutant 'FP3B001-family-stale-source' 'src/formal/binder_recipes.jl' `
        'index_domain = _semantic_domain(index_set, recipe.index_kind)`n        local_fact = _binder_local_membership_fact(recipe.variable,`n            index_domain.formation_domain)' `
        'index_domain = _semantic_domain(recipe.index_set, recipe.index_kind)`n        local_fact = membership_formula(recipe.variable, index_domain.formation_domain)' `
        'test/hardening/mutation/mut_fp3b001_binder_domain.jl' `
        'FP-3B0-01 family BV index ambient uses shifted validated domain'
    Invoke-Mutant 'FP3B001-helper-shift-dropped' 'src/formal/binders.jl' `
        '_binder_local_membership_fact(variable, validated_domain) =`n    membership_formula(variable, _shift_term(validated_domain, 1, 0))' `
        '_binder_local_membership_fact(variable, validated_domain) =`n    membership_formula(variable, validated_domain)' `
        'test/hardening/mutation/mut_fp3b001_validated_context.jl' `
        'FP-3B0-01 validated binder-domain local fact invariant'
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
