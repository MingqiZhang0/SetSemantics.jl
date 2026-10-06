# Campaign 3B1-RP (Part 38): dedicated mutation campaign for the production-path
# range-independent family descriptor. Mirrors run_mutation_campaign.ps1
# mechanics exactly: per-mutant disposable tree, pristine control first,
# audit_loader.jl source verification, ordinary-assertion kill criteria.
# Mutation source is src/formal/range_independent_families.jl for every mutant
# (campaign Part 38: the shared binder machinery B axis is closed).
# Killer for every mutant: test/hardening/range_independent_family_descriptor.jl.
param([string]$Julia = '', [string]$Only = '')
$ErrorActionPreference = 'Stop'

if ([string]::IsNullOrWhiteSpace($Julia)) {
    $candidate = 'C:\Users\pc\.julia\juliaup\julia-1.13.1+0.x64.w64.mingw32\bin\julia.exe'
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
    $source = 'src/formal/range_independent_families.jl'
    $owner = 'test/hardening/range_independent_family_descriptor.jl'
    Invoke-Mutant 'RP-01-drop-parent-identity' $source `
        '_rif_wdigest_raw(buffer, descriptor.parent_digest)))' `
        '_rif_wdigest_raw(buffer, descriptor.foundation_digest)))' `
        $owner 'V03-3B1-RP range circularity'
    Invoke-Mutant 'RP-02-drop-foundation-identity' $source `
        '_rif_wdigest_raw(buffer, descriptor.foundation_digest)))' `
        '_rif_wdigest_raw(buffer, descriptor.parent_digest)))' `
        $owner 'V03-3B1-RP range circularity'
    Invoke-Mutant 'RP-03-drop-equality-interpretation-identity' $source `
        '_wstr(buffer, descriptor.equality_interpretation.id)))' `
        '_wstr(buffer, "foundation.set-equality.v1")))' `
        $owner 'V03-3B1-RP dependency integrity'
    # RP-04 redefined: encoding an empty requirement payload is INVALID (the
    # RIR-ID-11 decode recheck turns the manifest mismatch into a decode error,
    # not an ordinary assertion failure). The killable single-site analog drops
    # the qualification contribution from the derived dependency manifest (the
    # manifest is part of descriptor identity on the wire).
    Invoke-Mutant 'RP-04-drop-qualification-identity' $source `
        '    for requirement in membership_requirements`n        union!(ids, declaration_ids(requirement))`n    end' `
        '    nothing' `
        $owner 'V03-3B1-RP dependency integrity'
    Invoke-Mutant 'RP-05-drop-dependency-recomputation' $source `
        '        dependencies == derived || throw(ArgumentError(' `
        '        true || throw(ArgumentError(' `
        $owner 'V03-3B1-RP universal set firewall'
    # Part 38.111 candidate "accept caller dependency manifest at revalidation"
    # is intentionally absent: _validate_rif_descriptor's manifest recheck is
    # defense-in-depth behind the constructor, which enforces manifest equality
    # on every construction path (constructor, decode). No descriptor value with
    # a mismatched manifest can exist for revalidation to accept, so the mutant
    # is unreachable in isolation and would survive spuriously.
    Invoke-Mutant 'RP-07-allow-unknown-field-tags' $source `
        '        tag == expected || throw(PortableArtifactParseError(' `
        '        true || throw(PortableArtifactParseError(' `
        $owner 'V03-3B1-RP codec attack matrix'
    Invoke-Mutant 'RP-08-descriptor-as-formation-domain' $source `
        '_rif_session_local(descriptor::_RangeIndependentFamilyDescriptor) =`n    _rif_syntax_session_local(descriptor.body, descriptor.membership_requirements)' `
        'formal_kind(::_RangeIndependentFamilyDescriptor) = SetKind`n_rif_session_local(descriptor::_RangeIndependentFamilyDescriptor) =`n    _rif_syntax_session_local(descriptor.body, descriptor.membership_requirements)' `
        $owner 'V03-3B1-RP descriptor shape and authority firewall'
    Invoke-Mutant 'RP-09-allow-session-local-encode' $source `
        '    _rif_session_local(descriptor) && throw(ArgumentError(`n        "session-local range-independent family descriptors cannot be encoded"))' `
        '    nothing' `
        $owner 'V03-3B1-RP binder scope validation'
    Invoke-Mutant 'RP-10-skip-manifest-recheck-on-decode' $source `
        '        dependencies=dependencies)' `
        '        dependencies=nothing)' `
        $owner 'V03-3B1-RP codec attack matrix'
    Invoke-Mutant 'RP-11-missing-shift' $source `
        '    lowered = substitute_bound(descriptor.body, p; index=0)' `
        '    lowered = substitute_bound(descriptor.body, p; index=1)' `
        $owner 'V03-3B1-RP nested binder matrix'
    Invoke-Mutant 'RP-12-double-shift' $source `
        '    lowered = substitute_bound(descriptor.body, p; index=0)' `
        '    lowered = substitute_bound(shift_bound_variables(descriptor.body, 1), p; index=0)' `
        $owner 'V03-3B1-RP nested binder matrix'
    Invoke-Mutant 'RP-13-qualification-self-authorizes' $source `
        '        _has_formation_fact(facts, transported) ||' `
        '        true ||' `
        $owner 'V03-3B1-RP qualification matrix'
    Invoke-Mutant 'RP-14-decode-trusts-trailing-data' $source `
        '    reader.position == length(reader.bytes) + 1 || throw(`n        PortableArtifactParseError("trailing bytes after the descriptor"))' `
        '    nothing' `
        $owner 'V03-3B1-RP codec attack matrix'
    # Part 38.111 extra "wrong-kind index accepted" is redefined: neutralizing
    # the index-kind check alone survives, because substitute_bound re-rejects a
    # kind-mismatched replacement for BV-carrying bodies and no BV-free-body
    # wrong-kind call exists in the owner. The killable scope-discipline analog
    # accepts an open (free-BV) index term.
    Invoke-Mutant 'RP-15-open-index-accepted' $source `
        '    isempty(_rif_open_bound_indices(p)) || throw(ArgumentError(' `
        '    true || throw(ArgumentError(' `
        $owner 'V03-3B1-RP value matrix'
    Invoke-Mutant 'RP-16-empty-equality-interpretation-accepted' $source `
        '        isempty(value) && throw(ArgumentError(`n            "an equality interpretation id cannot be empty"))' `
        '        nothing' `
        $owner 'V03-3B1-RP descriptor shape and authority firewall'
    Invoke-Mutant 'RP-17-respectfulness-completeness-dropped' $source `
        '            required in descriptor.respectfulness_requirements || throw(ArgumentError(' `
        '            true || throw(ArgumentError(' `
        $owner 'V03-3B1-RP qualification matrix'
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
