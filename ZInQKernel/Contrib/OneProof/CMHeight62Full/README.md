# CMHeight62Full: the finite-place step and `cmHeight62` without hypotheses

This directory proves the finite-place inequality `ZInQ.Contrib.CMHeight62.Step7` and, through
it, the chain field `cmHeight62` (`HDec.CMBranch.CMHeight62`). `CMHeight62/` proves
`ZInQ.Contrib.CMHeight62.cmHeight62_of_step7' : Step7 → HDec.CMBranch.CMHeight62` (the exact
height formula and the archimedean identity) and leaves `Step7` as its one input. Here `Step7`
is proved from a local comparison at every finite place of `L`. The chain uses the result in
`ZInQKernel/OneProof/H/TailZ115.lean`, which imports
`ZInQKernel.Contrib.OneProof.CMHeight62Full.FinalAssembly` and sets the field `cmHeight62` of
`HDec.HSyn.OpenResearchLeaves85` to `cmHeight62_unconditional`
(`HDec.HSyn.openResearchLeaves85_of_OpenResearchLeaves86`); `OpenResearchLeaves86` is the bundle
without that field. All declarations below are in the namespace `ZInQ.Contrib.CMHeight62Full`;
names with a prefix such as `PlaceAssembly.` or `SpecialFibreGap.` are in that sub-namespace.

## Main results

* `cmHeight62_unconditional : HDec.CMBranch.CMHeight62` (`FinalAssembly.lean`), with no
  hypotheses. For number fields `K` and `L` with `[Algebra K L]`, an elliptic curve `E/K`
  (`E.dim = 1`), a group model `𝒢` of `E_L` over `𝓞_L` with `IsProper 𝒢.G.hom`, and for every
  `σ : L → ℂ` a period `τ_σ` of `E` at `σ|_K` with `Im τ_σ > 0`, the stable Faltings height of `E`
  is at most `(∑_σ summand62 τ_σ) / [L : ℚ]`.
* `step7_unconditional : ZInQ.Contrib.CMHeight62.Step7`. For number fields `K`, `L`, `E/K` of
  dimension one (`hdim`) with short datum `D`, a group model `𝒢` with `IsProper 𝒢.G.hom` and
  `η_W = D.etaW 𝒢 ≠ 0` (`hη`): `|N_{L/ℚ}(Δ_W)| ≤ N(J_η)^12`, where
  `J_η = coefficientFractionalIdeal 𝒢 hdim η_W hη`.
* `localComparison_unconditional`. Hypotheses: `E.dim = 1`, a short datum `D`,
  `IsProper 𝒢.G.hom` and `η_W ≠ 0`. At every finite place `v` of `L` there are a Weierstrass
  curve `W₀` over `L` whose discriminant is a `v`-unit (`v.valuation L W₀.Δ = 1`), a change of
  variables `C` with `C⁻¹ • W_L = W₀`, a `θ ≠ 0` such that every element of the Hodge lattice
  `𝒢.detLattice 1` is `r • θ` with `r` integral at `v` (`v.valuation L r ≤ 1`), and a `b` with
  `η_W = b • θ` and `v.valuation L u_C = v.valuation L b`.
* `abs_norm_le_of_comparisons` (`TreeStatements.lean`): for `W` over `K` with `W.Δ ≠ 0`, `η` in
  the Hodge space and a nonzero fractional ideal `J` whose submodule is the coefficient submodule
  of `η` in the Hodge lattice, these local tuples at every finite place give
  `|N_{L/ℚ}(Δ_W)| ≤ N(J)^12`.
* Results on group models and on proper group schemes:
  `genStalk_isDiscreteValuationRing` (the generic stalk `𝒪_{𝒢,ξ}` is a domain and a DVR when
  `E.dim = 1`), `GroupModel.smoothOfRelativeDimension_one` (`𝒢` is smooth of relative dimension
  one over `𝓞_L` when `𝒪_{𝒢,ξ}` is a DVR), `exists_hodgeLine` (when `𝒪_{𝒢,ξ}` is a DVR, the Hodge
  lattice lies on a line `𝒪_v · θ` with `θ ≠ 0` at every finite place `v`),
  `groupModel_isIntegral` (every group model is integral), and `SpecialFibreGap.specialFibreGap`
  (for a proper group scheme `G` over `Spec R₀`, a closed point `s` with `(R₀)_s` a DVR, and a
  localization `A` of a standard smooth chart of relative dimension one identified with the stalk
  at `e(s)` compatibly with the structure maps: the special-fibre residue field `κ_w` has
  transcendence degree at most one, every element of `L(1·P)` is constant, and no function has
  polar divisor exactly `1·P`, for every degree-one place `P`).
* Algebra with no tree input: `iInf_localization_height_one` (Hartogs for Noetherian integrally
  closed domains), `depthTwo_mem_range` (Hartogs for a Noetherian local ring with a nonzerodivisor
  `ϖ ∈ 𝔪` and `A/(ϖ)` a DVR), `exists_residuallyIndependent_basis` (a finite-dimensional subspace
  whose integral part lies in the span of a finite family has a residually independent basis,
  for a valuation with a uniformizer in the base field), `IntegralModel.exists_integralModel`
  (over a DVR `R` with `PerfectField (ResidueField R)`: if `w`-integral `x, y` have the seven
  monomials `1, x, y, x², xy, y², x³` in a subspace of dimension at most six, their reductions
  have exact pole orders two and three at a constant place `P` of `κ_w`, `x̄` is regular at every
  other constant place, and no element of `κ_w` has polar divisor exactly `1·P` (`hnsp`), then some
  `W0 : WeierstrassCurve R` with unit discriminant passes through `(e x, e y)` for a unit `e`),
  and `not_hasSimplePoleOnlyAt` (over an algebraically closed field, a function field of
  transcendence degree at most one with an automorphism fixing no degree-one place has no
  function with polar divisor exactly `1·P` at a degree-one place `P`).

## Files

| File | Content |
|---|---|
| `NormAssembly.lean` | `abs_norm_le_absNorm_pow_of_valuation`: `|N(Δ)| ≤ N(J)^n` from `v(a)^n ≤ v(Δ)` at every finite place and every `a ∈ J` (Mathlib only) |
| `Weierstrass.lean` | weight 12 (`valuation_pow_le_of_variableChange`) and `d(−x/y)` scaling by `u⁻¹` (`valuation_param_sub_le`) |
| `Reduction.lean` | `abs_norm_le_absNorm_pow_twelve_of_models`: the inequality from one unit-discriminant model per prime |
| `GenericComparison.lean` | two Weierstrass pairs with the same pole spaces differ by one change of variables |
| `TreeStatements.lean` | nodes N4, N13, N11-inst and the finite part of N6-bridge against the tree objects: `abs_norm_le_of_comparisons`, `exists_variableChange_of_riemannRoch`, `poleSpaceIn` |
| `Hartogs.lean`, `DepthTwoHartogs.lean` | Hartogs for Noetherian integrally closed domains and for depth-two local rings |
| `Lattice.lean`, `LatticeBasis.lean`, `LatticeFinite.lean` | residually independent families, existence of such a basis, finite generation of the pole lattices `M_n` |
| `GroupCurveNotP1.lean` | a group curve has no function with a single simple pole (node N9a) |
| `TranslationNoFixedPlace.lean` | a translation by `a ≠ 1` fixes no degree-one place, also on a fibre of a proper group scheme |
| `WeierstrassDVR.lean` | Weierstrass normalization over a DVR; singular reduction gives a rational parametrization |
| `IntegralModel.lean` | `IntegralModel.exists_integralModel` (node N10) |
| `PoleLadder.lean` | `dim L(n·P) ≤ n` under the gap at `1`; functions of exact pole orders two and three |
| `LocalStructure.lean` | at a section of a smooth algebra of relative dimension one over a DVR, `𝔪 = (ϖ, t)`, `ker = (t)`, regular local of dimension two (node N5) |
| `LocalStructureScheme.lean` | the standard smooth chart at `e(s)` and the stalk identifications (node N5-bridge) |
| `RelDimOne.lean` | relative dimension one at every point (node L0) |
| `IdentityPointDepth.lean` | the local ring at the identity point satisfies the depth-two hypotheses (node N6b) |
| `HorizontalPrimes.lean` | localization at `(t)` and at horizontal height-one primes (DVRs in characteristic zero) |
| `SpecialFibreDVR.lean` | local rings of the special fibre at closed points are DVRs |
| `SpecialFibreValuation.lean` | the valuation `w` of `A_(ϖ)`, its residue field `κ_w` and the place `ē` (node N6c) |
| `SpecialFibreFunctionField.lean` | `trdeg κ_w ≤ 1`; reductions of `M_n` land in `L(n ē)` given the centre hypothesis `hcentre` |
| `SpecialFibreGap.lean` | `SpecialFibreGap.specialFibreGap` on the geometric special fibre (node L5) |
| `Centre.lean`, `CentreData.lean` | `hcentre` from a proper model, then from a proper model smooth of relative dimension one (`CentreData.exists_centre_data`) |
| `LocalParameter.lean` | `−x₀/y₀ = u·t` with `u` a unit at the identity point (node N12-alg) |
| `PoleRegCore.lean` | the pole spaces `V_n` satisfy the hypotheses of `exists_finite_span_of_poleBound` |
| `HodgeLineGlue.lean` | the Hodge lattice on the line of the section parameter (`exists_hodgeLine`) |
| `SmallGlue.lean` | short facts for the per-place assembly (node L7) |
| `PlaceAssembly.lean` | `PlaceAssembly.hcmp_of_localData` and `PlaceAssembly.localComparison_core`, with the inputs `hL1` and `hL5` |
| `PlaceAssembly2.lean` | `PlaceAssembly2.localComparison_reduced` (`hL5` from `SpecialFibreGap.specialFibreGap`, the chart compatibility at `e(s)`) and `PlaceAssembly2.placeAssembly_reduced` |
| `TreeH1.lean`, `TreeH2.lean`, `TreeH3.lean`, `TreeH4.lean` | tree wiring: `𝒪_{𝒢,ξ}` is a DVR (H1), the identity place and `Ψ : Ω ≅ K(E_L)` (H2), the short coordinates on `E_L` (H3), `η_W` and its order (H4) |
| `TreeStep7.lean` | `localComparison`, `step7`, `cmHeight62_full` under `LocalAssemblyCore` and `ShortComparisonInput` |
| `FinalAssembly.lean` | `shortComparisonInput`, `groupModel_isIntegral`, `localAssemblyCoreK`, `localComparison_unconditional`, `step7_unconditional`, `cmHeight62_unconditional` |
| `Check*.lean` | `#print axioms` for the files above; `CheckAll.lean` and `CheckAll2.lean` import 10 and 21 of the source files (up to `TreeStatements.lean`) in one environment |

## Assumptions and readings

The files contain no `sorry` and declare no `axiom`. `cmHeight62_unconditional` and
`step7_unconditional` take no hypotheses, and `CheckFinalAssembly.lean` prints their axioms.

Several intermediate statements take named hypotheses that later files discharge:

* `TreeStep7.lean` states `step7` and `cmHeight62_full` under `LocalAssemblyCore` (node L6, curve
  over `L`) and `ShortComparisonInput` (items H3, H4). `FinalAssembly.lean` proves
  `shortComparisonInput` and `localAssemblyCoreK`, the per-place assembly with the curve over
  `K`, and repeats the proofs of `localComparison` and `step7` with these. `LocalAssemblyCore` in
  its own form is not proved.
* `PlaceAssembly.localComparison_core` takes `hL1` (centres of the constant places `O ≠ ē`) and
  `hL5` (gap and no simple pole at `ē`). `PlaceAssembly2.localComparison_reduced` discharges `hL5`
  from `SpecialFibreGap.specialFibreGap` and keeps `hL1`; `localAssemblyCoreK` discharges `hL1`
  from `CentreData.exists_centre_data`, together with that theorem's inputs `htr` and `hρ`.
* The module docstrings of `Reduction.lean`, `PlaceAssembly.lean` and `TreeStep7.lean` call the
  hypotheses of their theorems open. Each describes its own file: in `FinalAssembly.lean` those
  hypotheses are supplied (the per-place data of `Reduction.lean` by
  `localComparison_unconditional`, `hL1` and `hL5` as above, and `LocalAssemblyCore` replaced by
  `localAssemblyCoreK`).
* `poleBounds_of_place` keeps a hypothesis `hfd` that its proof does not use.

What the statements read:

* `HDec.CMBranch.CMHeight62` (`ZInQKernel/Contrib/OneProof/CMBranch.lean`) is the `≤` half of
  Barquero-Sanchez, Cadwallader, Cannon, Genao, Masri, Res. Number Theory 3 (2017), Eq. (6.2),
  for an elliptic curve with a proper group model over `𝓞_L`.
* `ZInQ.DefFaltings.GroupModel` is a smooth, separated, quasi-compact group scheme over `𝓞_L`
  with generic fibre isomorphic to `E_L` as a group (`ZInQKernel/HDecomp/Faltings/Models.lean`).
  Properness is a separate hypothesis. The stable height and the Hodge lattice `𝒢.detLattice 1`
  are the tree's definitions. `J_η` is `{a : a • η_W ∈ 𝒢.detLattice 1}` as a submodule, by
  `ZInQ.Contrib.RC53Assist.HodgeLatticeIdeal.coefficientFractionalIdeal_coe` (`rfl`).
