# CharPolyPort: the degree polynomial of an abelian variety, vendored from Anthropic's FLT library

This directory supplies two inputs of `ZInQKernel/Contrib/OneProof/DegHomogPolyFLT.lean`, which
proves `ZInQ.Contrib.OneProof.DegPolyFLT.degHomogPoly : DegDet.DegHomogPoly`: over an algebraically
closed field `k` of any characteristic, for every abelian variety `A` and every finite family
`e₁, …, e_r ∈ End(A)`, `x ↦ degEnd(∑ xᵢ eᵢ)` is a homogeneous rational polynomial of degree
`2 dim A`. `FinrankGeneric.lean` proves that the rank of a finite flat surjective morphism of
integral schemes at the generic point is the degree of the function-field extension.
`Vendor/AnthropicFLT/` holds 59 modules taken from anthropics/fermats-last-theorem at `6e837e75`
(Apache-2.0): the statement of Anthropic's degree polynomial
(`exists_isHomogeneous_eval_eq_endDegree_of_abelianSchemePropertyBundle` below) and the modules of
its proof that are not already elsewhere in `ZInQKernel/Contrib/`. Most of that proof's closure is
in the FLT vendor `ZInQKernel/Contrib/CloudB3W16Torsion/Vendor/AnthropicFLT/`.

Outside the directory, only `DegHomogPolyFLT.lean` imports it (`FinrankGeneric` and the `Theorems/`
module of the main vendored theorem; `scratch/` excluded), and the only importer of
`DegHomogPolyFLT.lean` is `ZInQKernel/OneProof/H/TailZ73.lean`. The chain uses the directory
through `TailZ73`, whose "Fields removed" line drops the bundle field `charPolyIndepOfEllAlgClosed`
(`ZInQ.Contrib.AVB1.CharPolyIndepOfEllAlgClosed`, Mumford §19 Thm 4: for an endomorphism `φ` of an
abelian variety over an algebraically closed field `k`, one monic `P ∈ ℤ[X]` is the characteristic
polynomial of `V_ℓ(φ)` for every prime `ℓ` with `(ℓ : k) ≠ 0`). In `TailZ73`,
`HDec.HSyn.OpenTextbookLeaves18` is `OpenTextbookLeaves17` without that field, and
`HDec.HSyn.openTextbookLeaves17_of_OpenTextbookLeaves18` fills it with
`ZInQ.Contrib.OneProof.CharPolyCharP.charPolyIndepOfEllAlgClosed_of_degHomogPoly'` applied to
`ZInQ.Contrib.OneProof.DegPolyFLT.degHomogPoly`. No later generation adds the field back. At
3d7fd0759, `TailZ73` is in the import closure of `ZInQKernel/OneProof/Main.lean` (which imports
`TailZ118`), and the field is not a hypothesis of `frozenTarget` and is not listed in
`docs/one-proof/OPEN.md`.

## Main results

In namespace `ZInQ.Contrib.OneProof.CharPolyPort` (`FinrankGeneric.lean`):

* `rankAtStalk_bot_eq_finrank`: for domains `R`, `S` (one universe) with `S` finite and flat over
  `R`, fraction rings `K` of `R` and `L` of `S`, and an algebra `K → L` with scalar towers
  `R → K → L` and `R → S → L`, the rank of `S` at the zero prime of `R` (`Module.rankAtStalk`) is
  `Module.finrank K L`. The proof shows that `L` is the localization of `S` at the image of the
  nonzero elements of `R` (`isLocalization_algebraMapSubmonoid`, from `exists_dvd_algebraMap`: a
  nonzero element of `S` divides the image of a nonzero element of `R`), so `L` is the base change
  `K ⊗_R S`.
* `finrank_genericPoint`: for `f : X ⟶ Y` finite and flat between integral schemes, with
  `hf : Function.Surjective f`, `Scheme.Hom.finrank f (f η_X)` is the `finrank` of the stalk of
  `X` at its generic point `η_X` over the stalk of `Y` at `f η_X`, through the stalk map. The
  proof takes an affine open around `f η_X`, uses `isFractionRing_of_atPrime_bot` for the two
  stalks and applies `rankAtStalk_bot_eq_finrank`.

Vendored, in their upstream namespaces (statements in `Vendor/AnthropicFLT/Theorems/`), in
`GoodReductionJacobian.RelativeGroupLaw` unless another namespace is given:

* `exists_isHomogeneous_eval_eq_endDegree_of_abelianSchemePropertyBundle`: for `K` algebraically
  closed, `f : A ⟶ Spec K`, a relative group law `L` that is commutative (`hc`),
  `hA : AbelianSchemePropertyBundle K f`, `[SmoothOfRelativeDimension g f]` and endomorphisms
  `α i` over `Spec K` that respect the law (`hα`), there is a homogeneous `P ∈ ℚ[X_i]` of
  degree `2g` with `endDegree(∑ nᵢ αᵢ) = P(n)` for all `n : ι → ℤ`, the sum taken in the group
  of points (`∏ i, α i ^ n i` for `L.pointCommGroup hc f`). `endDegree` is the rank of the
  kernel group scheme, `0` if the kernel is not finite.
* Its steps, each with its own named hypotheses:
  `exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle`
  (`n ↦ endDegree(n α + β)` is a polynomial of degree at most `2g`); in
  `GoodReductionJacobian.AbelianSchemePropertyBundle`,
  `exists_isInvertible_coeff_pos_forall_eulerChar_tensorPow_eq` (an invertible sheaf `𝓛` whose
  Euler characteristics `χ(𝓛^m)` are a polynomial in `m` with positive `g`-th coefficient);
  `coeff_eq_endDegree_mul_coeff_of_forall_eulerChar_tensorPow_eq` and
  `coeff_eq_zero_of_not_isFinite_endKerStr_of_forall_eulerChar_tensorPow_eq` (pulling back by
  `γ` multiplies that coefficient by `endDegree γ`, resp. gives `0` when the kernel of `γ` is
  not finite); `endDegree_schemeHomOverComp_of_isFinite_of_flat` (multiplicativity for finite
  flat maps); `isFinite_endKerStr_of_surjective`; flatness of `[n]`
  (`flat_schemeNsmul_of_isFinite_of_field`,
  `flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle`,
  `isFinite_and_flat_schemeNsmul_of_isUnit`).
* Algebra used on the way: `AddCommGroup.apply_zsmul_add_eq_of_forall_cube` (a map satisfying
  the cube identity is quadratic along `n ↦ n • x + y`),
  `AddCommGroup.exists_mvPolynomial_totalDegree_le_eval_eq_of_forall_exists_polynomial_zsmul_add`,
  `MvPolynomial.isHomogeneous_of_forall_eval_intCast_mul_eq_pow_mul`, the local flatness
  criterion
  `Module.flat_of_isLocalHom_of_isNoetherianRing_of_finite_of_tor_one_residueField_isZero_univ`
  and the fibrewise criterion
  `IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map_univ`.

## Files

| File | Content |
|---|---|
| `FinrankGeneric.lean` | `exists_dvd_algebraMap`, `isLocalization_algebraMapSubmonoid`, `rankAtStalk_bot_eq_finrank`, `isFractionRing_of_atPrime_bot`, `finrank_genericPoint` (imports Mathlib only) |
| `Vendor/AnthropicFLT/Theorems/Thm_<name>.lean` (28 files) | the statement of `<name>`, closed by `p2m_exact_reverting` with the matching `solution` |
| `Vendor/AnthropicFLT/P2M/Sol/S_<name>.lean` (28 files) | the proof of `<name>`, as `P2MW.S_<name>.solution` |
| `Vendor/AnthropicFLT/Definitions/` (3 files) | `AlgebraicGeometry.schemeFibreEndo` (the endomorphism induced on the fibre over `s`), and the fibre-stalk and fibre-localization lemmas `kmf2_*` and `kmfloorsGlue_*` |
| `Vendor/AnthropicFLT/LICENSE`, `NOTICE.upstream`, `ATTRIBUTION.upstream.md` | the upstream license, notice and file-by-file attribution |

Every vendored `.lean` file starts with its upstream provenance and modification notices. Outside
the directory, the vendored modules import Mathlib, the FLT vendor
`ZInQKernel/Contrib/CloudB3W16Torsion/Vendor/AnthropicFLT/` (42 of the 59 modules) and modules of
`ZInQKernel/Contrib/CloudW02Connectedness/Vendor/AnthropicFLT/`: its `P2M/Util.lean`, which defines
the tactic `p2m_exact_reverting` (imported by all 56 `Theorems/` and `P2M/Sol/` files), and, in a
few files, its `OModulePresheaf` and `ProjSpace` definitions and
`Thm_AlgebraicGeometry_OModulePresheaf_cechFinite_of_isProper`. All 60 modules of the directory
are in the import closure of `DegHomogPolyFLT.lean`.

## Assumptions and what is left open

The directory's sources contain no `sorry` and declare no `axiom`.
`docs/research/charpoly-port.md` (§6) records the axioms of `finrank_genericPoint` and
`degHomogPoly` as `propext`, `Classical.choice` and `Quot.sound`. Nothing here is a leaf.

The vendored theorem is stated over FLT's objects (`RelativeGroupLaw`,
`AbelianSchemePropertyBundle`, `SmoothOfRelativeDimension`, `endDegree`), not over `PkgI3.AbVar`
and `degEnd`. The transport and the comparison are in `DegHomogPolyFLT.lean`, outside the
directory: `degHomogPolyEndDegree` applies the theorem through
`ZInQKernel/Contrib/CloudB3W16Torsion/RelativeBridges.lean`, and `degEnd_eq_endDegree` identifies
the two degrees from the glue Props `FinrankGenericEqDegEnd` and `FiniteEndSurjective`, both
proved there. Its `finrankGenericPoint` proves the Prop `FinrankGenericPoint` (stated for
`Scheme.{0}`) by applying this directory's `finrank_genericPoint`.

The port changed imports, namespaces and some FLT-suffixed names. The vendored files set
`backward.isDefEq.respectTransparency false`, except two `MvPolynomial` solution files, which set
its `.types` and `.instanceSearchTypes` forms. The research note (§4) lists five files with manual
repairs (tactic changes, and those two `MvPolynomial` options) and records that no statement
changed. The assembly from `DegHomogPoly` to `CharPolyIndepOfEllAlgClosed`
(`ZInQKernel/Contrib/OneProof/CharPolyCharP.lean`) is described in `docs/research/charpoly-p.md`.
