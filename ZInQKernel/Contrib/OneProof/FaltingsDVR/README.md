# FaltingsDVR: Faltings' extension lemma over a DVR

Faltings, Invent. Math. 73 (1983), p. 350, Lemma 1, says that a homomorphism between the generic
fibres of two semiabelian schemes over a normal base "läßt sich eindeutig auf ganz S fortsetzen".
`ZInQ.FaltingsRestate.FaltingsLemma1DVRPrint` (`FaltingsDict2.lean`) states this for `S = Spec O`
with `O` a DVR and the generic point as the dense open. This directory proves that statement with
no hypotheses: `faltingsLemma1DVRPrint_proof` (`FaltingsDVRProof.lean`). The chain uses it in
`ZInQKernel/OneProof/H/TailZ99.lean`, where `HDec.HSyn.openResearchLeaves72_of_OpenResearchLeaves73`
fills the field `faltingsLemma1DVRPrint` of `HDec.HSyn.OpenResearchLeaves72` with it; the
structure `HDec.HSyn.OpenResearchLeaves73` defined there has no such field. The chain also reaches
`FaltingsDVRReduction.lean` from `ZInQKernel/OneProof/H/TailZ117.lean`, through
`Contrib/OneProof/SZ34Printed.lean`, whose `silverbergZarhinThm34_of_printed` takes the
existence of Néron models from `neronSchemeModelExistsDVR_of_dedekind`.

The statement in Lean: `K` is a field, `O : ValuationSubring K` is a DVR, `A` and `B` are abelian
varieties over `K` (`PkgI3.AbVar K`), and `G : ReductSplit.GroupModelO A O`,
`H : ReductSplit.GroupModelO B O` are smooth, separated, quasi-compact group schemes over `Spec O`
whose generic fibres (base change along `ReductSplit.jO O`) are identified with `A` and `B` as
group schemes. Assume both satisfy `IsSemiabelianModelO` (`FaltingsRestateDVR.lean`): the closed
fibre, the base change along `closedFibreMap O`, is connected and satisfies
`DictModels.RaynaudOr.HasSemiAbelianIdCompTorus`. Then every homomorphism `f` between the generic
fibres is the generic fibre of a unique morphism `g : G.G ⟶ H.G` over `Spec O`.
`faltingsLemma1DVR_iff_print` (`FaltingsDict2.lean`) makes this equivalent to the homomorphism
form `FaltingsLemma1DVR` (`FaltingsRestateDVR.lean`). These names are in `ZInQ.FaltingsRestate`
as well.

Declarations are in the namespace `ZInQ.FaltingsRestate`, except those of `EtalePower.lean`,
`EtaleSections.lean`, `TorsionSpecialization.lean`, `StrictBaseChange.lean`, `PullbackPoints.lean`
and `ClosureTorsion.lean`, which are in `SmoothGroup`.

## Main results

* `faltingsLemma1DVRPrint_proof` (`FaltingsDVRProof.lean`) proves `FaltingsLemma1DVRPrint`. It
  composes the reductions below and closes the last one with
  `subsingleton_abelian_points_of_no_invertible_torsion`.
* **Néron comparison** (`FaltingsDVRReduction.lean`).
  * `faltingsLemma1DVRPrint_of_comparison`: `ReductSplit.NeronSchemeModelExistsDVR` and
    `SemiabelianNeronComparison` imply `FaltingsLemma1DVRPrint`. `SemiabelianNeronComparison` is
    the open-immersion clause of SGA 7 I, IX, Prop. 3.2 for semiabelian models: a morphism from a
    semiabelian model `G` to a Néron model `N` of the same abelian variety that restricts to the
    generic identification is an open immersion. The proof maps `H.G` and `G.G` to the Néron model
    of `B`; the image of `H.G` is the fibrewise identity component
    (`range_eq_idComp_of_comparison`), the map from `G.G` lands in it, and the lift through the
    open immersion is the extension. Uniqueness comes from the Néron mapping property.
  * `neronSchemeModelExistsDVR_of_dedekind`:
    `ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind` implies
    `ReductSplit.NeronSchemeModelExistsDVR`.
  * `isOpenImmersion_of_comparison`: a locally quasi-finite morphism `G.G ⟶ H.G` of group models of
    the same abelian variety that is an isomorphism on generic fibres is an open immersion.
  * `locallyQuasiFinite_of_comparison_closedFibre`: for such a morphism it suffices that its closed
    fibre be locally quasi-finite. `locallyQuasiFinite_closedFibre_of_fieldExtension`: that may be
    checked after any field extension of the residue field.
  * `faltingsLemma1DVRPrint_of_quasiFinite_comparison` and
    `faltingsLemma1DVRPrint_of_closed_quasiFinite_comparison`: `NeronSchemeExtensionDedekind` with
    `SemiabelianNeronComparisonQuasiFinite` (local quasi-finiteness of the comparison), resp. with
    `SemiabelianNeronComparisonClosedQuasiFinite` (the same on the closed fibre), implies
    `FaltingsLemma1DVRPrint`.
* **Finite kernel over `k̄`** (`FaltingsFinalReduction.lean`).
  `faltingsLemma1DVRPrint_of_torsion_detects_finite_kernel`: `SemiabelianTorsionDetectsFiniteKernel`
  implies `FaltingsLemma1DVRPrint`. That Prop says: over an algebraically closed field `k`, let
  `c : X ⟶ Y` be a homomorphism of smooth, separated, quasi-compact commutative group schemes, with
  `X` connected and `ZInQ.HeightSplit.HasSemiAbelianIdentityComponent X`; if every rational point
  of the kernel killed by some `m` with `(m : k) ≠ 0` is the identity, then the kernel
  `ZInQ.Contrib.MilneQuasiInverse.Kernel.kernelObject c` has finitely many points. The proof
  applies it over `ReductSplit.ResBarO O`, the algebraic closure of the residue field, with
  `NeronDVR.neronSchemeExtensionDedekind_proof`, `torsion_kernel_trivial_over_geometricPoint` and
  `locallyQuasiFinite_of_finite_kernel_points` (`FaltingsFiniteKernel.lean`: a homomorphism of
  group schemes over a field, locally of finite type, with finitely many kernel points, is locally
  quasi-finite).
* **Torsion in the special fibre** (namespace `SmoothGroup`).
  * `torsion_kernel_trivial_over_geometricPoint` (`ClosureTorsion.lean`): for group models `G`, `N`
    of the same abelian variety and `i : G.G ⟶ N.G` restricting to the generic identification, a
    `ResBarO O`-point of the special fibre of `G.G` that lies in the kernel of `i` and is killed by
    some `m` with `m ≠ 0` in `ResBarO O` is the identity. The proof passes to a strictly henselian
    DVR dominating `O` (`geometric_special_torsion_kernel_trivial_of_comparison`,
    `StrictBaseChange.lean`; `geometric_special_map_torsion_kernel_trivial`, `PullbackPoints.lean`).
  * `torsionMap_injective_special`, `field_torsion_kernel_trivial` and
    `algebraicClosure_residue_torsion_kernel_trivial` (`TorsionSpecialization.lean`): over a
    strictly henselian DVR `R`, a homomorphism of smooth, separated, commutative group schemes that
    is monic on the generic fibre is injective on special-fibre `m`-torsion for `m` a unit in `R`,
    and its kernel has no nonidentity `m`-torsion point over a field `k` with a universally
    injective `Spec k ⟶ Spec R` through the closed point, in particular over an algebraic
    extension of the residue field.
  * `etale_pow` (`EtalePower.lean`): multiplication by `m` on a smooth commutative group scheme
    over an affine base `Spec O` is étale when `m` is a unit in `O`.
    `exists_section_over_closed_of_etale` (`EtaleSections.lean`): over a strictly henselian DVR,
    every special-fibre point of an étale scheme lies on a section.
* **Finiteness of the kernel.**
  * `semiabelianTorsionDetectsFiniteKernel_of_abelian_image` (`SemiabelianFiniteness.lean`):
    `FiniteAbelianImageOfNoInvertibleTorsion` implies `SemiabelianTorsionDetectsFiniteKernel`.
    It uses `finite_rational_kernel_of_split_presentation` (`FaltingsSemistableKernel.lean`) for
    finitely many rational kernel points and `finite_of_finite_rational_points`
    (`FaltingsFiniteRational.lean`) to pass to finitely many points. The torus part is
    `torus_parameter_kernel_rational_trivial` (`FaltingsTorusKernel.lean`), from
    `eq_one_of_polynomial_torus_subgroup_no_torsion` (`FaltingsCyclicClosure.lean`): over an
    algebraically closed field `k`, a subgroup of `(kˣ)^r` cut out by polynomials, with no
    nonidentity element killed by an `m` invertible in `k`, is trivial.
  * `finiteAbelianImageOfNoInvertibleTorsion` (`FaltingsAbelianImage.lean`):
    `AbelianPointsSubsingletonOfNoInvertibleTorsion` implies
    `FiniteAbelianImageOfNoInvertibleTorsion`, through the closed group image
    (`exists_group_scheme_image`, `FaltingsImageGroup.lean`), its surjectivity on rational points
    (`surjective_points_of_dominant_group_hom`, `FaltingsImagePoints.lean`) and
    `finite_points_of_proper_group_no_invertible_torsion`.
  * `subsingleton_abelian_points_of_no_invertible_torsion` (`AbelianTorsionPoint.lean`): an abelian
    variety `B` over an algebraically closed field, of dimension `g`
    (`topologicalKrullDim B.X.left = g`, hypothesis `hg`), with no nonidentity rational point
    killed by an `n` invertible in the field, has at most one rational point.
    `exists_nonidentity_torsion_of_positive_dimension` gives a nonidentity `n`-torsion point in
    dimension `g > 0` for every `n > 1` invertible in the field.

## Files

| File | Content |
|---|---|
| `FaltingsDVRProof.lean` | `faltingsLemma1DVRPrint_proof` |
| `FaltingsDVRReduction.lean` | the Néron comparison: `range_eq_idComp_of_comparison`, `SemiabelianNeronComparison`, `faltingsLemma1DVRPrint_of_comparison`, `neronSchemeModelExistsDVR_of_dedekind`, `isOpenImmersion_of_comparison`, `locallyQuasiFinite_of_comparison_closedFibre`, `locallyQuasiFinite_closedFibre_of_fieldExtension`, the Props `SemiabelianNeronComparisonQuasiFinite` and `SemiabelianNeronComparisonClosedQuasiFinite` with the theorems from them |
| `FaltingsFinalReduction.lean` | `SemiabelianTorsionDetectsFiniteKernel`, `faltingsLemma1DVRPrint_of_torsion_detects_finite_kernel` |
| `FaltingsFiniteKernel.lean` | `locallyQuasiFinite_of_finite_kernel` (finite scheme-theoretic kernel), `locallyQuasiFinite_of_finite_kernel_points` (over a field) |
| `ClosureTorsion.lean` | `geometricPoint`, `torsion_kernel_trivial_over_geometricPoint` |
| `PullbackPoints.lean` | `pullbackPointEquiv` and its naturality, `geometricSpecialFibre`, `geometric_special_map_torsion_kernel_trivial` |
| `StrictBaseChange.lean` | `mono_pullback_map_of_generic_mono`, `comapSpec`, `geometric_special_torsion_kernel_trivial_of_comparison` |
| `TorsionSpecialization.lean` | `genericMap`, `injective_on_closed_of_generic_mono`, the torsion subscheme `torsion`, `torsionInclusion`, `torsionMap`, `torsionMap_inclusion`, `torsionMap_injective_special`, `residueObject`, `field_torsion_kernel_trivial`, `algebraicClosure_residue_torsion_kernel_trivial` |
| `EtaleSections.lean` | `exists_section_over_closed_of_etale`, `section_eq_of_closed_eq` (sections of an étale scheme over a local ring agreeing at the closed point are equal) |
| `EtalePower.lean` | `field_etale_pow` (over a field), `etale_pow` (over an affine base) |
| `SemiabelianFiniteness.lean` | `semiabelianTorsionDetectsFiniteKernel_of_abelian_image` |
| `FaltingsSemistableKernel.lean` | `FiniteAbelianImageOfNoInvertibleTorsion`, `finite_rational_kernel_of_split_presentation` |
| `FaltingsTorusKernel.lean` | `torus_parameter_kernel_rational_trivial` |
| `FaltingsCyclicClosure.lean` | `mvPolynomial_eval_eq_zero_of_powers` (a polynomial vanishing at all powers of `x` vanishes at every `y` satisfying the monomial relations of `x`), `eq_one_of_polynomial_torus_subgroup_no_torsion`; Mathlib only |
| `FaltingsFiniteRational.lean` | `finite_of_finite_rational_points` (Jacobson property); Mathlib only |
| `FaltingsAbelianImage.lean` | `AbelianPointsSubsingletonOfNoInvertibleTorsion`, `finite_points_of_proper_group_no_invertible_torsion`, `finiteAbelianImageOfNoInvertibleTorsion` |
| `FaltingsImageGroup.lean` | `isMonHom_of_relativeGroupLaw_mul`, `exists_group_scheme_image` (the scheme image of a quasi-compact group homomorphism over a field is a closed group subscheme, with a dominant factorization) |
| `FaltingsImagePoints.lean` | `exists_point_preimage_of_in_range`, `surjective_points_of_dominant_group_hom` |
| `FaltingsConstructible.lean` | `nonempty_interior_of_dense_constructible`; Mathlib only |
| `AbelianTorsionPoint.lean` | `exists_nonidentity_torsion_of_positive_dimension`, `subsingleton_abelian_points_of_no_invertible_torsion` |

The directory has no umbrella module; `FaltingsDVRProof.lean` imports every other module of the
directory, directly or transitively. Seven modules of the sibling directory SZThm33 import single
files of this directory: `AbelianTorsionDominance.lean` (`FaltingsAbelianImage`),
`EtaleLiftRelative.lean` (`EtaleSections`), `SameDimGroupComparison.lean` (`FaltingsFiniteKernel`),
`SemistableComparisonReverse.lean` (`FaltingsDVRReduction`), `ToricKernelTransport.lean` and
`TorsionLiftRelative.lean` (`EtalePower`), and `ToricTorsionDensity.lean` (`FaltingsTorusKernel`).
`Contrib/OneProof/SZ34Printed.lean` imports `FaltingsDVRReduction`.

## What the results assume

* `faltingsLemma1DVRPrint_proof` takes no hypotheses. The Props defined here
  (`SemiabelianNeronComparison`, `SemiabelianNeronComparisonQuasiFinite`,
  `SemiabelianNeronComparisonClosedQuasiFinite`, `SemiabelianTorsionDetectsFiniteKernel`,
  `FiniteAbelianImageOfNoInvertibleTorsion`, `AbelianPointsSubsingletonOfNoInvertibleTorsion`) are
  steps of the route. No declaration states one of them as a theorem; each is proved inside the
  proof terms of the reductions and of `faltingsLemma1DVRPrint_proof`, and the conditional
  theorems above keep them as named hypotheses.
* Proved results from outside the directory that the route uses include
  `NeronDVR.neronSchemeExtensionDedekind_proof` (`NeronDVR/RelativeSquare.lean`: Néron models over
  Dedekind domains that are not fields, with prescribed generic fibre and the Néron mapping
  property), `geomConnOfRationalPoint_proof` (`GeomConnOfRationalPoint.lean`: a connected scheme
  with a rational section is geometrically connected), `mumfordTorsionAlgClosed_proof`
  (`MumfordTorsionAlgClosed.lean`: for `n ≥ 1` invertible in an algebraically closed field, the
  group of rational `n`-torsion points of a `g`-dimensional abelian variety is `(ℤ/n)^{2g}`) and
  `GapSHPair.isSHSep_inertia` (`StrictHenselizationPair.lean`), which makes the valuation ring of
  the inertia field `GapSHPair.inertiaField` the strictly henselian DVR dominating `O`.
* The directory's sources contain no `sorry` and declare no `axiom`, and no module that
  `FaltingsDVRProof.lean` imports, directly or transitively, contains `sorry` or declares an
  `axiom`. The directory has no `#print axioms` file.
* The statement is a reading of Faltings' Lemma 1, specialized: the normal base is the spectrum of
  a DVR, the dense open is its generic point, and only models with abelian generic fibres
  (`GroupModelO`) occur. Faltings' semiabelian condition is read as `IsSemiabelianModelO`: a
  connected closed fibre with an open connected subgroup that is an extension of an abelian
  variety by a torus split over the algebraic closure, in the functor of points
  (`HasSemiAbelianIdCompTorus`). `docs/research/faltings-dict.md` compares `IsSemiabelianModelO`
  with the fibre conditions of the printed definition, and `docs/research/faltings-dict2.md`
  records the printed conclusion and the equivalence of the morphism and homomorphism forms.
  Neither note describes this directory's proof.
