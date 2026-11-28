# SZThm33: the Silverberg–Zarhin Galois criterion for semistable reduction

This directory proves `SZRaynaud.SilverbergZarhinThm33`, Theorem 3.3 of A. Silverberg and
Yu. G. Zarhin, *Semistable reduction and torsion subgroups of abelian varieties*, Ann. Inst.
Fourier 45 (1995), 403–420, p. 405 (the Galois criterion for semistable reduction, attributed
there to Grothendieck). The statement is defined in the umbrella module
`ZInQKernel/Contrib/OneProof/SZThm33.lean`, which `IntermediateTate.lean` and
`WildInertiaOfSquare.lean` import (the umbrella does not import the directory). The chain module
`ZInQKernel/OneProof/H/TailZ100.lean` imports `SemistableCriterion.lean` and fills the field
`silverbergZarhinThm33` of `HDec.HSyn.OpenResearchLeaves73` with
`SZRaynaud.silverbergZarhinThm33_proof`; its `OpenResearchLeaves74` is `OpenResearchLeaves73`
without that field. The field comes from `ZInQKernel/OneProof/H/TailZ97.lean`, which imports only
the umbrella module; there `SZRaynaud.elliot_of_sz33` (umbrella module) derives the field
`elliotWildInertiaTrivial` from it. Outside the chain, `SZThm35/Thm35.lean` imports
`SemistableCriterion.lean`, and `SZThm35/RationalTorsionInertia.lean` imports
`FiniteInertiaFixed.lean` and `RationalFixedTate.lean`.

In words: let `O` be a discrete valuation ring of a field `K`, `Ω` an algebraic closure of `K`,
`w` a valuation ring of `Ω` over `O`, `A` an abelian variety over `K` and `ℓ` a prime invertible
in `O`. Suppose `A` has semistable reduction over `O` or over the restriction of `w` to some
finite separable subextension `E` (a discrete valuation ring). Then `A` has semistable reduction
over `O` (`HasSemistableReductionSZ`) if and only if `τ(σx − x) = σx − x` for all inertia
elements `σ, τ` of `w` and all `x` in `V_ℓ(A) = ℚ_ℓ ⊗ T_ℓ(A)` (`VΩ`, acted on by `galVΩ`).

## Main results

All declarations are in namespace `SZRaynaud`; `Ambient.` names are in `SZRaynaud.Ambient`.

* `silverbergZarhinThm33_proof : SilverbergZarhinThm33` (`SemistableCriterion.lean`): both
  directions, from the two theorems below.
* `levelTwo_of_semistableReductionSZ` (`SemistableCriterionForward.lean`): the forward
  direction. If `HasSemistableReductionSZ A O` and `ℓ` is invertible in `O`, then
  `τ(σx − x) = σx − x` on `VΩ A Ω ℓ` for all inertia `σ, τ`. It takes no
  potential-semistability hypothesis.
* `elliotWildInertiaTrivial_proof : ElliotWildInertiaTrivial`
  (`SemistableCriterionForward.lean`): at a finite place of a number field, under semistable
  reduction and for `ℓ` invertible in `O`, wild inertia acts trivially on `T_ℓ(A)`. It is the
  forward direction passed through `elliot_of_semistable_levelTwo` (`WildInertiaOfSquare.lean`).
* `silverbergZarhinThm33_reverse` (`SilverbergZarhinReverse.lean`): the reverse direction. It
  takes the potential-semistability disjunction `hpot` and the inertia condition `hI`, and gives
  `HasSemistableReductionSZ A O`.
* `silverbergZarhinThm33_reverse_of_geometric_descent` (`SemistableComparisonReverse.lean`):
  the same conclusion under the extra hypothesis `hdesc` that every group model `M` over `O`
  with `M.IsSemistable` satisfies `IsSemistableResT M`. `silverbergZarhinThm33_reverse`
  supplies `hdesc` by `isSemistableResT_of_geometric`.
* `Ambient.isSemistable_of_finiteExtension_of_levelTwo` (`SemistableComparisonReverse.lean`):
  for a finite extension `E/K` inside `Ω` with discrete valuation rings `P` over `O` (`hP`) and
  `w` over `P` (`hp`), `ℓ` invertible in `O` (`hu`), a Néron model `M` of `A` over `O` (`hM`)
  and a Néron model `N` of `A_E` over `P` (`hN`) with `N.IsSemistable` (`hNss`), if
  `σ(σt − t) = σt − t` on `VΩ A Ω ℓ` for every inertia `σ` (`hTwo`), then `M.IsSemistable`.
* `isSemistableResT_of_geometric` (`ResidueSemistabilityDescent.lean`): `M.IsSemistable`
  implies `IsSemistableResT M`, that is, the identity component of the special fibre over the
  residue field `k` itself is an extension of an abelian variety by a torus.
* `Ambient.levelTwo_of_semistable_identityModel` (`TateWeilSpecialization.lean`): the core of
  the forward direction, for `w` a valuation ring of `AlgebraicClosure K` over `O` (`hw`) and
  `ℓ` invertible in `O` (`hu`). Given a Néron model `M` (`hM`) with `M.IsSemistable` (`hS`), an
  open immersion of group objects `i : H.G ⟶ M.G` onto the identity component (`hi`) with `H`
  geometrically integral and `i` compatible with the generic fibres (`hg`), and an invertible
  sheaf `L` on `H.G` whose generic restriction is very ample (`hL`), the inertia condition holds
  on `VΩ A (AlgebraicClosure K) ℓ`. `levelTwo_of_semistableReductionSZ` applies it over the
  inertia field `GapSHPair.inertiaField w`, with `H`, `i` and `L` from
  `SZRaynaud.Relative.exists_inertiaFieldModelLine`. `levelTwo_of_strictInertia`
  (`StrictInertiaCriterion.lean`) and `levelTwo_of_closureEquiv` (`ClosureInertiaTransfer.lean`)
  carry the condition from the inertia field and from `AlgebraicClosure` back to `K` and `Ω`.
* `Ambient.mem_range_modelEmbedRationalΩ_iff` (`RationalFixedTate.lean`): for a Néron model
  (`hN`) and `ℓ` invertible in `O`, the image of the rational Tate module of the geometric
  special fibre in `V_ℓ(A)` is the subspace fixed by every inertia element.
* `fixed_of_intermediateFixed_of_levelTwo` (`FiniteInertiaFixed.lean`): under
  `σ(σx − x) = σx − x` for inertia over `K`, a vector fixed by the inertia of a finite extension
  `E` inside `Ω` is, after `intermediateRationalTateEquiv`, fixed by the inertia over `K`.

## Files

`PicSpecialization/` holds 38 modules; the other 74 are at the top level of the directory.

| Files | Content |
|---|---|
| `SemistableCriterion.lean` | `silverbergZarhinThm33_proof` |
| `SemistableCriterionForward.lean`, `StrictInertiaCriterion.lean`, `StrictWeilForm.lean`, `ClosureInertiaTransfer.lean`, `IntermediateTate.lean`, `WildInertiaOfSquare.lean` | forward direction: base change to the inertia field, an inertia-invariant alternating form on `V_ℓ(A)` from a polarization (`exists_strictWeilForm`), change of algebraic closure, `T_ℓ(A_E) ≃ T_ℓ(A)` (`intermediateTateEquiv`), the wild-inertia consequence |
| `TateWeilSpecialization.lean`, `SemistableWeilLevels.lean`, `SemistableToricCriterion.lean`, `ToricOrthogonalityAssembly.lean`, `ToricIdentitySpecialFibre.lean`, `SplitToricInclusion.lean`, `ToricTateAssembly.lean`, `ToricTateMap.lean`, `SemistableFixedRank.lean`, `SemistableTateRank.lean`, `TorsionCountExact.lean`, `SemistableDimensions.lean` | forward core: the inertia-fixed subspace has rank `2b + r` (`finrank_inertiaFixedTateSubspace_of_split`); the toric part lies in it and is orthogonal to it under the form; the ranks then make the fixed subspace coisotropic, which is the condition (`levelTwo_of_integral_toric_orthogonality`) |
| `ValuationGenericActions.lean`, `ValuationGenericFibre.lean`, `ValuationResidueFibre.lean`, `ValuationSliceClass.lean`, `ValuationToricPairing.lean`, `ValuationToricRankOne.lean`, `ValuationTorsionFactors.lean`, `ValuationWeilEvaluation.lean`, `ValuationWeilProducts.lean` | the Weil pairing of torsion sections over the valuation ring `w`; it is trivial when one section specializes into the torus (`valuationWeilValue_eq_one_of_toric`, `valuationWeilValue_eq_one_of_rankOne`) |
| `PicSpecialization/*.lean` | Picard classes and trivializations on `G × G` and on rank-one toric products: `deltaClass`, `productDeltaClass`, frames along the axes, evaluation of relative Weil functions, `rankOne_special_coefficient_eq_one` (namespaces `ZInQ.ToricOrthogonality`, `PicDict.Transport`, `PicDict.DirectPairing`) |
| `TateSpecialization.lean`, `TorsionLiftRelative.lean`, `EtaleLiftRelative.lean`, `HenselianEtaleSections.lean`, `AmbientValuationHenselian.lean`, `PullbackTate.lean`, `PullbackTateLift.lean`, `TateModelNaturality.lean` | unique lifting of prime-to-residue torsion towers over a henselian test ring (mostly namespace `SmoothGroup`; `AmbientValuationHenselian.lean` and part of `TateModelNaturality.lean` are in `SZRaynaud`) |
| `AmbientValuationEmbedding.lean`, `ModelTateEmbedding.lean`, `GenericBaseChange.lean`, `GeomResidueField.lean`, `GeomSpecialTate.lean`, `GeomTateNaturality.lean`, `GeomTateSections.lean`, `InertiaFieldFixed.lean`, `FixedTorsionDescent.lean`, `NeronSections.lean`, `FixedTateSpecialization.lean`, `RationalFixedTate.lean` | the Tate module of the geometric special fibre inside `T_ℓ(A)`, and its image as the inertia invariants |
| `TateIdentityComponent.lean`, `FiniteFixedTate.lean`, `ConnectedTateLift.lean`, `IdentitySpecialFibre.lean`, `IdentityTateComparison.lean` | Tate towers of a finite-type group lie in its identity component; identity models and their geometric special fibres |
| `SilverbergZarhinReverse.lean`, `SemistableComparisonReverse.lean`, `DominantGeometricComparison.lean`, `FiniteSpecialization.lean`, `FiniteComparisonCriterion.lean`, `GeometricComparisonTateSurjectivity.lean`, `FiniteInertiaFixed.lean`, `TateLevelSurjectivity.lean`, `SemiabelianTorsionDominance.lean`, `AbelianTorsionDominance.lean`, `ToricTorsionDensity.lean`, `SameDimGroupComparison.lean`, `OpenComparisonSemistable.lean` | reverse direction: the comparison to the Néron model over `P` is surjective on rational Tate modules of the geometric special fibres, hence dominant on identity components, hence locally quasi-finite and an open immersion, which carries semistability back to `M` |
| `ResidueSemistabilityDescent.lean`, `SemiabelianQuotientDescent.lean`, `DescentKernelPairs.lean`, `ToricKernelPairs.lean`, `ToricKernelRigidity.lean`, `ToricKernelTransport.lean`, `ToricSchemeCoordinates.lean`, `ToricSchemeTorsionDensity.lean` | descent of the semiabelian presentation from `k̄` to `k` (`isSemistableResT_of_geometric`) |

## What the results assume

* No `sorry` and no `axiom` occur in the directory. The proofs use proved results from sibling
  modules: `SZRaynaud.Relative.exists_inertiaFieldModelLine`
  (`DirectWeil/IdentityModelPolarization.lean`) for the very ample line on the identity model over
  the inertia field, and `NeronDVR.neronSchemeExtensionDedekind_proof`
  (`NeronDVR/RelativeSquare.lean`) for a Néron model over `O` in the reverse direction.
  `elliot_of_semistable_levelTwo` and `elliot_of_sz33` use `wildPeriodCoprime_proof`
  (`WildPeriodCoprime.lean`).
* `SilverbergZarhinThm33` takes the potential-semistability disjunction as a hypothesis of both
  directions; only the reverse direction uses it. `SZThm35/Thm35.lean` supplies it from
  `SilverbergZarhinThm34` in `silverbergZarhinThm35_of_sz34`.
* Readings recorded in the umbrella docstring: the absolute Galois group and the valuation are
  modelled on an algebraic closure `Ω` rather than a separable closure; "semistable at `w`" for
  the infinite extension is read as semistable at the restriction of `w` to a finite separable
  subextension; "inertia acts trivially on `V_ℓ(A)/V_ℓ(A)^I`" is written as
  `τ(σx − x) = σx − x`.
* `HasSemistableReductionSZ A O` (`SZRaynaud.lean`) is existential: a Néron model of `A` over
  `O` whose special fibre over `k` has identity component an extension of an abelian variety by a
  torus, not necessarily split (`DictModels.RaynaudOr.IsSemistableResT`,
  `RaynaudSemistableOr.lean`). `ReductSplit.GroupModelO.IsSemistable`
  (`ZInQKernel/OneProof/H/TailZ7.lean`) is the geometric form, over `k̄` with a split torus;
  `isSemistable_of_sz` and `isSemistableResT_of_geometric` pass between the two.
