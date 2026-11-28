# DirectWeil: the Weil form of a polarization, and polarized group models over a DVR

This directory builds, for an abelian variety `A : PkgI3.AbVar K` and a prime `ℓ` invertible in
`K`, the Weil pairing of a polarization at every level `ℓⁿ`, its limit on the Tate module
`A.T ℓ` and its extension to `V_ℓ(A)`: a nondegenerate alternating form on a space of rank
`2 * A.dim` whose Galois multiplier is the cyclotomic character. Over a valuation it shows that
inertia preserves this form when `ℓ` is a unit, and that, for any inertia-invariant nondegenerate
form, the action condition of `SZRaynaud.SilverbergZarhinThm33` is coisotropy of the inertia
invariants. On the model side it proves the relative theorem of the square for a smooth group over
a DVR with geometrically integral fibres and proper generic fibre; over a strictly henselian DVR, a
projective immersion of such a group when it is also quasi-compact and separated, and a line on
the identity component of a group model whose generic restriction is very ample; and, over any
valuation ring, the comparison map from a group model to a Néron model. Ten modules of `SZThm33/`
and one of `SZThm35/` import it directly (list below); no module under `ZInQKernel/OneProof/`
does. `SZThm33/SemistableCriterion.lean` states `SZRaynaud.silverbergZarhinThm33_proof :
SilverbergZarhinThm33`, the type of the field `silverbergZarhinThm33` of `OpenResearchLeaves71`
(`ZInQKernel/OneProof/H/TailZ97.lean`); see the `SZThm33` README. The files landed in commit
`0e7006eff`.

Namespaces: `PicDict.DirectPairing` (the pairings over a field and the transport along
`E ≃ₐ[K] F`), `SZRaynaud` (the forms on `VΩ`, inertia, coisotropy, Néron comparison),
`SZRaynaud.Relative` (models over a DVR) and `PkgI3.Tate` (`TateFiniteSubgroup.lean`).

## Main results

* **A polarization with finite kernel.** `PicDict.DirectPairing.exists_veryAmple`
  (`PicTranslation.lean`): every abelian variety over any field has a very ample invertible sheaf.
  `finite_polarization_kernel_veryAmple` (`VeryAmplePolarizationKernel.lean`): for a very ample
  `M`, `polarization A (Scheme.Pic.mk M)` has finite kernel on the points over
  `AlgebraicClosure K`; so (`exists_finite_polarization_kernel`) every `A` has a class
  `L : A.X.left.Pic` such that `polarization A L` has finite kernel. Over an algebraically closed
  field, `native_square : MumfordSquareAC` (`PicTranslation.lean`) proves the theorem of the square
  `t_{x+y}^* c ⊗ c = t_x^* c ⊗ t_y^* c` for every class `c`, and
  `native_mul_pullback : MumfordMulNPicZeroAC` proves `[n]^* c = cⁿ` for every
  translation-invariant class `c`.
* **Finite levels** (`FiniteWeilPairing.lean`). For `0 < n` with `(n : K) ≠ 0`,
  `finitePairing A L hn hchar : Pairing A A n` is the Weil pairing of `polarization A L` on
  `n`-torsion, with values in `μ_n`. It is alternating (`finitePairing_self`) and Galois
  equivariant (`finitePairing_gal`), and an element pairing trivially with all of `A[n]` has
  trivial class (`finitePairing_right_radical`). `value_transition`: for `0 < m` and
  `(m * n : K) ≠ 0`, the level-`n` value at `m • x, m • y` is the `m`-th power of the level-`mn`
  value at `x, y`.
* **The Tate module** (`TateWeilPairing.lean`, `IntegralWeilPairing.lean`). For a prime `ℓ` with
  `(ℓ : K) ≠ 0`, `tatePairing A L hℓ : A.T ℓ →ₗ A.T ℓ →ₗ TMu K ℓ` is `ℤ_ℓ`-bilinear and
  alternating, with multiplier the cyclotomic character (`tatePairing_cyclotomic`). If the kernel
  of `polarization A L` is finite (hypothesis `hfin`), both radicals are zero
  (`tatePairing_left_radical`, `tatePairing_right_radical`). `exists_tateWeilForm`: for every
  prime `ℓ` with `(ℓ : K) ≠ 0`, `A.T ℓ` carries a left-separating alternating `ℤ_ℓ`-bilinear form
  whose multiplier at `σ : Gal K` is the cyclotomic character.
* **The rational Tate module** (`RationalWeilPairing.lean`). `exists_rationalWeilForm`: for
  `(ℓ : K) ≠ 0` and `A.dim = g`, `A.V ℓ` is finite dimensional of rank `2 * g` over `ℚ_ℓ` and
  carries a nondegenerate alternating form with the same multiplier.
* **Over a chosen closure `Ω`** (`ClosureTransport.lean`, `AmbientWeilPairing.lean`).
  `PicDict.DirectPairing.tateEquiv` transports the Tate module `ReductSplit.TΩ A E ℓ` along
  `E ≃ₐ[K] F`, Galois equivariantly (`tateEquiv_gal`). `SZRaynaud.exists_ambientWeilForm` gives
  the form of `exists_rationalWeilForm` on `VΩ A Ω ℓ` for `[IsAlgClosure K Ω]`, with the action
  `galVΩ` and multiplier `cyclotomicCharacter Ω ℓ`. `exists_ambientWeilForm_of_finite_kernel`
  does this for a given `L` with finite kernel (hypothesis `hL`) and
  `e : AlgebraicClosure K ≃ₐ[K] Ω`, and records that the form vanishes on `1 ⊗ x, 1 ⊗ y` exactly
  when `tatePairing` vanishes on their transports.
* **Inertia** (`InertiaRoots.lean`, `AmbientWeilPairing.lean`). `inertia_fixes_root_of_unity`:
  an inertia element `σ : Ω ≃ₐ[K] Ω` at `w` fixes every `n`-th root of unity when `n` is a unit
  in `w`. `cyclotomicCharacter_eq_one_of_inertia`: so, for `[IsAlgClosure K Ω]`, the cyclotomic
  character is `1` on inertia when `ℓ` is a unit in `w`. `exists_inertiaInvariantWeilForm`: for
  `[IsAlgClosure K Ω]`, `w` lying over `O`, `ℓ` a unit in `O` and `A.dim = g`, `VΩ A Ω ℓ` has a
  nondegenerate alternating form of rank `2 * g` preserved by inertia.
* **Coisotropy** (`InertiaCoisotropy.lean`). `coisotropic_iff_fixed_displacements`: for a
  representation `ρ` of a group by isometries of a nondegenerate form `B`, the invariants contain
  their orthogonal iff every displacement `ρ g x - x` is fixed by every `ρ h`.
  `coisotropic_iff_levelTwo`: for any inertia-invariant nondegenerate form `B` on `VΩ A Ω ℓ`,
  `B.orthogonal (inertiaFixedSpace A w ℓ) ≤ inertiaFixedSpace A w ℓ` iff the action condition in
  `SilverbergZarhinThm33` holds. Two dimension counts, for a nondegenerate form `B` on a finite
  dimensional `k`-space `V` and subspaces `U`, `W`: `coisotropic_of_toric_rank` gives
  `B.orthogonal U ≤ U` from `W ≤ U`, `W ≤ B.orthogonal U` and
  `finrank k V ≤ finrank k U + finrank k W`; `coisotropic_iff_unipotentRank_eq_zero` gives
  `B.orthogonal U ≤ U ↔ u = 0` under `hW : W = U ⊓ B.orthogonal U`,
  `hV : finrank k V = 2 * (a + t + u)`, `hU : finrank k U = 2 * a + t` and `hT : finrank k W = t`.
* **The relative square** (`RelativeModelSquare.lean`).
  `SZRaynaud.Relative.square_of_geometricallyIntegral`: for a DVR `R` with fraction field `K` and
  a group `G` over `Spec R` that is smooth with geometrically integral fibres and proper generic
  fibre, the pullbacks of `L : G.left.Pic` along left translation by a section `a` and by its
  inverse (`leftTranslationIso G a`) multiply to `L ^ 2`.
* **Projective models** (`RelativeModelPolarization.lean`). `exists_projectiveImmersion`: if `R`
  is moreover henselian with separably closed residue field and `G` is quasi-compact and
  separated, `G` has an immersion into `ℙ(coords; Spec R)` over `Spec R` with `coords` finite.
  `exists_modelLine_genericVeryAmple`: so `G` carries an invertible sheaf whose restriction to
  the generic fibre is very ample.
* **Identity components and Néron models** (`IdentityModelPolarization.lean`,
  `NeronModelComparison.lean`). `exists_identityModelLine`: over a henselian DVR `O` with
  separably closed residue field, a group model `M` has a geometrically integral open subgroup `H`
  with image `idCompSet M.G` and an invertible sheaf very ample on its generic fibre.
  `exists_inertiaFieldModelLine`: for a DVR `O`, `[IsAlgClosure K Ω]`, `w` lying over `O` and a
  Néron model `M` (hypothesis `hM : M.IsNeronModel`), the base change of `M` to `GapSHPair.wE w`
  (the strict henselization inside `Ω`, on the field `GapSHPair.inertiaField w`) is a Néron model
  with such an open subgroup, and the sheaf restricted to `A.baseChange E` along the model's
  generic identification (`genericModelLine`) is very ample.
  `SZRaynaud.exists_unique_neronModelComparison`: for a valuation subring `O` of `K` and group
  models `M` and `N` of `A` with `hN : N.IsNeronModel`, there is a unique group homomorphism
  `M.G ⟶ N.G` compatible with the generic identifications (`neronModelComparison`); it is an
  isomorphism on generic fibres (`neronModelComparison_generic_isIso`).
* **Tate towers** (`TateFiniteSubgroup.lean`, `PolarizationTateRadical.lean`).
  `PkgI3.Tate.eq_zero_of_mem_finite_subgroup`: a Tate tower with all components in one finite
  subgroup is zero. `tate_eq_zero_of_finitePairing_eq_zero`: for `(ℓ : K) ≠ 0`, a tower in the
  right radical of `finitePairing A L` at every level `ℓⁿ` is zero when the kernel of
  `polarization A L` is finite.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `PicTranslation.lean` | `PicDictionary`, `AllFieldNativeCube` (`CMSerreTateSupport/`), `CloudR2Poincare.L5.C1MultiplicativeSeesaw`, `CloudR2Poincare.L2.SeesawFiniteness`, `CloudR2Poincare.L2.VeryAmpleBaseChange`, `CloudW07JacobiansCurves` (`Group.QuasiProjective`) | `native_square`, `map_mul_of_translationInvariant`, `native_mul_pullback`, `phi_is_translationInvariant`, `phiHom`, `finite_kernel_veryAmple`, `exists_veryAmple` |
| `FiniteWeilPairing.lean` | `PicTranslation`, `PhiAmpleIsogenyOpen` | `polarization`, `torsionClass`, `trivialization`, `value`, `finitePairing` and its lemmas, `value_transition` |
| `VeryAmplePolarizationKernel.lean` | `FiniteWeilPairing` | `finite_polarization_kernel_veryAmple`, `exists_finite_polarization_kernel` |
| `TateFiniteSubgroup.lean` | `OneProof.H.LPrefix` | `PkgI3.Tate.eq_zero_of_mem_finite_subgroup`, `eq_zero_of_apply_eq_one_of_finite_kernel` |
| `PolarizationTateRadical.lean` | `FiniteWeilPairing`, `TateFiniteSubgroup` | `tate_eq_zero_of_torsionClass_eq_one`, `tate_eq_zero_of_finitePairing_eq_zero` |
| `TateWeilPairing.lean` | `FiniteWeilPairing` | `levelPairing`, `levelPoint`, `tateSeq`, `tatePairing`, `tatePairing_apply`, `tatePairing_self`, `tatePairing_gal`, `tatePairing_cyclotomic`, `levelPoint_surjective` |
| `IntegralWeilPairing.lean` | `TateWeilPairing`, `PolarizationTateRadical`, `VeryAmplePolarizationKernel` | `tatePairing_right_radical`, `tatePairing_left_radical`, `exists_tateWeilForm_of_finite_kernel`, `exists_tateWeilForm` |
| `RationalWeilPairing.lean` | `IntegralWeilPairing`, `MumfordTorsionAlgClosed` | `exists_rationalWeilForm_of_finite_kernel`, `exists_rationalWeilForm` |
| `ClosureTransport.lean` | `OneProof.H.TailZ7` | `pointEquiv`, `pointEquiv_gal`, `tateEquiv`, `tateEquiv_gal` |
| `InertiaRoots.lean` | `HDecomp.Objects`, `TauCeti` (`RootsOfUnity.LocalRing`) | `inertia_fixes_root_of_unity` |
| `AmbientWeilPairing.lean` | `RationalWeilPairing`, `ClosureTransport`, `InertiaRoots`, `SZThm33`, `TauCeti` (`CyclotomicCharacter`) | `exists_ambientWeilForm_of_finite_kernel`, `exists_ambientWeilForm`, `cyclotomicCharacter_eq_one_of_inertia`, `exists_inertiaInvariantWeilForm` |
| `InertiaCoisotropy.lean` | `AmbientWeilPairing`, `NativeTateCongruenceMatrices` (`CMSerreTateSupport/`) | `coisotropic_iff_fixed_displacements`, `inertiaTateRep`, `inertiaTateRep_apply`, `inertiaFixedSpace`, `mem_inertiaFixedSpace`, `coisotropic_iff_levelTwo`, `coisotropic_of_toric_rank`, `coisotropic_iff_unipotentRank_eq_zero` |
| `NeronModelComparison.lean` | `OneProof.H.TailZ14` | `exists_unique_neronModelComparison`, `neronModelComparison` and its three properties (`_hom`, `_generic`, `_generic_isIso`) |
| `RelativeModelSquare.lean` | `NeronDVR.RelativePicard`, `NeronDVR.UniversalSquare`, `NeronDVR.LocalPicard` | `genericMap`, `Generic`, `square_of_geometricallyIntegral` |
| `RelativeModelPolarization.lean` | `RelativeModelSquare`, `NeronDVR.IdentitySubgroup`, `NeronDVR.InvariantCartier`, `CloudR2Poincare.L2.VeryAmpleBaseChange`, `CloudW07JacobiansCurves` (`ProjectiveSpace.Embedding`) | `exists_affineOpen_containing_fibreGenerics`, `exists_projectiveImmersion`, `exists_genericVeryAmple_of_projectiveImmersion`, `exists_modelLine_genericVeryAmple` |
| `IdentityModelPolarization.lean` | `RelativeModelPolarization`, `FaltingsDict`, `NeronBaseChangeStrictHenselization` | `exists_identityModelLine`, `genericModelLine`, `veryAmple_genericModelLine`, `exists_inertiaFieldModelLine` |

`OneProof.H.*` is `ZInQKernel/OneProof/H/`; `AllFieldNativeCube` and
`NativeTateCongruenceMatrices` are top-level modules of the `CMSerreTateSupport` library. There is
no umbrella module `DirectWeil.lean` and no Check file in the directory.

## How the tree uses it

| Importer | Declarations of the directory it names |
|---|---|
| `SZThm33/StrictWeilForm.lean` | `exists_ambientWeilForm_of_finite_kernel`, `cyclotomicCharacter_eq_one_of_inertia`, `polarization`, `tateEquiv`, `tatePairing` |
| `SZThm33/SemistableWeilLevels.lean` | `exists_ambientWeilForm_of_finite_kernel`, `cyclotomicCharacter_eq_one_of_inertia`, `polarization`, `tateEquiv`, `levelPairing`, `levelPoint`, `tatePairing_apply` |
| `SZThm33/ToricOrthogonalityAssembly.lean` | `coisotropic_iff_levelTwo`, `coisotropic_of_toric_rank`, `inertiaFixedSpace` |
| `SZThm33/FiniteInertiaFixed.lean` | `inertiaTateRep`, `inertiaTateRep_apply` |
| `SZThm33/ClosureInertiaTransfer.lean` | `tateEquiv`, `tateEquiv_gal` |
| `SZThm33/TateWeilSpecialization.lean` | `finite_polarization_kernel_veryAmple`, `Relative.genericModelLine`, `polarization`, `tateEquiv`, `levelPoint`, `value` |
| `SZThm33/ValuationGenericFibre.lean` | `Relative.genericModelLine` |
| `SZThm33/PicSpecialization/WeilModelBridge.lean` | `torsionClass`, `value` |
| `SZThm33/TateModelNaturality.lean` | `neronModelComparison`, `neronModelComparison_hom`, `neronModelComparison_generic` |
| `SZThm33/IdentitySpecialFibre.lean` | none by name (imports `IdentityModelPolarization`) |
| `SZThm35/NeronModelSemistability.lean` | `neronModelComparison`, `neronModelComparison_hom`, `neronModelComparison_generic`, for `isIso_neronModelComparison_of_neron` |

Two modules that import the directory only through other modules also name it:
`SZThm33/SemistableCriterionForward.lean` calls `Relative.exists_inertiaFieldModelLine`, and
`SZThm33/SemistableComparisonReverse.lean` uses `neronModelComparison_generic_isIso`. Within
`SZThm33/`, `SZThm35/` and `SZThm33.lean`, `exists_tateWeilForm`, `exists_rationalWeilForm`,
`exists_ambientWeilForm`, `exists_inertiaInvariantWeilForm` and
`coisotropic_iff_unipotentRank_eq_zero` are not referenced by name; the importers use
`exists_ambientWeilForm_of_finite_kernel`, with an explicit class `L`.

## Hypotheses, dependencies and readings

* The directory's sources contain no `sorry` and declare no `axiom`. Their axioms are not
  printed in the directory (no Check file).
* Inputs from outside the directory, each a theorem in a file with no `sorry`:
  `WeilProof.mumfordWeilPairingAC_proof` (`WeilFormula.lean`) and
  `WeilProof.Theta.mumfordWeilAltAC_proof` (`WeilFormulaTheta.lean`) for the finite pairing;
  `ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof` (`MumfordTorsionAlgClosed.lean`)
  for the freeness and rank of `A.T ℓ`;
  `ZInQ.Contrib.CloudR2Poincare.L1.ReducedGlobalNormalizedSeesaw_proof`
  (`ZInQKernel/Contrib/CloudR2Poincare/L1/ReducedGlobalSeesaw.lean`) in
  `map_mul_of_translationInvariant` and `finite_kernel_veryAmple`; and
  `NeronSH.neronBaseChangeStrictHenselization_proof` (`NeronBaseChangeStrictHenselization.lean`)
  for the base change of a Néron model in `exists_inertiaFieldModelLine`.
  `WeilProof.Theta.weilPairingMumford_final` (`WeilFormulaTheta.lean`) takes
  `hsq : MumfordSquareAC` and `h8iv : MumfordMulNPicZeroAC` as hypotheses; `native_square` and
  `native_mul_pullback` are terms of these two types.
* Named hypotheses: `[Fact ℓ.Prime]` and `(ℓ : K) ≠ 0` (or `IsUnit (ℓ : O)`, `IsUnit (ℓ : w)`
  over a valuation); `A.dim = g`; the finite-kernel hypothesis (`hfin`, or `hL` in
  `exists_ambientWeilForm_of_finite_kernel`) in the radical lemmas and the `_of_finite_kernel`
  forms (discharged by `exists_finite_polarization_kernel` in the forms without it);
  `[IsAlgClosure K Ω]`; `hN : N.IsNeronModel` and `hM : M.IsNeronModel`; `[HenselianLocalRing R]`
  with `[IsSepClosed (IsLocalRing.ResidueField R)]` for the projective immersion, and the same on
  `O` for the identity-component line.
* `coisotropic_iff_unipotentRank_eq_zero` takes the dimension formulas `hV`, `hU`, `hT` and
  `hW : W = U ⊓ B.orthogonal U` as hypotheses; it does not prove them for the inertia invariants.
* Readings: `GroupModelO`, `IsNeronModel`, `idCompSet`, `VΩ` and `galVΩ` are defined outside the
  directory (`VΩ`, `galVΩ` and `SilverbergZarhinThm33` in `SZThm33.lean`). The docstring of
  `SilverbergZarhinThm33` gives its reading of Silverberg–Zarhin, Theorem 3.3 (p. 405).
