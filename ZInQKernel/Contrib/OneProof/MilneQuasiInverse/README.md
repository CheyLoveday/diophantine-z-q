# MilneQuasiInverse: a quasi-inverse of an isogeny of abelian varieties over any field

This directory proves `AvSplit.MilneIsogenyQuasiInverse` (`ZInQKernel/OneProof/H/TailQ.lean`,
the published-form leaf of row H-54, after Milne's Remark 8.4 in Cornell–Silverman, a number the
docstring marks unverified): for every field `K`, abelian varieties `A B : PkgI3.AbVar K` and
`f : PkgI3.AbVar.Hom A B` with `PkgI3.AbVar.IsIsogenyMor f.hom` (`f.hom.left` finite and
surjective), there are `d > 0` and `g : Hom B A` with `f.hom ≫ g.hom = [d]_A` and
`g.hom ≫ f.hom = [d]_B`, as equalities of morphisms in `Over (Spec K)`. Here `[d]_A` is
`((d : ℤ) : PkgI3.AbVar.End A).hom`, the `d`-fold sum of the identity. The export is
`ZInQ.Contrib.MilneQuasiInverse.milneIsogenyQuasiInverse_proof`. The entry module
`ZInQKernel/Contrib/OneProof/MilneIsogenyQuasiInverse.lean` imports `OneProof.H.TailQ` and
`Main.lean`, and the chain module `ZInQKernel/OneProof/H/TailZ44.lean` imports that entry and
fills the field `milneIsogenyQuasiInverse` of `HDec.HSyn.OpenAddedLeaves17` with the export in
`openAddedLeaves17_of_OpenAddedLeaves18`.

The proof descends `[n]_A` along `f`: the scheme-theoretic kernel of `f` is a finite commutative
group scheme, so some `n > 0` kills all its points; `f.hom.left` is flat, surjective and
quasi-compact, hence an fpqc effective epimorphism; and `(𝟙 A.X) ^ n`, which kills the kernel,
factors through `f`.

## Main results

Names are in the namespace `ZInQ.Contrib.MilneQuasiInverse` unless written in full or marked
as vendored.

* `milneIsogenyQuasiInverse_proof` (`Main.lean`): `AvSplit.MilneIsogenyQuasiInverse`, with no
  hypothesis besides those of the statement (any field, `IsIsogenyMor f.hom`). The reverse map
  is `PkgI3.AbVar.Hom.mk' r` for the descended `r`, and `(𝟙 _) ^ n = [n]` by
  `AvSplit.comp_natCast_hom'`.
* `isogeny_kernel_annihilator` (`Main.lean`): for `f` with `IsIsogenyMor f.hom`, some `n > 0`
  satisfies `x ^ n = 1` for every `T` over `Spec K` and every `x : T ⟶ A.X` with
  `x ≫ f.hom = 1`.
* `finite_surjective_abVarHom_flat` (`Flatness.lean`): `IsIsogenyMor f.hom` implies
  `Flat f.hom.left`. The route: `isPullback_shear` identifies the kernel pair of `f.hom` with
  `A ×_K ker f` through `(a, a') ↦ (a, a⁻¹a')`, so `kernelPair_fst_flat_finite_finrank` gives a
  first projection that is finite, flat and of constant rank; `flat_of_kernelPair` says a finite
  surjective `φ : X ⟶ Y` with `Y` reduced and such a kernel-pair projection is flat; `B.X.left`
  is reduced because it is geometrically integral over `K`.
* `RingFlatness.flat_of_finrank_fiber` (`RingFlatness.lean`): a finite module over a reduced
  ring whose fibre `κ(p) ⊗[R] M` has the same dimension `n` at every prime `p` is flat.
  `RingFlatness.flat_of_rankAtStalk_tensor_self`: if `S` is a finite `R`-algebra, `R` is
  reduced, `Spec S → Spec R` is surjective and `S ⊗[R] S` is flat over `S` (left factor) of
  constant rank, then `S` is flat over `R`. `flat_of_kernelPair` reduces to this statement on
  affine charts.
* `finiteGroup_exists_annihilator` (`GroupAnnihilator.lean`): for a field `K` and
  `G : Grp (Over (Spec K))` commutative with `G.X.hom` finite, some `n > 0` satisfies
  `x ^ n = 1` for every `T` over `Spec K` and every `x : T ⟶ G.X`, infinitesimal `T` included.
  The vendored proof takes `n` to be the `K`-dimension of the coordinate Hopf algebra of `G`
  (vendored `finite_commutative_hopfPresentation`, `affineGroup_power_card`,
  `groupLike_pow_card`).
* `Kernel.kernelGrp f` (`Kernel.lean`): `pullback f η[B]` as a bundled group object,
  commutative when `A` is (`Kernel.kernelGrp_isCommMonObj`) and finite over the base when
  `f.left` is (`Kernel.kernelGrp_isFinite`). `Kernel.pow_eq_one_of_kernelGrp`: if `n` kills
  every test point of `kernelGrp f`, then `x ^ n = 1` for every test point `x` of `A` with
  `x ≫ f = 1`, through the kernel point bijection `Kernel.kernelPointsEquiv`.
* `Descent.FppfPowerComplement.Construction.exists_fppf_power_complement` (`Descent.lean`):
  for group objects `A B` over a scheme `S` with `A` commutative, a monoid morphism
  `f : A ⟶ B` with `f.left` flat, surjective and quasi-compact, and `n` with `x ^ n = 1` for
  every test point `x` of `A` with `x ≫ f = 1`, there is a monoid morphism `r : B ⟶ A` with
  `f ≫ r = (𝟙 A) ^ n` and `r ≫ f = (𝟙 B) ^ n`. It uses
  `Descent.GroupDescent.Construction.effectiveEpi_over_of_fpqc` and
  `Descent.GroupDescent.Construction.effectiveEpi_tensor_over_of_fpqc` for the effective
  epimorphisms, and
  `Descent.GroupKernelPowerDescent.Construction.exists_groupKernel_power_complement`, which
  applies `Descent.GroupKernelPowerDescent.Construction.groupHom_descends_of_kernel` to
  `(𝟙 A) ^ n`.

## Files

Vendor paths drop the prefix `Vendor/OAI/AlgebraicGeometry/`. The vendored files are ports of
openai/math at commit `4eaee87548250b2682affda7d05d947c05554bae` (Apache-2.0, `LICENSE`), in
the root namespace `MilneQuasiInverse.Vendor.OAI`; `NOTICE.md` records each upstream path and
hash and every adaptation. `Kernel.lean` and `Descent.lean` are ports from the same commit,
with namespaces moved under `ZInQ.Contrib.MilneQuasiInverse`; `Kernel.lean` appends a marked
section of added declarations. `RingFlatness.lean`, `Flatness.lean` and `Main.lean` are
written for this repository.

| File | Imports inside the tree | Content |
|---|---|---|
| `Main.lean` | `OneProof.H.TailQ`, `Kernel`, `Descent`, `GroupAnnihilator`, `Flatness` | `isogeny_kernel_annihilator`, `milneIsogenyQuasiInverse_proof` |
| `Kernel.lean` | none (Mathlib only) | the kernel `pullback f η[B]`, `kernelPointsEquiv`, `kernelGroup`; added: `kernelGrp`, `kernelGrp_isCommMonObj`, `kernelPointsEquiv_symm_comp`, `pow_eq_one_of_kernelGrp`, `kernelGrp_isFinite` |
| `Descent.lean` | none (Mathlib only) | four openai/math files, two whole and two cut: `over_existsUnique_desc_of_effectiveEpi`, `effectiveEpi_over_of_fpqc`, `effectiveEpi_tensor_over_of_fpqc`, `groupHom_descends_of_kernel`, `exists_groupKernel_power_complement`, `exists_fppf_power_complement` |
| `GroupAnnihilator.lean` | vendor `FormalGeometry/Completion/Finite/GroupAnnihilator` | wrapper `finiteGroup_exists_annihilator` |
| `RingFlatness.lean` | none (Mathlib only) | `finrank_tensor_eq_finrank_fiber`, `free_of_isLocalRing_of_finrank_fiber`, `flat_of_finrank_fiber`, `flat_of_rankAtStalk_tensor_self` |
| `Flatness.lean` | `HDecomp.Objects`, `RingFlatness` | `flat_of_kernelPair`, `shearMap`, `isPullback_shear`, `kernelPair_fst_flat_finite_finrank`, `finite_surjective_abVarHom_flat` |
| `AbelianScheme/CartierDuality/DualAlgebra.lean` | none (Mathlib only) | `DualCoordinate R M`, the convolution dual of a finite projective module, with its Hopf structure when `M` is a Hopf algebra, `dualCoordinateBidualBialgEquiv`, base change, `affineDualPointsEquivCharacters` |
| `AbelianScheme/CartierDuality/Characters.lean` | `DualAlgebra` | `groupLikeEquivSchemeCharacters`, `affineSchemePointsEquivAlgHom` |
| `AbelianScheme/CartierDuality/Naturality.lean` | `DualAlgebra` | `changeRingGroupLike`, `universalAffineCharacter`, `affineCharacterFunctor_corepresentable` |
| `AbelianScheme/CartierDuality/CharacterGroups.lean` | `Characters`, `Naturality` | `affineDualPointsMulEquivCharacters`: points of the Cartier dual as a group of characters |
| `AbelianScheme/CartierDuality/NormCharactersEq.lean` | none (Mathlib only) | `scalar_pow_card_eq_one`, the norm argument |
| `AbelianScheme/CartierDuality/HopfShear.lean` | `NormCharactersEq` | `shearEquiv`; `groupLike_pow_card`: the rank kills every group-like element |
| `AbelianScheme/CartierDuality/RankAnnihilation.lean` | `HopfShear`, `CharacterGroups` | `point_pow_card`, `affineGroup_power_card` |
| `Picard/Homomorphisms/FiniteHopfPresentation.lean` | none (Mathlib only) | `finite_commutative_hopfPresentation` |
| `FormalGeometry/Completion/Finite/GroupAnnihilator.lean` | `RankAnnihilation`, `FiniteHopfPresentation` | `group_power_of_iso`, `finiteGroup_exists_annihilator` with `n` the coordinate rank |

## What the results assume and leave open

The directory's sources contain no `sorry` and declare no `axiom`, and
`milneIsogenyQuasiInverse_proof` takes no hypothesis besides those of
`AvSplit.MilneIsogenyQuasiInverse`; it adds no leaf. The compile record at the end of
`NOTICE.md` gives `#print axioms` for it as `[propext, Classical.choice, Quot.sound]`. That
record states that it supersedes the line "elaboration at the target pins has not been run" in
the banners of the vendored `FiniteHopfPresentation.lean` and `GroupAnnihilator.lean`; the
"source-only, uncompiled" status at the top of `NOTICE.md` was written before it. The research
note `docs/research/milne-compile.md` reports the compilation, the two compatibility fixes (in
`Flatness.lean` and `Main.lean`, no statement changed) and the discharge check.

What remains is the reading of the leaf itself, stated in the docstring of
`AvSplit.MilneIsogenyQuasiInverse`: Milne's degree `n` is weakened to some `d ≥ 1`, the
conclusion that `g` is an isogeny is dropped, and "isogeny" is read as finite and surjective,
which implies Milne's "surjective with finite kernel". The source locators there are marked
unverified. The exponent the proof produces is the `K`-dimension of the kernel's coordinate
ring; the Lean statement does not identify it with `deg f`.

Modules outside the directory, all under `ZInQKernel/Contrib/OneProof/`, also use its parts:
`Main` (`AVSplitMorphisms.lean`, `C8Poincare.lean`, `GRUniformQuasiInverse.lean`), `Descent`
(`AbVarQuotientFinite.lean`, `ChevalleyFree.lean`, `RC/HCMV21/GeometricKernel.lean`,
`ShimuraQuotientGeometry.lean`), `Flatness` (`DegHomogPolyFLT.lean`,
`ShimuraQuotientGeometry.lean`) and `Kernel` (`FaltingsDVR/FaltingsFiniteKernel.lean`,
`FaltingsDVR/FaltingsImagePoints.lean`, `FaltingsDVR/FaltingsTorusKernel.lean`,
`FaltingsDict2Torus.lean`, `RC/HCMV21/GeometricKernel.lean`, `ShimuraQuotientGeometry.lean`).
