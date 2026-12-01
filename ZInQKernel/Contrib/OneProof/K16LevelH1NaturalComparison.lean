import ZInQKernel.Contrib.OneProof.K16InertiaH1ComparisonFrobenius
import ZInQKernel.Contrib.OneProof.K16InertiaH1ComparisonNatural
import ZInQKernel.Contrib.OneProof.HochschildSerreTwistedCoefficients

/-!
# Naturality of the inertia `H¹` comparison in the module

For a morphism of short exact sequences `τ : S ⟶ S'` of discrete `D`-modules with injective
middle terms, the comparisons `frobComparisonOfShortExact` of `S` and `S'` intertwine the
post-composition `contH1Map τ₁` on continuous cochains with the functoriality
`subgroupCohMap 1 τ₁` of `H¹(I, −)` (`frobComparisonOfShortExact_naturality`). In particular
`frobComparison I −` is natural in the module (`frobComparison_naturality`): a morphism
`φ : M ⟶ N` extends to the chosen injective presentations (`injHullMap φ`).

Ingredients:
* `plusSingleTriangleMap`: a morphism of short exact sequences gives a morphism of the
  triangles `plusSingleTriangle` in `D⁺(DiscMod D)` (from Mathlib's `singleTriangle.map`, using
  that `Plus.ι` is fully faithful and commutes with the shift);
* `subgroupCohδ_naturality`: naturality of the connecting map `H⁰(I, C) ⟶ H¹(I, M)`, from the
  naturality of the connecting map of a homological functor (`homologySequenceδ_naturality`)
  applied to the image of that morphism under `R(−)^I`;
* `gammaMap_liftMap`: the derived-side map `P → H¹(I, M)` is natural, by the above and the
  naturality of `H⁰(I, −) ≅ (−)^I`; the cochain side is the base tree's `alphaMap_liftMap`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits Pretriangulated DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwistedCoefficients

section TriangleMap

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {S S' : ShortComplex (DiscMod D)} (hS : S.ShortExact) (hS' : S'.ShortExact) (τ : S ⟶ S')

/-- A morphism of short exact sequences induces a morphism of the triangles
`M[0] → J[0] → C[0] → M[0][1]` in `D⁺(DiscMod D)`. -/
def plusSingleTriangleMap : plusSingleTriangle hS ⟶ plusSingleTriangle hS' :=
  Triangle.homMk _ _ ((Plus.singleFunctor _ 0).map τ.τ₁) ((Plus.singleFunctor _ 0).map τ.τ₂)
    ((Plus.singleFunctor _ 0).map τ.τ₃)
    (by
      dsimp [plusSingleTriangle]
      rw [← Functor.map_comp, ← Functor.map_comp, τ.comm₁₂])
    (by
      dsimp [plusSingleTriangle]
      rw [← Functor.map_comp, ← Functor.map_comp, τ.comm₂₃])
    (by
      apply Plus.ι.map_injective
      have h := (ShortComplex.ShortExact.singleTriangle.map hS hS' τ).comm₃
      simp only [plusSingleTriangle, Triangle.mk_mor₃, Functor.map_comp, Functor.map_preimage]
      have e1 := (Plus.ι (C := DiscMod D)).commShiftIso_inv_naturality
        ((Plus.singleFunctor _ 0).map τ.τ₁) (1 : ℤ)
      have h' := reassoc_of% h
      exact (Category.assoc _ _ _).trans ((congrArg (hS.singleδ ≫ ·) e1.symm).trans (h' _)))

variable (I : Subgroup D) [I.Normal]

/-- **Naturality of the connecting map** `H⁰(I, C) ⟶ H¹(I, M)` for a morphism of short exact
sequences. -/
theorem subgroupCohδ_naturality :
    subgroupCohMap (I := I) 0 τ.τ₃ ≫ subgroupCohδ I hS' =
      subgroupCohδ I hS ≫ subgroupCohMap (I := I) 1 τ.τ₁ :=
  (homologyFunctor (DiscMod (D ⧸ I)) 0).homologySequenceδ_naturality
    (Plus.ι.mapTriangle.map ((derivedInvariantsSub I).mapTriangle.map
      (plusSingleTriangleMap hS hS' τ))) 0 1 (by norm_num)

end TriangleMap

section Comparison

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {S S' : ShortComplex (DiscMod D)} (hS : S.ShortExact) (hS' : S'.ShortExact) (τ : S ⟶ S')

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
lemma invHom_liftMap (j : liftSubgroup (S.map (resFunctor I))) :
    invHom I (liftMap ((resFunctor I).mapShortComplex.map τ) j) =
      ((invariantsFunctor I).map τ.τ₃).hom.hom.hom (invHom I j) := by
  apply Subtype.ext
  exact congrArg (fun φ : S.X₂ ⟶ S'.X₃ => φ.hom.hom.hom (liftVal j)) τ.comm₂₃

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
/-- Naturality of the derived-side map `P → H¹(I, M)`. -/
lemma gammaMap_liftMap (j : liftSubgroup (S.map (resFunctor I))) :
    gammaMap I hS' (liftMap ((resFunctor I).mapShortComplex.map τ) j) =
      (subgroupCohMap (I := I) 1 τ.τ₁).hom.hom.hom (gammaMap I hS j) := by
  have hz : (subgroupCohZeroIso I S.X₃).inv ≫ subgroupCohMap (I := I) 0 τ.τ₃ =
      (invariantsFunctor I).map τ.τ₃ ≫ (subgroupCohZeroIso I S'.X₃).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% (subgroupCohZeroIso_hom_naturality (I := I) τ.τ₃),
      Iso.hom_inv_id, Category.comp_id]
  have key : (invariantsFunctor I).map τ.τ₃ ≫ (subgroupCohZeroIso I S'.X₃).inv ≫
      subgroupCohδ I hS' =
      (subgroupCohZeroIso I S.X₃).inv ≫ subgroupCohδ I hS ≫ subgroupCohMap (I := I) 1 τ.τ₁ := by
    rw [← reassoc_of% hz, subgroupCohδ_naturality]
  rw [gammaMap_apply, gammaMap_apply, invHom_liftMap]
  exact congrArg (fun φ => φ.hom.hom.hom (invHom I j)) key

variable [Injective S.X₂] [Injective S'.X₂]

/-- **Naturality of the comparison** for a morphism of short exact sequences with injective
middle terms. -/
theorem frobComparisonOfShortExact_naturality (x : contH1 I S.X₁.obj.V) :
    frobComparisonOfShortExact I hS' (contH1Map ((resFunctor I).map τ.τ₁).hom x) =
      (subgroupCohMap (I := I) 1 τ.τ₁).hom.hom.hom (frobComparisonOfShortExact I hS x) := by
  obtain ⟨j, rfl⟩ := alphaMap_surjective (S.map (resFunctor I)) (res_shortExact I hS) x
  have h1 := alphaMap_liftMap (res_shortExact I hS) (res_shortExact I hS')
    ((resFunctor I).mapShortComplex.map τ) j
  have h2 := frobComparisonOfShortExact_alphaMap I hS'
    (liftMap ((resFunctor I).mapShortComplex.map τ) j)
  rw [h1, gammaMap_liftMap] at h2
  rw [frobComparisonOfShortExact_alphaMap]
  exact h2

end Comparison

section Main

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]

/-- **N1. Naturality of `frobComparison` in the module**: for `φ : M ⟶ N` in `DiscMod D`,
`frobComparison I N ∘ contH1Map φ = H¹(I, φ) ∘ frobComparison I M`. -/
theorem frobComparison_naturality {M N : DiscMod D} (φ : M ⟶ N) (x : contH1 I M.obj.V) :
    frobComparison I N (contH1Map ((resFunctor I).map φ).hom x) =
      ((subgroupCohFunctor I 1).map φ).hom.hom.hom (frobComparison I M x) :=
  frobComparisonOfShortExact_naturality I (injHullShortComplex_shortExact M)
    (injHullShortComplex_shortExact N) (injHullMap φ) x

/-- **N1 on cocycles**: the class of `σ ↦ φ (f σ)` corresponds to `H¹(I, φ)` of the class
of `f`. -/
theorem frobComparison_mk_naturality {M N : DiscMod D} (φ : M ⟶ N)
    (f : contCocycles1 I M.obj.V) :
    frobComparison I N (QuotientAddGroup.mk (contCocycles1Map ((resFunctor I).map φ).hom f)) =
      ((subgroupCohFunctor I 1).map φ).hom.hom.hom (frobComparison I M (QuotientAddGroup.mk f)) :=
  frobComparison_naturality I φ (QuotientAddGroup.mk f)

end Main

end ZInQ.Contrib.K16LocalCone
