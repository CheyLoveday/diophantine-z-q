import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisDecomp
import ZInQKernel.Contrib.OneProof.KatoEtaleTraceProps

/-! # The trace of a Galois cover is the augmentation

For a finite étale Galois cover `π : U' ⟶ U` with group `Γ` (`EtaleGaloisCover`), the
decomposition `π^{-1} π_* π^{-1} F ≅ ⨁_{γ ∈ Γ} π^{-1} F` (`etaleGalDecompApp`) identifies
`π^{-1}` of the trace `π_* π^{-1} F ⟶ F` with the sum map (augmentation)
`⨁_{γ ∈ Γ} π^{-1} F ⟶ π^{-1} F` (`etaleGalTrace_augmentation`). The trace is invariant under
the `Γ`-action on `π_* π^{-1} F` (`etaleGalTrace_invariant`), so corestriction factors through
`Γ`-coinvariants (`etaleGalCor_invariant`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance etaleGalTrHasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

section Augmentation

variable {U' U : Scheme.{u}} {π : U' ⟶ U} [Etale π] [IsSeparated π] {Γ : Type} [Group Γ]
  [Finite Γ] (C : EtaleGaloisCover π Γ)

omit [IsSeparated π] in
/-- The sheet identifications of the decomposition agree with those of the split trace. -/
theorem etaleGalTr_sheet (γ : Γ) (F : EtaleAb U) :
    (etaleOrdinaryRestriction (etaleGalSection C γ) AddCommGrpCat.{u}).map
        (etaleTrSquareRestrictionIso π π (pullback.snd π π) (pullback.fst π π)
          (etaleGal_isPullback π) F).hom ≫
      (etaleTrSectionIso (pullback.fst π π) (etaleGalSection C) (etaleGalSection_fst C) γ
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom =
      (etaleGalSheetIso C γ).hom.app F := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext x
  rw [etaleGalSheetIso_hom_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, etaleGalRestriction_map_app]
  have e1 := etaleTrSquareRestrictionIso_hom_apply π π (pullback.snd π π) (pullback.fst π π)
    (etaleGal_isPullback π) F ((etalePostcompose (etaleGalSection C γ)).obj V) x
  have e2 := fun y => etaleTrRestrictionCompIso_hom_apply (etaleGalSection C γ) (pullback.fst π π)
    ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) V y
  have e3 := fun y => etaleTrRestrictionId_hom_apply (etaleGalSection C γ ≫ pullback.fst π π)
    (etaleGalSection_fst C γ) ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) V y
  erw [e1]
  change ((etaleTrRestrictionId (etaleGalSection C γ ≫ pullback.fst π π)
      (etaleGalSection_fst C γ)).hom.app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.app
        (op V) ((etaleTrRestrictionCompIso (etaleGalSection C γ) (pullback.fst π π)
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.hom.app (op V) _) = _
  erw [e2, e3]
  rw [etaleGalRestriction_obj_map, etaleGalRestriction_obj_map]
  erw [etaleTr_map_map, etaleTr_map_map]
  exact congrArg (fun m => F.obj.map (Quiver.Hom.op m) x)
    (MorphismProperty.Over.Hom.ext (by
      simp only [etaleTrCompHom, etaleTrIdHom, etaleTrSquareIso, etaleGalSheetHom]
      change 𝟙 V.left ≫ 𝟙 V.left ≫ 𝟙 V.left = 𝟙 V.left
      rw [Category.id_comp, Category.id_comp]))

/-- **The trace is the augmentation.** Under `π^{-1} π_* π^{-1} F ≅ ⨁_{γ ∈ Γ} π^{-1} F`,
`π^{-1}` of the trace `π_* π^{-1} F ⟶ F` is the sum map. -/
theorem etaleGalTrace_augmentation (h : IsIso (etaleR1ShriekToStar π))
    [IsSeparated (pullback.fst π π)] (hfst : IsIso (etaleR1ShriekToStar (pullback.fst π π)))
    (F : EtaleAb U) :
    (etaleGalDecompApp C F).hom ≫
        biproduct.desc (fun _ : Γ => 𝟙 ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) =
      (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map ((etaleR1Trace π h).app F) := by
  have hT1 := etaleTrTrace_baseChange π π (pullback.snd π π) (pullback.fst π π)
    (etaleGal_isPullback π) h hfst F
  have hT2 := etaleTrTrace_split_comp (pullback.fst π π) (etaleGalSection C)
    (etaleGalSection_fst C) hfst (etaleGalSection_cover C) (etaleGalSection_disjoint C)
    ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)
  have hN := etaleR1Comparison_naturality (pullback.fst π π) (etaleGalSection C)
    (etaleGalSection_fst C) (etaleTrSquareRestrictionIso π π (pullback.snd π π)
      (pullback.fst π π) (etaleGal_isPullback π) F).hom
  rw [← hT1, hT2, reassoc_of% hN, etaleGalDecompApp_hom]
  simp only [Category.assoc, biproduct.map_desc, Category.comp_id]
  congr 3
  funext γ
  exact (etaleGalTr_sheet C γ F).symm

/-- A permutation of the summands followed by the sum map is the sum map. -/
theorem etaleGalPerm_desc {X : Scheme.{u}} (H : EtaleAb X) (δ : Γ) :
    etaleGalPerm H δ ≫ biproduct.desc (fun _ : Γ => 𝟙 H) = biproduct.desc (fun _ : Γ => 𝟙 H) := by
  let etaleGalTrFintype : Fintype Γ := Fintype.ofFinite Γ
  rw [etaleGalPerm, biproduct.lift_desc]
  apply biproduct.hom_ext'
  intro ε
  rw [Preadditive.comp_sum, biproduct.ι_desc]
  simp only [Category.comp_id]
  rw [Finset.sum_eq_single (δ⁻¹ * ε)]
  · rw [mul_inv_cancel_left, biproduct.ι_π_self]
  · intro b _ hb
    rw [biproduct.ι_π_ne]
    intro he
    exact hb (by rw [he, inv_mul_cancel_left])
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- **The trace is `Γ`-invariant**: `tr ∘ γ = tr` on `π_* π^{-1} F`. -/
theorem etaleGalTrace_invariant [Surjective π] (h : IsIso (etaleR1ShriekToStar π))
    [IsSeparated (pullback.fst π π)] (hfst : IsIso (etaleR1ShriekToStar (pullback.fst π π)))
    (γ : Γ) (F : EtaleAb U) :
    etaleGalSheafAct C γ F ≫ (etaleR1Trace π h).app F = (etaleR1Trace π h).app F := by
  apply etaleGal_restriction_faithful π
  have he := etaleGalDecomp_equivariant C γ F
  rw [Iso.inv_comp_eq] at he
  have he' : (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map (etaleGalSheafAct C γ F) =
      (etaleGalDecompApp C F).hom ≫ etaleGalPerm _ γ ≫ (etaleGalDecompApp C F).inv := by
    rw [← reassoc_of% he, Iso.hom_inv_id, Category.comp_id]
  rw [Functor.map_comp, he', ← etaleGalTrace_augmentation C h hfst F, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg ((etaleGalDecompApp C F).hom ≫ ·) (etaleGalPerm_desc _ γ)

/-- **Corestriction factors through `Γ`-coinvariants.** On derived sections, the action of
`γ` on `RΓ(U, π_* π^{-1} F)` followed by the trace is the trace. -/
theorem etaleGalCor_invariant [Surjective π] (h : IsIso (etaleR1ShriekToStar π))
    [IsSeparated (pullback.fst π π)] (hfst : IsIso (etaleR1ShriekToStar (pullback.fst π π)))
    (γ : Γ) (F : EtaleAb U) :
    (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U (etaleGalSheafAct C γ F))) ≫
      (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U ((etaleR1Trace π h).app F))) =
      (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U ((etaleR1Trace π h).app F))) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← etaleSheafInDegreeZeroMap_comp,
    etaleGalTrace_invariant C h hfst γ F]

end Augmentation

end ZInQ.Manuscript.RC.KatoSupport
