module

public import ZInQKernel.Contrib.OneProof.KatoEtaleLocalSquare

/-! Restriction of derived sections is an isomorphism when the sheaf-level
restriction is an isomorphism and the inverse image preserves injectives; in
particular restriction along the identity is an isomorphism. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Abstract

variable {T Y : Scheme.{u}} (g : T ⟶ Y)

/-- The complex-level comparison inducing derived restriction is the sheaf-level
restriction followed by the composed derived units. -/
theorem etaleDerivedPullbackSectionsUnit_eq :
    etaleDerivedPullbackSectionsUnit g =
      whiskerRight (NatTrans.mapCochainComplexPlus (etaleGammaPullback g)) DerivedCategory.Plus.Q ≫
        derivedCompositionUnit (etaleInverseImage g) (etaleGamma T) := by
  ext K
  simp [etaleDerivedPullbackSectionsUnit, derivedCompositionUnit]

/-- Derived restriction is an isomorphism once sheaf-level restriction is an
isomorphism and the inverse image preserves injectives. -/
theorem etaleDerivedPullbackSections_isIso
    (hg : ∀ I : EtaleAb Y, Injective I → Injective ((etaleInverseImage g).obj I))
    [IsIso (etaleGammaPullback g)] : IsIso (etaleDerivedPullbackSections g) := by
  have := derivedCompositionUnit_isRightDerived (etaleInverseImage g) (etaleGamma T) hg
  let ec : (etaleGamma Y).mapCochainComplexPlus ≅
      (etaleInverseImage g ⋙ etaleGamma T).mapCochainComplexPlus :=
    { hom := NatTrans.mapCochainComplexPlus (etaleGammaPullback g)
      inv := NatTrans.mapCochainComplexPlus (inv (etaleGammaPullback g))
      hom_inv_id := by rw [← NatTrans.mapCochainComplexPlus_comp, IsIso.hom_inv_id,
        NatTrans.mapCochainComplexPlus_id]
      inv_hom_id := by rw [← NatTrans.mapCochainComplexPlus_comp, IsIso.inv_hom_id,
        NatTrans.mapCochainComplexPlus_id] }
  let N := Functor.rightDerivedNatIso (etaleGamma Y).rightDerivedFunctorPlus
    ((etaleInverseImage g).rightDerivedFunctorPlus ⋙ (etaleGamma T).rightDerivedFunctorPlus)
    (etaleGamma Y).rightDerivedFunctorPlusUnit
    (derivedCompositionUnit (etaleInverseImage g) (etaleGamma T))
    (CochainComplex.Plus.quasiIso (EtaleAb Y)) (isoWhiskerRight ec DerivedCategory.Plus.Q)
  have h : etaleDerivedPullbackSections g = N.hom := by
    apply Functor.rightDerived_ext _ (etaleGamma Y).rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso (EtaleAb Y))
    refine NatTrans.ext (funext fun K => ?_)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
    rw [etaleDerivedPullbackSections_fac, etaleDerivedPullbackSectionsUnit_eq]
    simp only [N, Functor.rightDerivedNatIso_hom, Functor.rightDerivedNatTrans_app]
    rfl
  rw [h]
  infer_instance

end Abstract

section Identity

variable (X : Scheme.{u})

/-- Base change along the identity is the identity, up to the first projection. -/
def etaleBaseChangeId : etaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  NatIso.ofComponents
    (fun A => MorphismProperty.Over.isoMk
      { hom := pullback.fst A.hom (𝟙 X)
        inv := pullback.lift (𝟙 _) A.hom (by simp)
        hom_inv_id := by
          dsimp only [etaleBaseChange, MorphismProperty.Over.pullback, MorphismProperty.Over.mk]
          apply pullback.hom_ext
          · simp
          · simp [pullback.condition]
        inv_hom_id := by
          dsimp only [etaleBaseChange, MorphismProperty.Over.pullback, MorphismProperty.Over.mk]
          simp }
      (by
        dsimp only [etaleBaseChange, MorphismProperty.Over.pullback, MorphismProperty.Over.mk]
        simp [pullback.condition]))
    (fun {A B} φ => by
      apply MorphismProperty.Over.Hom.ext
      erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
      change pullback.lift (pullback.fst A.hom (𝟙 X) ≫ φ.left) (pullback.snd A.hom (𝟙 X)) _ ≫
        pullback.fst B.hom (𝟙 X) = pullback.fst A.hom (𝟙 X) ≫ φ.left
      exact pullback.lift_fst _ _ _)

/-- Direct image along the identity is the identity. -/
def etaleDirectImageId : etaleDirectImage (𝟙 X) AddCommGrpCat.{u} ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (etaleBaseChangeId X) _ _

instance etaleDirectImageId_isEquivalence :
    (etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).IsEquivalence :=
  Functor.isEquivalence_of_iso (etaleDirectImageId X).symm

instance etaleInverseImageId_isEquivalence : (etaleInverseImage (𝟙 X)).IsEquivalence :=
  (etaleInverseImageAdjunction (𝟙 X)).isEquivalence_left_of_isEquivalence_right

theorem etaleInverseImageId_injective (I : EtaleAb X) (hI : Injective I) :
    Injective ((etaleInverseImage (𝟙 X)).obj I) :=
  (Equivalence.map_injective_iff (etaleInverseImage (𝟙 X)).asEquivalence I).mpr hI

instance etaleGammaPullbackId_isIso : IsIso (etaleGammaPullback (𝟙 X)) := by
  unfold etaleGammaPullback
  infer_instance

/-- Restriction of derived sections along the identity is an isomorphism. -/
instance etaleDerivedPullbackSectionsId_isIso : IsIso (etaleDerivedPullbackSections (𝟙 X)) :=
  etaleDerivedPullbackSections_isIso (𝟙 X) (etaleInverseImageId_injective X)

end Identity

section Excision

variable {Z T Y : Scheme.{u}} (i : Z ⟶ Y) (t : T ⟶ Y) (i' : Z ⟶ T) (hsq : i' ≫ t = 𝟙 Z ≫ i)

/-- Excision along a section over a closed subscheme: if `i'` is a section of `t`
over `i` (so `i' ≫ t = i`) and derived base change around the square
`(i', t, i, 𝟙)` is an isomorphism at `G`, then restriction of derived sections
along `t` is an isomorphism at `Ri_* G`. -/
theorem etaleDerivedPullbackSections_directImage_isIso (G : DerivedCategory.Plus (EtaleAb Z))
    [IsIso ((etaleDerivedBaseChange i t i' (𝟙 Z) hsq).app G)] :
    IsIso ((etaleDerivedPullbackSections t).app
      ((etaleDirectImage i AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj G)) := by
  have h := etaleLerayRestriction_app i t i' (𝟙 Z) hsq G
  have hτ : IsIso ((etaleDerivedPullbackSections (𝟙 Z)).app G) := inferInstance
  rw [← h] at hτ
  have h₁ : IsIso ((etaleDerivedPullbackSections t).app
      ((etaleDirectImage i AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj G) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map ((etaleDerivedBaseChange i t i' (𝟙 Z) hsq).app G) ≫
      (etaleLeray i').hom.app ((etaleInverseImage (𝟙 Z)).rightDerivedFunctorPlus.obj G)) :=
    IsIso.of_isIso_comp_left ((etaleLeray i).inv.app G) _
  exact IsIso.of_isIso_comp_right _
    ((etaleGamma T).rightDerivedFunctorPlus.map ((etaleDerivedBaseChange i t i' (𝟙 Z) hsq).app G) ≫
      (etaleLeray i').hom.app ((etaleInverseImage (𝟙 Z)).rightDerivedFunctorPlus.obj G))

end Excision

end ZInQ.Manuscript.RC.KatoSupport
