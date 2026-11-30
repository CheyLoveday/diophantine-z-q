module

public import ZInQKernel.Contrib.OneProof.KatoEtaleLerayBaseChange

/-! Unit factorizations of the derived-composition and Leray isomorphisms. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section DerivedComposition

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [Abelian A] [Abelian B] [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B]
  (J : A ⥤ B) (P : B ⥤ C) [J.Additive] [P.Additive]

theorem derivedCompUnit_eq : derivedCompUnit J P = derivedCompositionUnit J P := rfl

theorem rightDerivedPlusCompIsoOfInjective_eq (hJ : ∀ I : A, Injective I → Injective (J.obj I)) :
    rightDerivedPlusCompIsoOfInjective J P hJ = derivedCompositionIso J P hJ := rfl

theorem derivedCompositionIso_inv_fac (hJ : ∀ I : A, Injective I → Injective (J.obj I))
    (K : CochainComplex.Plus A) :
    (derivedCompositionUnit J P).app K ≫
      (derivedCompositionIso J P hJ).inv.app (DerivedCategory.Plus.Q.obj K) =
      (J ⋙ P).rightDerivedFunctorPlusUnit.app K := by
  rw [← derivedCompositionIso_fac J P hJ K, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

end DerivedComposition

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

theorem etaleDerivedDirectImageGammaIso_eq {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    etaleDerivedDirectImageGammaIso j = etaleDerivedDirectImageGammaIsoGeneral j := rfl

/-- Unit factorization of the inverse Leray isomorphism. -/
theorem etaleLeray_inv_fac {X Y : Scheme.{u}} (f : X ⟶ Y) (K : CochainComplex.Plus (EtaleAb X)) :
    (etaleGamma X).rightDerivedFunctorPlusUnit.app K ≫
      (etaleDerivedDirectImageGammaIsoGeneral f).inv.app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus
        (etaleDirectImageGammaIso f).inv).app K) ≫
      (derivedCompositionUnit (etaleDirectImage f AddCommGrpCat.{u}) (etaleGamma Y)).app K := by
  rw [← derivedCompositionIso_fac (etaleDirectImage f AddCommGrpCat.{u}) (etaleGamma Y)
    (etaleDirectImage_injective f) K]
  dsimp only [etaleDerivedDirectImageGammaIsoGeneral]
  erw [Iso.trans_inv, NatTrans.comp_app, Iso.symm_inv, Functor.rightDerivedNatIso_inv,
    ← Category.assoc, Functor.rightDerivedNatTrans_app, Category.assoc]
  rfl

/-- Unit factorization of the Leray isomorphism. -/
theorem etaleLeray_hom_fac {X Y : Scheme.{u}} (f : X ⟶ Y) (K : CochainComplex.Plus (EtaleAb X)) :
    (derivedCompositionUnit (etaleDirectImage f AddCommGrpCat.{u}) (etaleGamma Y)).app K ≫
      (etaleDerivedDirectImageGammaIsoGeneral f).hom.app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus
        (etaleDirectImageGammaIso f).hom).app K) ≫
      (etaleGamma X).rightDerivedFunctorPlusUnit.app K := by
  dsimp only [etaleDerivedDirectImageGammaIsoGeneral]
  erw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.rightDerivedNatIso_hom,
    rightDerivedPlusCompIsoOfInjective_eq, reassoc_of% (derivedCompositionIso_inv_fac
      (etaleDirectImage f AddCommGrpCat.{u}) (etaleGamma Y) (etaleDirectImage_injective f) K),
    Functor.rightDerivedNatTrans_app]
  rfl

/-- The Leray isomorphism, stated with the underived functors. -/
def etaleLeray {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
        (etaleGamma Y).rightDerivedFunctorPlus ≅ (etaleGamma X).rightDerivedFunctorPlus :=
  etaleDerivedDirectImageGammaIsoGeneral f

theorem etaleLeray_inv_fac' {X Y : Scheme.{u}} (f : X ⟶ Y) (K : CochainComplex.Plus (EtaleAb X)) :
    (etaleGamma X).rightDerivedFunctorPlusUnit.app K ≫
      (etaleLeray f).inv.app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus
        (etaleDirectImageGammaIso f).inv).app K) ≫
      (derivedCompositionUnit (etaleDirectImage f AddCommGrpCat.{u}) (etaleGamma Y)).app K :=
  etaleLeray_inv_fac f K

theorem etaleLeray_hom_fac' {X Y : Scheme.{u}} (f : X ⟶ Y) (K : CochainComplex.Plus (EtaleAb X)) :
    (derivedCompositionUnit (etaleDirectImage f AddCommGrpCat.{u}) (etaleGamma Y)).app K ≫
      (etaleLeray f).hom.app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus
        (etaleDirectImageGammaIso f).hom).app K) ≫
      (etaleGamma X).rightDerivedFunctorPlusUnit.app K :=
  etaleLeray_hom_fac f K

section CompIsoComponents

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [Abelian A] [Abelian B] [Abelian C] (J : A ⥤ B) (P : B ⥤ C) [J.Additive] [P.Additive]

@[simp] theorem etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f (K : CochainComplex.Plus A) (n : ℤ) :
    ((etaleRestrictionMapCochainComplexPlusCompIso J P).hom.app K).hom.f n = 𝟙 _ := rfl

@[simp] theorem etaleRestrictionMapCochainComplexPlusCompIso_inv_app_hom_f (K : CochainComplex.Plus A) (n : ℤ) :
    ((etaleRestrictionMapCochainComplexPlusCompIso J P).inv.app K).hom.f n = 𝟙 _ := rfl

end CompIsoComponents

section Square

variable {TU U T Y : Scheme.{u}} (j : U ⟶ Y) (t : T ⟶ Y) (jT : TU ⟶ T) (tU : TU ⟶ U)
  (hsq : jT ≫ t = tU ≫ j)

/-- The first square of base change, with the comparison of `t^*` moved to the left. -/
theorem etaleDerivedBaseChange_square' (K : CochainComplex.Plus (EtaleAb U)) :
    (etaleInverseImage t).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      (etaleInverseImage t).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) ≫
      (etaleDerivedBaseChange j t jT tU hsq).app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map
        ((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage j AddCommGrpCat.{u})
            (etaleInverseImage t)).hom.app K ≫
          (NatTrans.mapCochainComplexPlus (etaleBaseChangeMap j t jT tU hsq)).app K ≫
          (etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage tU)
            (etaleDirectImage jT AddCommGrpCat.{u})).inv.app K) ≫
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleInverseImage tU).mapCochainComplexPlus.obj K) ≫
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app K) := by
  have h := etaleDerivedBaseChange_square j t jT tU hsq K
  rw [← cancel_mono ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
    (inv ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app K)))]
  simp only [Category.assoc]
  rw [h, IsIso.hom_inv_id_assoc, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  congr 1
  exact (Category.comp_id _).symm

/-- `RΓ(U,−) ≅ RΓ(Y, Rj_* −) → RΓ(T, t^* Rj_* −) → RΓ(T, Rj_{T*} t_U^* −) ≅ RΓ(TU, t_U^* −)`. -/
def etaleLerayRestriction :
    (etaleGamma U).rightDerivedFunctorPlus ⟶
      etaleDerivedInverseImage tU ⋙ (etaleGamma TU).rightDerivedFunctorPlus :=
  (etaleLeray j).inv ≫
    whiskerLeft (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus
      (etaleDerivedPullbackSections t) ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (etaleDerivedBaseChange j t jT tU hsq) (etaleGamma T).rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft (etaleInverseImage tU).rightDerivedFunctorPlus (etaleLeray jT).hom

/-- Leray–restriction compatibility: the composite through `Y` and `T` is
restriction of derived sections along `tU`. -/
theorem etaleLerayRestriction_eq :
    etaleLerayRestriction j t jT tU hsq = etaleDerivedPullbackSections tU := by
  apply Functor.rightDerived_ext _ (etaleGamma U).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso (EtaleAb U))
  refine NatTrans.ext (funext fun K => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, etaleLerayRestriction]
  rw [etaleDerivedPullbackSections_fac, ← Category.assoc, etaleLeray_inv_fac']
  simp only [derivedCompositionUnit, etaleDerivedPullbackSectionsUnit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp,
    Category.comp_id, Category.assoc]
  rw [reassoc_of% (etaleDerivedPullbackSections_naturality t
    ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K))]
  rw [reassoc_of% (etaleDerivedPullbackSections_fac t
    ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj K))]
  simp only [etaleDerivedPullbackSectionsUnit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]
  let X := (etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage j AddCommGrpCat.{u})
            (etaleInverseImage t)).hom.app K ≫
          (NatTrans.mapCochainComplexPlus (etaleBaseChangeMap j t jT tU hsq)).app K ≫
          (etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage tU)
            (etaleDirectImage jT AddCommGrpCat.{u})).inv.app K
  have hs : (etaleGamma T).rightDerivedFunctorPlus.map
        ((etaleInverseImage t).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map ((etaleDerivedInverseImage t).map
          ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map
          ((etaleDerivedBaseChange j t jT tU hsq).app (DerivedCategory.Plus.Q.obj K)) =
      (etaleGamma T).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map X) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map
        ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map
        ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app K)) := by
    simp only [← Functor.map_comp]
    congr 1
    exact etaleDerivedBaseChange_square' j t jT tU hsq K
  rw [reassoc_of% hs]
  have hα := (etaleGamma T).rightDerivedFunctorPlusUnit.naturality X
  simp only [Functor.comp_map] at hα
  rw [← reassoc_of% hα]
  have hL := (etaleLeray jT).hom.naturality ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app K)
  simp only [Functor.comp_map, Functor.comp_obj] at hL
  rw [hL]
  have hd := etaleLeray_hom_fac' jT ((etaleInverseImage tU).mapCochainComplexPlus.obj K)
  simp only [derivedCompositionUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc] at hd
  have hd' : (etaleGamma T).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage jT AddCommGrpCat.{u}).mapCochainComplexPlus.obj
          ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map
        ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) ≫
      (etaleLeray jT).hom.app
        (DerivedCategory.Plus.Q.obj ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) =
      DerivedCategory.Plus.Q.map
        ((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage jT AddCommGrpCat.{u}) (etaleGamma T)).hom.app
          ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) ≫
      DerivedCategory.Plus.Q.map
        ((NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso jT).hom).app
          ((etaleInverseImage tU).mapCochainComplexPlus.obj K)) ≫
      (etaleGamma TU).rightDerivedFunctorPlusUnit.app
        ((etaleInverseImage tU).mapCochainComplexPlus.obj K) := by
    rw [← hd, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [reassoc_of% hd']
  simp only [← Functor.map_comp_assoc]
  congr 2
  apply (CochainComplex.Plus.fullyFaithfulι _).map_injective
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  simp only [X, Functor.map_comp, ObjectProperty.ι_map,
    ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f,
    NatTrans.mapCochainComplexPlus_app_hom, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapCochainComplexPlus_map_hom, Functor.mapHomologicalComplex_map_f,
    etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f, etaleRestrictionMapCochainComplexPlusCompIso_inv_app_hom_f,
    Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
  have h := etaleGammaPullback_baseChange j t jT tU hsq (K.obj.X n)
  simp only [Iso.app_hom, Iso.app_inv] at h
  rw [← h]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.id_comp]
  rfl

/-- Pointwise form of the Leray–restriction compatibility. -/
theorem etaleLerayRestriction_app (X : DerivedCategory.Plus (EtaleAb U)) :
    (etaleLeray j).inv.app X ≫
      (etaleDerivedPullbackSections t).app
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj X) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map ((etaleDerivedBaseChange j t jT tU hsq).app X) ≫
      (etaleLeray jT).hom.app ((etaleInverseImage tU).rightDerivedFunctorPlus.obj X) =
    (etaleDerivedPullbackSections tU).app X := by
  have h := congrArg (fun γ => γ.app X) (etaleLerayRestriction_eq j t jT tU hsq)
  simpa only [etaleLerayRestriction, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp] using h

end Square

end ZInQ.Manuscript.RC.KatoSupport
