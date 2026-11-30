import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812World

/-! # C4 step (c): the tail of the world's restriction to the generic point is equivariant

`katoWorldResH` restricts `H¹(U_n, π^* η_* A~)` to `Spec K_n` through the base-change identification
`π^* η_* ≅ η_{n*} ε^*` followed by the canonical arrow `RΓ(U_n, η_{n*} -) ⟶ RΓ(Spec K_n, -)`.
We identify this tail with `etaleLGRes` (restriction of derived sections along the pullback square)
followed by the counit, and deduce that it intertwines the action of the cover `U_n → U` with that of
the generic-fibre cover `Spec K_n → Spec ℚ` (`katoWorldResTail_equivariant`, PROVED).

Generic inputs, for any morphism of schemes `f : X ⟶ Y`:
* (A) `katoGenGlobalArrow_eq_pullbackSections`: the canonical arrow `RΓ(Y, f_* G) ⟶ RΓ(X, G)` is
  restriction of derived sections along `f` followed by the counit `f⁻¹ f_* G ⟶ G`; via the derived
  counit `etaleDerivedCounit` and `etaleLeray_hom_eq_viaCounit`;
* (B) `etaleLGRes_counit`, for a pullback square with étale vertical maps;
* (C) `etaleGEqAct_naturality`: the action of a Galois cover is natural in the sheaf.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Naturality

universe u

variable {U' U : Scheme.{u}} {π : U' ⟶ U} [Etale π] {Γ : Type} [Group Γ] [Finite Γ]

/-- The complex-level restriction `π⁻¹ F[0] ⟶ (act γ)_* π⁻¹ F[0]` is natural in `F`. -/
theorem etaleGEqUnitComplex_naturality (C : EtaleGaloisCover π Γ) (γ : Γ) {F F' : EtaleAb U}
    (φ : F ⟶ F') :
    etaleGEqUnitComplex C γ F ≫ (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleSheafInDegreeZeroMap U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ)) =
      etaleSheafInDegreeZeroMap U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ) ≫
        etaleGEqUnitComplex C γ F' := by
  dsimp only [etaleGEqUnitComplex]
  have h := etaleFBC_directImageDegreeZero_naturality (C.act γ)
    ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ)
  have h' : (etaleDirectImageDegreeZeroIso (C.act γ)
      ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).inv ≫
      (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleSheafInDegreeZeroMap U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ)) =
      etaleSheafInDegreeZeroMap U' ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).map
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ)) ≫
        (etaleDirectImageDegreeZeroIso (C.act γ)
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F')).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, h', ← Category.assoc, ← etaleFBC_sheafInDegreeZeroMap_comp,
    etaleLG_unit_naturality, etaleFBC_sheafInDegreeZeroMap_comp, Category.assoc]

/-- **The action of a Galois cover on `RΓ(U', π⁻¹ F)` is natural in `F`.** -/
theorem etaleGEqAct_naturality (C : EtaleGaloisCover π Γ) (γ : Γ) {F F' : EtaleAb U}
    (φ : F ⟶ F') :
    etaleGEqAct C γ F ≫ (etaleGamma U').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ))) =
      (etaleGamma U').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ))) ≫
        etaleGEqAct C γ F' := by
  have hL := (etaleLeray (C.act γ)).hom.naturality (DerivedCategory.Plus.Q.map
    (etaleSheafInDegreeZeroMap U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ)))
  have hU := (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality
    (etaleSheafInDegreeZeroMap U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ))
  dsimp only [Functor.comp_map] at hL hU
  have hU' := congrArg (etaleGamma U').rightDerivedFunctorPlus.map hU
  have hC := congrArg (fun t => (etaleGamma U').rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Q.map t)) (etaleGEqUnitComplex_naturality C γ φ)
  simp only [Functor.map_comp] at hC hU'
  dsimp only [etaleGEqAct]
  simp only [Category.assoc]
  rw [← hL, ← reassoc_of% hU', ← reassoc_of% hC]

end Naturality

section DerivedCounit

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local instance etaleDirInv_isRightDerived :
    ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
      (etaleInverseImage f).rightDerivedFunctorPlus).IsRightDerivedFunctor
      (derivedCompositionUnit (etaleDirectImage f AddCommGrpCat.{u}) (etaleInverseImage f))
      (CochainComplex.Plus.quasiIso (EtaleAb X)) :=
  derivedCompositionUnit_isRightDerived _ _ (etaleDirectImage_injective f)

local instance etaleDirGamma_isRightDerived :
    ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
      (etaleGamma Y).rightDerivedFunctorPlus).IsRightDerivedFunctor
      (derivedCompositionUnit (etaleDirectImage f AddCommGrpCat.{u}) (etaleGamma Y))
      (CochainComplex.Plus.quasiIso (EtaleAb X)) :=
  derivedCompositionUnit_isRightDerived _ _ (etaleDirectImage_injective f)

/-- The complex-level counit `f⁻¹ f_* K ⟶ K`, as a map into `Q ⋙ 𝟭`. -/
def etaleDerivedCounitAux :
    (etaleDirectImage f AddCommGrpCat.{u} ⋙ etaleInverseImage f).mapCochainComplexPlus ⋙
        DerivedCategory.Plus.Q ⟶ DerivedCategory.Plus.Q ⋙ 𝟭 _ :=
  Functor.whiskerRight (NatTrans.mapCochainComplexPlus (etaleInverseImageAdjunction f).counit)
    DerivedCategory.Plus.Q

/-- The derived counit `f⁻¹ R f_* ⟶ 𝟭` on `D⁺(X)`. -/
def etaleDerivedCounit :
    (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
      (etaleInverseImage f).rightDerivedFunctorPlus ⟶ 𝟭 _ :=
  Functor.rightDerivedDesc _ (derivedCompositionUnit _ _) (CochainComplex.Plus.quasiIso (EtaleAb X))
    (𝟭 _) (etaleDerivedCounitAux f)

theorem etaleDerivedCounit_fac (K : CochainComplex.Plus (EtaleAb X)) :
    (derivedCompositionUnit (etaleDirectImage f AddCommGrpCat.{u}) (etaleInverseImage f)).app K ≫
        (etaleDerivedCounit f).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map
        ((NatTrans.mapCochainComplexPlus (etaleInverseImageAdjunction f).counit).app K) :=
  Functor.rightDerived_fac_app _ _ _ _ _ K

/-- Sheaf level: restriction of global sections along `f` on `f_* F`, followed by the counit, is
the identification `Γ(Y, f_* F) ≅ Γ(X, F)`. -/
theorem etaleGammaPullback_counit (F : EtaleAb X) :
    (etaleGammaPullback f).app ((etaleDirectImage f AddCommGrpCat.{u}).obj F) ≫
        (etaleGamma X).map ((etaleInverseImageAdjunction f).counit.app F) =
      (etaleDirectImageGammaIso f).hom.app F := by
  have h := (etaleDirectImageGammaIso f).hom.naturality ((etaleInverseImageAdjunction f).counit.app F)
  dsimp only [etaleGammaPullback]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.leftUnitor_inv_app, Category.id_comp, Category.assoc]
  erw [← h]
  rw [Functor.comp_map, ← Functor.map_comp_assoc, Adjunction.right_triangle_components]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- `RΓ(Y, Rf_* -) ⟶ RΓ(X, f⁻¹ Rf_* -) ⟶ RΓ(X, -)`: restriction of derived sections along `f`
followed by the derived counit. -/
def etaleLerayViaCounit :
    (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
        (etaleGamma Y).rightDerivedFunctorPlus ⟶ (etaleGamma X).rightDerivedFunctorPlus :=
  Functor.whiskerLeft _ (etaleDerivedPullbackSections f) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (etaleDerivedCounit f) _ ≫
      (Functor.leftUnitor _).hom

theorem etaleLerayViaCounit_app (K : DerivedCategory.Plus (EtaleAb X)) :
    (etaleLerayViaCounit f).app K =
      (etaleDerivedPullbackSections f).app
          ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj K) ≫
        (etaleGamma X).rightDerivedFunctorPlus.map ((etaleDerivedCounit f).app K) := by
  simp [etaleLerayViaCounit]

/-- **The Leray isomorphism is restriction of derived sections followed by the derived counit.** -/
theorem etaleLeray_hom_eq_viaCounit : (etaleLeray f).hom = etaleLerayViaCounit f := by
  apply Functor.rightDerived_ext _
    (derivedCompositionUnit (etaleDirectImage f AddCommGrpCat.{u}) (etaleGamma Y))
    (CochainComplex.Plus.quasiIso (EtaleAb X))
  refine NatTrans.ext (funext fun K => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [etaleLeray_hom_fac', etaleLerayViaCounit_app]
  dsimp only [derivedCompositionUnit]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Category.id_comp,
    Category.assoc]
  have hε := etaleDerivedCounit_fac f K
  dsimp only [derivedCompositionUnit] at hε
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Category.id_comp,
    Category.assoc] at hε
  rw [← Iso.app_inv, ← Functor.mapIso_inv, Iso.inv_comp_eq] at hε
  have hU := (etaleGamma X).rightDerivedFunctorPlusUnit.naturality
    ((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage f AddCommGrpCat.{u})
      (etaleInverseImage f)).hom.app K ≫
      (NatTrans.mapCochainComplexPlus (etaleInverseImageAdjunction f).counit).app K)
  dsimp only [Functor.comp_map] at hU
  have hPS := etaleDerivedPullbackSectionsUnit_eq f
  have hPS' := congrArg (fun t => NatTrans.app t
    ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) hPS
  dsimp only [derivedCompositionUnit] at hPS'
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Category.id_comp] at hPS'
  simp only [Category.comp_id] at hPS'
  have hε' : (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleInverseImage f).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
      (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDerivedInverseImage f).map
          ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)) ≫
      (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDerivedCounit f).app (DerivedCategory.Plus.Q.obj K)) =
      (etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        ((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage f AddCommGrpCat.{u})
          (etaleInverseImage f)).hom.app K ≫
          (NatTrans.mapCochainComplexPlus (etaleInverseImageAdjunction f).counit).app K)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    erw [hε]
    rw [Functor.mapIso_hom, Iso.app_hom, ← Functor.map_comp]
  rw [reassoc_of% (etaleDerivedPullbackSections_naturality f
      ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)),
    reassoc_of% (etaleDerivedPullbackSections_fac f
      ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)), hPS']
  simp only [Category.assoc]
  rw [hε']
  erw [← hU]
  simp only [← Functor.map_comp_assoc]
  congr 1
  congr 1
  ext n
  simp [etaleRestrictionMapCochainComplexPlusCompIso_inv_app_hom_f,
    etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f,
    NatTrans.mapCochainComplexPlus_app_hom, Functor.mapCochainComplexPlus_map_hom]
  rw [← etaleGammaPullback_counit f (K.obj.X n)]
  rfl

theorem etaleInverseImageDegreeZeroIso_hom_f (F : EtaleAb Y) :
    (etaleInverseImageDegreeZeroIso f F).hom.hom.f 0 =
      (etaleInverseImage f).map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((etaleInverseImage f).obj F)).inv :=
  HomologicalComplex.singleMapHomologicalComplex_hom_app_self _ _ _ _

/-- Degree zero: the inverse image of the localization arrow of `f_*`, followed by the derived
counit, is the sheaf-level counit. -/
theorem etaleDerivedCounit_degreeZero (G : EtaleAb X) :
    (etaleInverseImage f).rightDerivedFunctorPlus.map (etaleLocalizationArrow f G) ≫
        (etaleDerivedCounit f).app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G)) =
      (etaleFBCInverseImageDegreeZero f ((etaleDirectImage f AddCommGrpCat.{u}).obj G)).hom ≫
        DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X
          ((etaleInverseImageAdjunction f).counit.app G)) := by
  have hε := etaleDerivedCounit_fac f (etaleSheafInDegreeZero X G)
  dsimp only [derivedCompositionUnit] at hε
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Category.id_comp,
    Category.assoc] at hε
  rw [← Iso.app_inv, ← Functor.mapIso_inv, Iso.inv_comp_eq] at hε
  have hn := (etaleInverseImage f).rightDerivedFunctorPlusUnit.naturality
    (etaleDirectImageDegreeZeroIso f G).inv
  dsimp only [Functor.comp_map] at hn
  have hε2 : (etaleInverseImage f).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.obj (etaleSheafInDegreeZero X G)) ≫
      (etaleInverseImage f).rightDerivedFunctorPlus.map (etaleDirectImageToDerived f G) ≫
        (etaleDerivedCounit f).app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G)) =
      DerivedCategory.Plus.Q.map ((etaleRestrictionMapCochainComplexPlusCompIso
        (etaleDirectImage f AddCommGrpCat.{u}) (etaleInverseImage f)).hom.app
          (etaleSheafInDegreeZero X G)) ≫
        DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus
          (etaleInverseImageAdjunction f).counit).app (etaleSheafInDegreeZero X G)) := hε
  have hloc : etaleLocalizationArrow f G = DerivedCategory.Plus.Q.map
      (etaleDirectImageDegreeZeroIso f G).inv ≫ etaleDirectImageToDerived f G := rfl
  have hd0 : (etaleFBCInverseImageDegreeZero f ((etaleDirectImage f AddCommGrpCat.{u}).obj G)).hom =
      inv ((etaleInverseImage f).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero Y ((etaleDirectImage f AddCommGrpCat.{u}).obj G))) ≫
        DerivedCategory.Plus.Q.map (etaleInverseImageDegreeZeroIso f
          ((etaleDirectImage f AddCommGrpCat.{u}).obj G)).hom := rfl
  rw [hloc, hd0]
  erw [Functor.map_comp]
  erw [Category.assoc, Category.assoc, IsIso.eq_inv_comp]
  erw [← reassoc_of% hn]
  erw [hε2]
  simp only [← Functor.map_comp]
  congr 1
  rw [← Functor.mapIso_inv, Iso.inv_comp_eq, Functor.mapIso_hom]
  ext n : 2
  by_cases hn0 : n = 0
  · subst hn0
    simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f,
      etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f,
      NatTrans.mapCochainComplexPlus_app_hom, NatTrans.mapHomologicalComplex_app_f,
      Functor.mapCochainComplexPlus_map_hom, Functor.mapHomologicalComplex_map_f,
      etaleShTDegreeZeroIso_hom_f, etaleInverseImageDegreeZeroIso_hom_f, etaleShTDegreeZeroMap_f,
      Category.id_comp]
    have hc := (etaleInverseImageAdjunction f).counit.naturality
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom
    have key : (etaleInverseImageAdjunction f).counit.app
          (((HomologicalComplex.single (EtaleAb X) (ComplexShape.up ℤ) 0).obj G).X 0) =
        (etaleInverseImage f).map ((etaleDirectImage f AddCommGrpCat.{u}).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            ((etaleDirectImage f AddCommGrpCat.{u}).obj G)).inv) ≫
        ((etaleInverseImage f).map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            ((etaleDirectImage f AddCommGrpCat.{u}).obj G)).hom ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            ((etaleInverseImage f).obj ((etaleDirectImage f AddCommGrpCat.{u}).obj G))).inv) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            ((etaleInverseImage f).obj ((etaleDirectImage f AddCommGrpCat.{u}).obj G))).hom ≫
          (etaleInverseImageAdjunction f).counit.app G ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).inv := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [Functor.map_comp, Category.assoc, ← Functor.map_comp_assoc (etaleInverseImage f)
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          ((etaleDirectImage f AddCommGrpCat.{u}).obj G)).inv, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
      dsimp only [Functor.comp_map, Functor.id_map] at hc
      rw [reassoc_of% hc, Iso.hom_inv_id, Category.comp_id]
    exact key
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn0).eq_of_tgt _ _

/-- **(A) The canonical arrow `RΓ(Y, f_* G) ⟶ RΓ(X, G)` is restriction of derived sections along `f`
followed by the counit `f⁻¹ f_* G ⟶ G`.** -/
theorem katoGenGlobalArrow_eq_pullbackSections (G : EtaleAb X) :
    katoGenGlobalArrow f G =
      (etaleDerivedPullbackSections f).app (DerivedCategory.Plus.Q.obj
          (etaleSheafInDegreeZero Y ((etaleDirectImage f AddCommGrpCat.{u}).obj G))) ≫
        (etaleGamma X).rightDerivedFunctorPlus.map
          ((etaleFBCInverseImageDegreeZero f ((etaleDirectImage f AddCommGrpCat.{u}).obj G)).hom ≫
            DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X
              ((etaleInverseImageAdjunction f).counit.app G))) := by
  rw [katoGenGlobalArrow, etaleLeray_hom_eq_viaCounit, etaleLerayViaCounit_app]
  exact ((reassoc_of% (etaleDerivedPullbackSections_naturality f (etaleLocalizationArrow f G)))
      (h := (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDerivedCounit f).app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X G))))).trans
    (congrArg (fun t => _ ≫ t) (((etaleGamma X).rightDerivedFunctorPlus.map_comp _ _).symm.trans
      (congrArg (etaleGamma X).rightDerivedFunctorPlus.map (etaleDerivedCounit_degreeZero f G))))

end DerivedCounit

section LGResCounit

universe u

variable {X Y T T' : Scheme.{u}} {π : X ⟶ Y} {g : T ⟶ Y} {π' : T' ⟶ T} {g' : T' ⟶ X}
  [AlgebraicGeometry.Etale π] [AlgebraicGeometry.Etale π'] (hsq : IsPullback g' π' π g)

/-- Sheaf level: the base-change identification of `g_*` followed by the counit of `g'` is the
inverse-image comparison followed by the restricted counit of `g` (the two mates). -/
theorem etaleFBCStar_counit (M : EtaleAb T) :
    (etaleInverseImage g').map ((etaleFBCStar π g π' g' hsq).hom.app M) ≫
        (etaleInverseImageAdjunction g').counit.app
          ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj M) =
      (etaleFBCInverseImageMap π g π' g' hsq).app ((etaleDirectImage g AddCommGrpCat.{u}).obj M) ≫
        (etaleOrdinaryRestriction π' AddCommGrpCat.{u}).map
          ((etaleInverseImageAdjunction g).counit.app M) :=
  mateEquiv_counit_symm (etaleInverseImageAdjunction g) (etaleInverseImageAdjunction g')
    (etaleFBCStar π g π' g' hsq).hom M

/-- **(B) Restriction to `T'` through the base-change identification is `etaleLGRes` followed by
the counit.** -/
theorem etaleLGRes_counit (M : EtaleAb T) :
    (etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap X ((etaleFBCStar π g π' g' hsq).hom.app M))) ≫
      katoGenGlobalArrow g' ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj M) =
    etaleLGRes hsq ((etaleDirectImage g AddCommGrpCat.{u}).obj M) ≫
      (etaleGamma T').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap T' ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).map
          ((etaleInverseImageAdjunction g).counit.app M)))) := by
  rw [katoGenGlobalArrow_eq_pullbackSections, reassoc_of% (etaleDerivedPullbackSections_naturality g'
    (DerivedCategory.Plus.Q.map
      (etaleSheafInDegreeZeroMap X ((etaleFBCStar π g π' g' hsq).hom.app M))))]
  dsimp only [etaleLGRes]
  simp only [Category.assoc, ← Functor.map_comp]
  congr 2
  rw [reassoc_of% (etaleFBCInverseImageDegreeZero_naturality g'
    ((etaleFBCStar π g π' g' hsq).hom.app M))]
  congr 1
  simp only [← Functor.map_comp]
  congr 1
  rw [← etaleFBC_sheafInDegreeZeroMap_comp, ← etaleFBC_sheafInDegreeZeroMap_comp,
    etaleFBCStar_counit]

end LGResCounit

section Tail

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- The generic-fibre cover `ε : Spec K_n → Spec ℚ` with the `G_n`-action base-changed from the cover
`U_n → U` along `η : Spec ℚ → U` (`katoGT_isPullback`). -/
abbrev katoGTFieldCover : EtaleGaloisCover (katoGTEps n) (katoTowG n) :=
  etaleLGCover (katoTowCoverFull n M) (katoGT_isPullback n M).flip

/-- The tail of `katoWorldResH`: `H¹(U_n, π^* η_* A~) ≅ H¹(U_n, η_{n*} ε^* A~) ⟶ H¹(Spec K_n, ε^* A~)`. -/
abbrev katoWorldResTail (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  katoH1Map ((katoGTBaseChange n M).app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)).hom ≫
    (DerivedCategory.homologyFunctor AddCommGrpCat 1).map ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map
      (katoGenGlobalArrow (katoGTEtaN n M) (katoWorldSh n A)))

/-- **C4 step (c)**: the tail of `katoWorldResH` is `G_n`-equivariant, from the action of the cover
`U_n → U` (`etaleGEqAct (katoTowCoverFull n M)`) to that of the generic-fibre cover
`Spec K_n → Spec ℚ` (`etaleGEqAct (katoGTFieldCover M n)`). -/
def KatoWorldResTailEquivariant : Prop :=
  ∀ (τ : katoTowG n) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)),
    (DerivedCategory.homologyFunctor AddCommGrpCat 1).map ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map
        (etaleGEqAct (katoTowCoverFull n M) τ ((katoKOSheaf M).obj A))) ≫ katoWorldResTail M n A =
      katoWorldResTail M n A ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat 1).map ((DerivedCategory.Plus.ι (C := AddCommGrpCat)).map
          (etaleGEqAct (katoGTFieldCover M n) τ ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)))

/-- The derived-level form of C4 step (c). -/
theorem katoWorldResTail_equivariant_derived (τ : katoTowG n)
    (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    etaleGEqAct (katoTowCoverFull n M) τ ((katoKOSheaf M).obj A) ≫
        (etaleGamma _).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap _ ((etaleFBCStar (katoTowPiU n M) (katoGTEtaQ M) (katoGTEps n)
            (katoGTEtaN n M) (katoGT_isPullback n M).flip).hom.app
              ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)))) ≫
          katoGenGlobalArrow (katoGTEtaN n M) (katoWorldSh n A) =
      ((etaleGamma _).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap _ ((etaleFBCStar (katoTowPiU n M) (katoGTEtaQ M) (katoGTEps n)
            (katoGTEtaN n M) (katoGT_isPullback n M).flip).hom.app
              ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)))) ≫
          katoGenGlobalArrow (katoGTEtaN n M) (katoWorldSh n A)) ≫
        etaleGEqAct (katoGTFieldCover M n) τ ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A) := by
  have hB := etaleLGRes_counit (katoGT_isPullback n M).flip
    ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)
  have hE := etaleLG_restriction_equivariant (katoTowCoverFull n M) (katoGT_isPullback n M).flip τ
    ((etaleDirectImage (katoGTEtaQ M) AddCommGrpCat).obj
      ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A))
  have hN := etaleGEqAct_naturality (katoGTFieldCover M n) τ
    ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app
      ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A))
  exact (congrArg (fun t => _ ≫ t) hB).trans
    (((reassoc_of% hE) (h := _)).trans ((congrArg (fun t => _ ≫ t) hN).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ _) hB.symm))))

/-- **C4 step (c)** (Kato 8.12 transport): the tail of `katoWorldResH` intertwines the action of the
cover `U_n → U` with that of the generic-fibre cover `Spec K_n → Spec ℚ`. -/
theorem katoWorldResTail_equivariant : KatoWorldResTailEquivariant M n := by
  intro τ A
  let F := DerivedCategory.Plus.ι (C := AddCommGrpCat) ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat 1
  exact (congrArg (fun t => _ ≫ t) (F.map_comp _ _).symm).trans ((F.map_comp _ _).symm.trans
    ((congrArg F.map (katoWorldResTail_equivariant_derived M n τ A)).trans ((F.map_comp _ _).trans
      (congrArg (fun t => t ≫ _) (F.map_comp _ _)))))

end Tail

end ZInQ.Manuscript.RC.KatoSupport
