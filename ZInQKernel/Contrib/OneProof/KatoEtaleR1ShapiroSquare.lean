import ZInQKernel.Contrib.OneProof.KatoEtaleR1Shapiro

/-! # The Shapiro isomorphisms and the first map of the K16 sequence

For a commutative square `j' ≫ πY = π ≫ j` with `j`, `j'` open immersions and exact direct
images `π_*`, `πY_*`, the Shapiro isomorphisms intertwine the first maps of the K16 sequences
(`etaleR1Shapiro_globalArrow`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Square

variable {U' U Y' Y : Scheme.{u}} (j : U ⟶ Y) (j' : U' ⟶ Y') (π : U' ⟶ U) (πY : Y' ⟶ Y)
  (hsq : j' ≫ πY = π ≫ j)

/-- The two composite direct images of the square agree: `πY_* j'_* ≅ j_* π_*`. -/
def etaleR1PushSquareIso :
    etaleDirectImage j' AddCommGrpCat.{u} ⋙ etaleDirectImage πY AddCommGrpCat.{u} ≅
      etaleDirectImage π AddCommGrpCat.{u} ⋙ etaleDirectImage j AddCommGrpCat.{u} :=
  etaleDirectImageComp j' πY AddCommGrpCat.{u} ≪≫
    Functor.sheafPushforwardContinuousIso (eqToIso (congrArg etaleBaseChange hsq)) _ _ _ ≪≫
    (etaleDirectImageComp π j AddCommGrpCat.{u}).symm

/-- The same isomorphism on bounded-below complexes. -/
def etaleR1PushSquareComplexIso :
    (etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus ⋙
        (etaleDirectImage πY AddCommGrpCat.{u}).mapCochainComplexPlus ≅
      (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus ⋙
        (etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus :=
  etaleRestrictionMapCochainComplexPlusCompIso _ _ ≪≫
    { hom := NatTrans.mapCochainComplexPlus (etaleR1PushSquareIso j j' π πY hsq).hom
      inv := NatTrans.mapCochainComplexPlus (etaleR1PushSquareIso j j' π πY hsq).inv
      hom_inv_id := by rw [← NatTrans.mapCochainComplexPlus_comp, Iso.hom_inv_id,
        NatTrans.mapCochainComplexPlus_id]
      inv_hom_id := by rw [← NatTrans.mapCochainComplexPlus_comp, Iso.inv_hom_id,
        NatTrans.mapCochainComplexPlus_id] } ≪≫
    (etaleRestrictionMapCochainComplexPlusCompIso _ _).symm

end Square


section Units

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [Abelian A] [Abelian B] [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B]
  (J : A ⥤ B) (P : B ⥤ C) [J.Additive] [P.Additive]

theorem etaleR1DerivedCompositionUnit_app (K : CochainComplex.Plus A) :
    (derivedCompositionUnit J P).app K =
      DerivedCategory.Plus.Q.map ((etaleRestrictionMapCochainComplexPlusCompIso J P).inv.app K) ≫
        P.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
          P.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app K) := by
  simp [derivedCompositionUnit]

end Units

section Complexes

variable {U' U Y' Y : Scheme.{u}} (j : U ⟶ Y) (j' : U' ⟶ Y') (π : U' ⟶ U) (πY : Y' ⟶ Y)

/-- Upper composite on complexes:
`RΓ(Y', j'_* K) → RΓ(Y', Rj'_* K) ≅ RΓ(U', K) ≅ RΓ(U, Rπ_* K) ≅ RΓ(U, π_* K)`. -/
def etaleR1UpperComposite (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (K : CochainComplex.Plus (EtaleAb U')) :
    (etaleGamma Y').rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ⟶
      (etaleGamma U).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) :=
  have := etaleR1DirectImage_unit_isIso π hπ K
  (etaleGamma Y').rightDerivedFunctorPlus.map
      ((etaleDirectImage j' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) ≫
    (etaleLeray j').hom.app (DerivedCategory.Plus.Q.obj K) ≫
    (etaleLeray π).inv.app (DerivedCategory.Plus.Q.obj K) ≫
    (etaleGamma U).rightDerivedFunctorPlus.map
      (inv ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K))

/-- The underived form of the upper composite. -/
def etaleR1UpperUnderived (K : CochainComplex.Plus (EtaleAb U')) :
    (etaleGamma Y').mapCochainComplexPlus.obj
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ⟶
      (etaleGamma U).mapCochainComplexPlus.obj
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) :=
  (etaleRestrictionMapCochainComplexPlusCompIso _ _).hom.app K ≫
    (NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso j').hom).app K ≫
    (NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso π).inv).app K ≫
    (etaleRestrictionMapCochainComplexPlusCompIso _ _).inv.app K

theorem etaleR1UpperComposite_fac
    (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (K : CochainComplex.Plus (EtaleAb U')) :
    (etaleGamma Y').rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      etaleR1UpperComposite j' π hπ K =
    DerivedCategory.Plus.Q.map (etaleR1UpperUnderived j' π K) ≫
      (etaleGamma U).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) := by
  have := etaleR1DirectImage_unit_isIso π hπ K
  have h1 := etaleLeray_hom_fac' j' K
  have h2 := etaleLeray_inv_fac' π K
  rw [etaleR1DerivedCompositionUnit_app] at h1 h2
  simp only [Category.assoc] at h1 h2
  have h1' : (etaleGamma Y').rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      (etaleGamma Y').rightDerivedFunctorPlus.map
        ((etaleDirectImage j' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) ≫
      (etaleLeray j').hom.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((etaleRestrictionMapCochainComplexPlusCompIso
          (etaleDirectImage j' AddCommGrpCat.{u}) (etaleGamma Y')).hom.app K) ≫
        DerivedCategory.Plus.Q.map
          ((NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso j').hom).app K) ≫
        (etaleGamma U').rightDerivedFunctorPlusUnit.app K := by
    rw [← h1, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  dsimp only [etaleR1UpperComposite, etaleR1UpperUnderived]
  rw [reassoc_of% h1', reassoc_of% h2, ← Functor.map_comp, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]

end Complexes

section Lower

variable {U' U Y' Y : Scheme.{u}} (j : U ⟶ Y) (j' : U' ⟶ Y') (π : U' ⟶ U) (πY : Y' ⟶ Y)
  (hsq : j' ≫ πY = π ≫ j)

/-- Lower composite on complexes:
`RΓ(Y', j'_* K) ≅ RΓ(Y, RπY_* j'_* K) ≅ RΓ(Y, πY_* j'_* K) = RΓ(Y, j_* π_* K)
  → RΓ(Y, Rj_* π_* K) ≅ RΓ(U, π_* K)`. -/
def etaleR1LowerComposite
    (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (K : CochainComplex.Plus (EtaleAb U')) :
    (etaleGamma Y').rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ⟶
      (etaleGamma U).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) :=
  have := etaleR1DirectImage_unit_isIso πY hπY
    ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)
  (etaleLeray πY).inv.app (DerivedCategory.Plus.Q.obj
      ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
    (etaleGamma Y).rightDerivedFunctorPlus.map
      (inv ((etaleDirectImage πY AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K))) ≫
    (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      ((etaleR1PushSquareComplexIso j j' π πY hsq).hom.app K)) ≫
    (etaleGamma Y).rightDerivedFunctorPlus.map
      ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
    (etaleLeray j).hom.app (DerivedCategory.Plus.Q.obj
      ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K))

/-- The underived form of the lower composite. -/
def etaleR1LowerUnderived (K : CochainComplex.Plus (EtaleAb U')) :
    (etaleGamma Y').mapCochainComplexPlus.obj
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ⟶
      (etaleGamma U).mapCochainComplexPlus.obj
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) :=
  (NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso πY).inv).app
      ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
    (etaleRestrictionMapCochainComplexPlusCompIso _ _).inv.app
      ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
    (etaleGamma Y).mapCochainComplexPlus.map ((etaleR1PushSquareComplexIso j j' π πY hsq).hom.app K) ≫
    (etaleRestrictionMapCochainComplexPlusCompIso _ _).hom.app
      ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
    (NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso j).hom).app
      ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)

theorem etaleR1LowerComposite_fac
    (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (K : CochainComplex.Plus (EtaleAb U')) :
    (etaleGamma Y').rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      etaleR1LowerComposite j j' π πY hsq hπY K =
    DerivedCategory.Plus.Q.map (etaleR1LowerUnderived j j' π πY hsq K) ≫
      (etaleGamma U).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) := by
  have := etaleR1DirectImage_unit_isIso πY hπY
    ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)
  have h3 := etaleLeray_inv_fac' πY ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)
  have h4 := etaleLeray_hom_fac' j ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)
  rw [etaleR1DerivedCompositionUnit_app] at h3 h4
  simp only [Category.assoc] at h3 h4
  have h4' : (etaleGamma Y).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj
          ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
      (etaleLeray j).hom.app (DerivedCategory.Plus.Q.obj
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) =
      DerivedCategory.Plus.Q.map ((etaleRestrictionMapCochainComplexPlusCompIso
          (etaleDirectImage j AddCommGrpCat.{u}) (etaleGamma Y)).hom.app
            ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
        DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso j).hom).app
          ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
        (etaleGamma U).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) := by
    rw [← h4, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hn := (etaleGamma Y).rightDerivedFunctorPlusUnit.naturality
    ((etaleR1PushSquareComplexIso j j' π πY hsq).hom.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  dsimp only [etaleR1LowerComposite, etaleR1LowerUnderived]
  rw [reassoc_of% h3, ← (etaleGamma Y).rightDerivedFunctorPlus.map_comp_assoc, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ← reassoc_of% hn, h4']
  simp only [Functor.map_comp, Category.assoc]

end Lower

section Underived

variable {U' U Y' Y : Scheme.{u}} (j : U ⟶ Y) (j' : U' ⟶ Y') (π : U' ⟶ U) (πY : Y' ⟶ Y)
  (hsq : j' ≫ πY = π ≫ j)

theorem etaleR1PushSquareIso_hom_app_app (F : EtaleAb U') (W : Y.Etale) :
    ((etaleR1PushSquareIso j j' π πY hsq).hom.app F).hom.app (Opposite.op W) =
      F.obj.map ((etaleBaseChangeComp j' πY).hom.app W).op ≫
        F.obj.map ((eqToIso (congrArg etaleBaseChange hsq)).inv.app W).op ≫
        F.obj.map ((etaleBaseChangeComp π j).inv.app W).op := by
  simp only [etaleR1PushSquareIso, Iso.trans_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom]
  rfl

theorem etaleR1DirectImage_obj_map {X Z : Scheme.{u}} (f : X ⟶ Z) (F : EtaleAb X)
    {A B : Z.Etaleᵒᵖ} (x : A ⟶ B) :
    ((etaleDirectImage f AddCommGrpCat.{u}).obj F).obj.map x =
      F.obj.map ((etaleBaseChange f).op.map x) := rfl

/-- Maps of a presheaf out of the value at a terminal object are determined by their
endpoints. -/
theorem etaleR1_map_comp_eq_of_terminal {C : Type*} [Category C] (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    {A X₁ X₂ X₃ X₄ X₅ E : Cᵒᵖ} (hA : IsTerminal (Opposite.unop A)) (p₁ : A ⟶ X₁) (p₂ : X₁ ⟶ E)
    (a : A ⟶ X₂) (b₁ : X₂ ⟶ X₃) (b₂ : X₃ ⟶ X₄) (b₃ : X₄ ⟶ X₅) (c : X₅ ⟶ E) :
    P.map p₁ ≫ P.map p₂ = P.map a ≫ (P.map b₁ ≫ P.map b₂ ≫ P.map b₃) ≫ P.map c := by
  simp only [← P.map_comp, Category.assoc]
  exact congrArg P.map (Quiver.Hom.unop_inj (hA.hom_ext _ _))

/-- The image of the terminal étale neighbourhood under base change is terminal. -/
def etaleR1BaseChangeTerminal {X Z : Scheme.{u}} (f : X ⟶ Z) :
    IsTerminal ((etaleBaseChange f).obj (⊤_ Z.Etale)) := by
  let _ : PreservesFiniteLimits (etaleBaseChange f) :=
    MorphismProperty.Over.instPreservesFiniteLimitsTopPullback (P := @Etale) f
  exact terminalIsTerminal.ofIso (PreservesTerminal.iso (etaleBaseChange f)).symm

theorem etaleR1GammaSquare (F : EtaleAb U') :
    (etaleDirectImageGammaIso j').hom.app F ≫ (etaleDirectImageGammaIso π).inv.app F =
      (etaleDirectImageGammaIso πY).inv.app ((etaleDirectImage j' AddCommGrpCat.{u}).obj F) ≫
        (etaleGamma Y).map ((etaleR1PushSquareIso j j' π πY hsq).hom.app F) ≫
        (etaleDirectImageGammaIso j).hom.app ((etaleDirectImage π AddCommGrpCat.{u}).obj F) := by
  dsimp only [etaleDirectImageGammaIso, etaleGamma]
  erw [NatIso.ofComponents_hom_app (naturality := _), NatIso.ofComponents_inv_app (naturality := _),
    NatIso.ofComponents_inv_app (naturality := _), NatIso.ofComponents_hom_app (naturality := _)]
  simp only [Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.op_hom,
    Iso.op_inv]
  erw [show ((sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj (Opposite.op (⊤_ Y.Etale))).map
      ((etaleR1PushSquareIso j j' π πY hsq).hom.app F) =
      ((etaleR1PushSquareIso j j' π πY hsq).hom.app F).hom.app (Opposite.op (⊤_ Y.Etale)) from rfl,
    etaleR1PushSquareIso_hom_app_app]
  simp only [etaleR1DirectImage_obj_map]
  exact etaleR1_map_comp_eq_of_terminal F.obj (etaleR1BaseChangeTerminal j') _ _ _ _ _ _ _

theorem etaleR1Underived_eq (K : CochainComplex.Plus (EtaleAb U')) :
    etaleR1UpperUnderived j' π K = etaleR1LowerUnderived j j' π πY hsq K := by
  ext1
  ext n : 1
  simp only [etaleR1UpperUnderived, etaleR1LowerUnderived, etaleR1PushSquareComplexIso,
    ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, Iso.trans_hom,
    NatTrans.comp_app, NatTrans.mapCochainComplexPlus_app_hom,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapCochainComplexPlus_map_hom,
    Functor.mapHomologicalComplex_map_f, etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f,
    etaleRestrictionMapCochainComplexPlusCompIso_inv_app_hom_f, Iso.symm_hom,
    Category.id_comp, Category.comp_id]
  have h := etaleR1GammaSquare j j' π πY hsq (K.obj.X n)
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  exact h

end Underived

section Comparison

variable {U' U Y' Y : Scheme.{u}} (j : U ⟶ Y) (j' : U' ⟶ Y') (π : U' ⟶ U) (πY : Y' ⟶ Y)
  (hsq : j' ≫ πY = π ≫ j)

theorem etaleR1UpperComposite_naturality
    (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    {K K' : CochainComplex.Plus (EtaleAb U')} (a : K ⟶ K') :
    (etaleGamma Y').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) ≫
      etaleR1UpperComposite j' π hπ K' =
    etaleR1UpperComposite j' π hπ K ≫ (etaleGamma U).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) := by
  have := etaleR1DirectImage_unit_isIso π hπ K
  have := etaleR1DirectImage_unit_isIso π hπ K'
  have h1 := (etaleDirectImage j' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality a
  have h2 := (etaleLeray j').hom.naturality (DerivedCategory.Plus.Q.map a)
  have h3 := (etaleLeray π).inv.naturality (DerivedCategory.Plus.Q.map a)
  have h4 := (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality a
  dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2 h3 h4
  have h4' : (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map a) ≫
        inv ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K') =
      inv ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) ≫
        DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map a) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← h4, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  dsimp only [etaleR1UpperComposite]
  rw [← (etaleGamma Y').rightDerivedFunctorPlus.map_comp_assoc, h1,
    (etaleGamma Y').rightDerivedFunctorPlus.map_comp_assoc, reassoc_of% h2, reassoc_of% h3,
    ← (etaleGamma U).rightDerivedFunctorPlus.map_comp, h4',
    (etaleGamma U).rightDerivedFunctorPlus.map_comp]
  simp only [Category.assoc]

theorem etaleR1LowerComposite_naturality
    (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)
    {K K' : CochainComplex.Plus (EtaleAb U')} (a : K ⟶ K') :
    (etaleGamma Y').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) ≫
      etaleR1LowerComposite j j' π πY hsq hπY K' =
    etaleR1LowerComposite j j' π πY hsq hπY K ≫ (etaleGamma U).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) := by
  let a' := (etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.map a
  have := etaleR1DirectImage_unit_isIso πY hπY
    ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)
  have := etaleR1DirectImage_unit_isIso πY hπY
    ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K')
  have h1 := (etaleLeray πY).inv.naturality (DerivedCategory.Plus.Q.map a')
  have h2 := (etaleDirectImage πY AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality a'
  have h3 := (etaleR1PushSquareComplexIso j j' π πY hsq).hom.naturality a
  have h4 := (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality
    ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map a)
  have h5 := (etaleLeray j).hom.naturality (DerivedCategory.Plus.Q.map
    ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map a))
  dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2 h3 h4 h5
  have h2' : (etaleDirectImage πY AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map a') ≫
        inv ((etaleDirectImage πY AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K')) =
      inv ((etaleDirectImage πY AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
        DerivedCategory.Plus.Q.map ((etaleDirectImage πY AddCommGrpCat.{u}).mapCochainComplexPlus.map a') := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have inner : (etaleDirectImage πY AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map a') ≫
      inv ((etaleDirectImage πY AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K')) ≫
      DerivedCategory.Plus.Q.map ((etaleR1PushSquareComplexIso j j' π πY hsq).hom.app K') ≫
      (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K') =
      inv ((etaleDirectImage πY AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
      DerivedCategory.Plus.Q.map ((etaleR1PushSquareComplexIso j j' π πY hsq).hom.app K) ≫
      (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) := by
    rw [reassoc_of% h2', ← DerivedCategory.Plus.Q.map_comp_assoc, h3,
      DerivedCategory.Plus.Q.map_comp_assoc, h4]
  have e1 := congrArg (etaleGamma Y).rightDerivedFunctorPlus.map inner
  simp only [Functor.map_comp] at e1
  dsimp only [etaleR1LowerComposite]
  rw [reassoc_of% h1, reassoc_of% e1, h5]
  simp only [Category.assoc]

/-- **The comparison on complexes.** The upper and lower composites agree on every
bounded-below complex. -/
theorem etaleR1UpperComposite_eq_lower
    (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (K : CochainComplex.Plus (EtaleAb U')) :
    etaleR1UpperComposite j' π hπ K = etaleR1LowerComposite j j' π πY hsq hπY K := by
  obtain ⟨n, hn⟩ := K.2
  obtain ⟨I, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let L := (InjectiveObject.ι (EtaleAb U')).mapCochainComplexPlus.obj I
  have hI : IsIso ((etaleGamma Y').rightDerivedFunctorPlusUnit.app
      ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj L)) := by
    let JI : InjectiveObject (EtaleAb U') ⥤ InjectiveObject (EtaleAb Y') :=
      ObjectProperty.lift _ (InjectiveObject.ι _ ⋙ etaleDirectImage j' AddCommGrpCat.{u})
        (fun I => etaleDirectImage_injective j' I.obj I.property)
    change IsIso ((etaleGamma Y').rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι (EtaleAb Y')).mapCochainComplexPlus.obj (JI.mapCochainComplexPlus.obj I)))
    infer_instance
  have hL : etaleR1UpperComposite j' π hπ L = etaleR1LowerComposite j j' π πY hsq hπY L := by
    rw [← cancel_epi ((etaleGamma Y').rightDerivedFunctorPlusUnit.app
      ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj L)),
      etaleR1UpperComposite_fac, etaleR1LowerComposite_fac, etaleR1Underived_eq]
  have hT : IsIso ((etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map a))) := by
    have := etaleR1DirectImage_preservesFiniteColimits π hπ
    have : QuasiIso a.hom := ha
    have : IsIso (DerivedCategory.Plus.Q.map
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) := by
      apply Localization.inverts _ (CochainComplex.Plus.quasiIso (EtaleAb U))
      rw [CochainComplex.Plus.quasiIso_iff]
      change QuasiIso (((etaleDirectImage π AddCommGrpCat.{u}).mapHomologicalComplex _).map a.hom)
      infer_instance
    infer_instance
  rw [← cancel_mono ((etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map a))),
    ← etaleR1UpperComposite_naturality, ← etaleR1LowerComposite_naturality, hL]

end Comparison

section SheafLevel

variable {U' U Y' Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (j' : U' ⟶ Y')
  [IsOpenImmersion j'] (π : U' ⟶ U) (πY : Y' ⟶ Y) (hsq : j' ≫ πY = π ≫ j)

/-- **Shapiro isomorphism on `Y`.**
`RΓ(Y', j'_* G) ≅ RΓ(Y, RπY_* j'_* G) ≅ RΓ(Y, πY_* j'_* G) ≅ RΓ(Y, j_* π_* G)`: the Leray
isomorphism of `πY`, exactness of `πY_*` and the identification `πY_* j'_* ≅ j_* π_*`. -/
def etaleR1ShapiroY (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (G : EtaleAb U') :
    (etaleGamma Y').rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y' ((etaleDirectImage j' AddCommGrpCat.{u}).obj G))) ≅
      (etaleGamma Y).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y ((etaleDirectImage j AddCommGrpCat.{u}).obj
          ((etaleDirectImage π AddCommGrpCat.{u}).obj G)))) :=
  have := etaleR1DirectImage_unit_isIso πY hπY
    ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj (etaleSheafInDegreeZero U' G))
  (etaleGamma Y').rightDerivedFunctorPlus.mapIso
      (DerivedCategory.Plus.Q.mapIso (etaleDirectImageDegreeZeroIso j' G).symm) ≪≫
    (etaleLeray πY).symm.app _ ≪≫
    (etaleGamma Y).rightDerivedFunctorPlus.mapIso
      ((asIso ((etaleDirectImage πY AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj
            (etaleSheafInDegreeZero U' G)))).symm ≪≫
        DerivedCategory.Plus.Q.mapIso ((etaleR1PushSquareComplexIso j j' π πY hsq).app
          (etaleSheafInDegreeZero U' G)) ≪≫
        DerivedCategory.Plus.Q.mapIso ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.mapIso
          (etaleDirectImageDegreeZeroIso π G)) ≪≫
        DerivedCategory.Plus.Q.mapIso (etaleDirectImageDegreeZeroIso j
          ((etaleDirectImage π AddCommGrpCat.{u}).obj G)))

/-- **R2: the Shapiro isomorphisms intertwine the first maps of the K16 sequences.** -/
theorem etaleR1Shapiro_globalArrow
    (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms) (G : EtaleAb U') :
    etaleK16GlobalArrow j' G ≫ (etaleR1Shapiro π hπ G).hom =
      (etaleR1ShapiroY j j' π πY hsq hπY G).hom ≫
        etaleK16GlobalArrow j ((etaleDirectImage π AddCommGrpCat.{u}).obj G) := by
  have key := etaleR1UpperComposite_eq_lower j j' π πY hsq hπ hπY (etaleSheafInDegreeZero U' G)
  have := etaleR1DirectImage_unit_isIso π hπ (etaleSheafInDegreeZero U' G)
  have := etaleR1DirectImage_unit_isIso πY hπY
    ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj (etaleSheafInDegreeZero U' G))
  have hu := (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality
    (etaleDirectImageDegreeZeroIso π G).hom
  have hl := (etaleLeray j).hom.naturality (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).hom)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hu hl
  have e1 : (etaleGamma Y').rightDerivedFunctorPlus.map (etaleLocalizationArrow j' G) =
      (etaleGamma Y').rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso j' G).inv) ≫
      (etaleGamma Y').rightDerivedFunctorPlus.map
        ((etaleDirectImage j' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          (etaleSheafInDegreeZero U' G)) :=
    (congrArg (etaleGamma Y').rightDerivedFunctorPlus.map
      (rfl : etaleLocalizationArrow j' G = DerivedCategory.Plus.Q.map
        (etaleDirectImageDegreeZeroIso j' G).inv ≫
        (etaleDirectImage j' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          (etaleSheafInDegreeZero U' G))).trans (Functor.map_comp _ _ _)
  have e3 : (etaleGamma Y).rightDerivedFunctorPlus.map
        (etaleLocalizationArrow j ((etaleDirectImage π AddCommGrpCat.{u}).obj G)) =
      (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleDirectImageDegreeZeroIso j ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).inv) ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          (etaleSheafInDegreeZero U ((etaleDirectImage π AddCommGrpCat.{u}).obj G))) :=
    (congrArg (etaleGamma Y).rightDerivedFunctorPlus.map
      (rfl : etaleLocalizationArrow j ((etaleDirectImage π AddCommGrpCat.{u}).obj G) =
        DerivedCategory.Plus.Q.map
          (etaleDirectImageDegreeZeroIso j ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).inv ≫
        (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          (etaleSheafInDegreeZero U ((etaleDirectImage π AddCommGrpCat.{u}).obj G)))).trans
      (Functor.map_comp _ _ _)
  have inner2 : DerivedCategory.Plus.Q.map ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleDirectImageDegreeZeroIso π G).hom) ≫
      DerivedCategory.Plus.Q.map
        (etaleDirectImageDegreeZeroIso j ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).hom ≫
      DerivedCategory.Plus.Q.map
        (etaleDirectImageDegreeZeroIso j ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).inv ≫
      (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero U ((etaleDirectImage π AddCommGrpCat.{u}).obj G)) =
      (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj (etaleSheafInDegreeZero U' G)) ≫
      (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).hom) := by
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, Category.comp_id]
    exact hu
  have e4 := congrArg (etaleGamma Y).rightDerivedFunctorPlus.map inner2
  simp only [Functor.map_comp] at e4
  have hupper : etaleK16GlobalArrow j' G ≫ (etaleR1Shapiro π hπ G).hom =
      (etaleGamma Y').rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso j' G).inv) ≫
      etaleR1UpperComposite j' π hπ (etaleSheafInDegreeZero U' G) ≫
      (etaleGamma U).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).hom) := by
    dsimp only [etaleK16GlobalArrow, etaleR1Shapiro, etaleR1UpperComposite]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_inv,
      Category.assoc, Functor.map_comp]
    rw [e1]
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have hlower : (etaleR1ShapiroY j j' π πY hsq hπY G).hom ≫
        etaleK16GlobalArrow j ((etaleDirectImage π AddCommGrpCat.{u}).obj G) =
      (etaleGamma Y').rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso j' G).inv) ≫
      etaleR1LowerComposite j j' π πY hsq hπY (etaleSheafInDegreeZero U' G) ≫
      (etaleGamma U).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).hom) := by
    dsimp only [etaleK16GlobalArrow, etaleR1ShapiroY, etaleR1LowerComposite]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_inv,
      Category.assoc, Functor.map_comp]
    rw [e3]
    have hX := e4 =≫ (etaleLeray j).hom.app (DerivedCategory.Plus.Q.obj
      (etaleSheafInDegreeZero U ((etaleDirectImage π AddCommGrpCat.{u}).obj G)))
    simp only [Category.assoc] at hX
    rw [hl] at hX
    exact congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t)
      ((congrArg (fun t => _ ≫ _ ≫ t) (Category.assoc _ _ _)).trans hX)
  rw [hupper, hlower, key]

end SheafLevel

end ZInQ.Manuscript.RC.KatoSupport
