module

public import ZInQKernel.Contrib.OneProof.KatoEtaleLerayDerived

/-! The local square at one trait: from the global localization triangle on `Y`
to the localization triangle on `T`, the second arrows commute with restriction
of derived sections, `RΓ(U, F) → RΓ(TU, tU^* F)`, on the second objects and
`RΓ(Y, B) → RΓ(T, t^* B) → RΓ(T, B_T)` on the third objects. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
  CategoryTheory.Pretriangulated

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- The degree-zero comparison for an inverse image. -/
def etaleInverseImageDegreeZeroIso {X Y : Scheme.{u}} (f : X ⟶ Y) (F : EtaleAb Y) :
    (etaleInverseImage f).mapCochainComplexPlus.obj (etaleSheafInDegreeZero Y F) ≅
      etaleSheafInDegreeZero X ((etaleInverseImage f).obj F) :=
  (CochainComplex.Plus.fullyFaithfulι _).preimageIso
    (((etaleInverseImage f).mapCochainComplexSingleFunctor 0).app F)

/-- The localization triangle with first arrow the unit `f_*(F[0]) ⟶ Rf_*(F[0])`,
obtained from one on the localization arrow. -/
theorem etaleUnitTriangle_distinguished {X Y : Scheme.{u}} (f : X ⟶ Y) (F : EtaleAb X)
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hΔ : Triangle.mk (etaleLocalizationArrow f F) g h ∈ distTriang _) :
    Triangle.mk ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero X F)) g
      (h ≫ (shiftFunctor _ (1 : ℤ)).map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso f F).inv)) ∈ distTriang _ := by
  refine isomorphic_distinguished _ hΔ _ (Triangle.isoMk _ _
    (DerivedCategory.Plus.Q.mapIso (etaleDirectImageDegreeZeroIso f F)) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_)
  · dsimp only [Triangle.mk, Iso.refl_hom, Functor.mapIso_hom, etaleLocalizationArrow,
      etaleDirectImageToDerived, Functor.comp_obj]
    exact (Category.comp_id _).trans
      ((DerivedCategory.Plus.Q.mapIso (etaleDirectImageDegreeZeroIso f F)).hom_inv_id_assoc _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · dsimp only [Triangle.mk, Iso.refl_hom, Functor.mapIso_hom, Functor.comp_obj]
    exact (Category.assoc _ _ _).trans ((congrArg (fun x => h ≫ x)
      ((shiftFunctor _ (1 : ℤ)).mapIso
        (DerivedCategory.Plus.Q.mapIso (etaleDirectImageDegreeZeroIso f F))).inv_hom_id).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

variable {TU U T Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (t : T ⟶ Y)
  (jT : TU ⟶ T) [IsOpenImmersion jT] (tU : TU ⟶ U) (hsq : jT ≫ t = tU ≫ j)

/-- First-object comparison on the trait. -/
def etaleTraitIso₁ (F : EtaleAb U) :
    DerivedCategory.Plus.Q.obj ((etaleDirectImage jT AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        ((etaleInverseImage tU).mapCochainComplexPlus.obj (etaleSheafInDegreeZero U F))) ≅
      DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero T
        ((etaleDirectImage jT AddCommGrpCat.{u}).obj ((etaleInverseImage tU).obj F))) :=
  DerivedCategory.Plus.Q.mapIso ((etaleDirectImage jT AddCommGrpCat.{u}).mapCochainComplexPlus.mapIso
    (etaleInverseImageDegreeZeroIso tU F) ≪≫
      etaleDirectImageDegreeZeroIso jT ((etaleInverseImage tU).obj F))

/-- Second-object comparison on the trait. -/
def etaleTraitIso₂ (F : EtaleAb U) :
    (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj ((etaleInverseImage tU).mapCochainComplexPlus.obj
          (etaleSheafInDegreeZero U F))) ≅
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero TU ((etaleInverseImage tU).obj F))) :=
  (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.mapIso
    (DerivedCategory.Plus.Q.mapIso (etaleInverseImageDegreeZeroIso tU F))

omit [IsOpenImmersion jT] in
/-- The trait's localization triangle, transported to first arrow the unit at
`tU^*(F[0])`. -/
theorem etaleTraitUnitTriangle_distinguished (F : EtaleAb U)
    {BT : DerivedCategory.Plus (EtaleAb T)} (gT : _ ⟶ BT) (hT : BT ⟶ _)
    (hΔT : Triangle.mk (etaleLocalizationArrow jT ((etaleInverseImage tU).obj F)) gT hT ∈
      distTriang _) :
    Triangle.mk ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleInverseImage tU).mapCochainComplexPlus.obj (etaleSheafInDegreeZero U F)))
      ((etaleTraitIso₂ jT tU F).hom ≫ gT)
      (hT ≫ (shiftFunctor _ (1 : ℤ)).map (etaleTraitIso₁ jT tU F).inv) ∈ distTriang _ := by
  refine isomorphic_distinguished _ hΔT _ (Triangle.isoMk _ _
    (etaleTraitIso₁ jT tU F) (etaleTraitIso₂ jT tU F) (Iso.refl _) ?_ ?_ ?_)
  · have hn := (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality
      (etaleInverseImageDegreeZeroIso tU F).hom
    dsimp only [Functor.comp_map, Functor.comp_obj] at hn
    dsimp only [Triangle.mk, etaleTraitIso₁, etaleTraitIso₂, etaleLocalizationArrow,
      etaleDirectImageToDerived, Functor.mapIso_hom, Iso.trans_hom, Functor.comp_obj]
    refine hn.symm.trans ?_
    erw [Functor.map_comp, Category.assoc]
    exact congrArg (fun x => _ ≫ x) ((DerivedCategory.Plus.Q.mapIso
      (etaleDirectImageDegreeZeroIso jT ((etaleInverseImage tU).obj F))).hom_inv_id_assoc _).symm
  · exact Category.comp_id _
  · dsimp only [Triangle.mk, Iso.refl_hom, Functor.comp_obj]
    exact (Category.assoc _ _ _).trans ((congrArg (fun x => hT ≫ x)
      ((shiftFunctor _ (1 : ℤ)).mapIso (etaleTraitIso₁ jT tU F)).inv_hom_id).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The second arrow of the global localization triangle, with the Leray
isomorphism and derived sections in their underived form. -/
theorem etaleGlobalLocalizationTriangle_mor₂ {X Y' : Scheme.{u}} (j' : X ⟶ Y') [IsOpenImmersion j']
    (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y')} (g : _ ⟶ B) (h : B ⟶ _) :
    (etaleGlobalLocalizationTriangle j' F g h).mor₂ =
      (etaleLeray j').inv.app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) ≫
        (etaleGamma Y').rightDerivedFunctorPlus.map g := rfl

/-- The base-change morphism from `t^*` of the global triangle to the trait triangle. -/
def etaleLocalBaseChangeTriangleHom (F : EtaleAb U) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hΔ : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
    {BT : DerivedCategory.Plus (EtaleAb T)} (gT : _ ⟶ BT) (hT : BT ⟶ _)
    (hΔT : Triangle.mk (etaleLocalizationArrow jT ((etaleInverseImage tU).obj F)) gT hT ∈
      distTriang _) :=
  etaleBaseChangeTriangleHom j t jT tU hsq (etaleSheafInDegreeZero U F) g
    (h ≫ (shiftFunctor _ (1 : ℤ)).map
      (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso j F).inv))
    (etaleUnitTriangle_distinguished j F g h hΔ)
    ((etaleTraitIso₂ jT tU F).hom ≫ gT)
    (hT ≫ (shiftFunctor _ (1 : ℤ)).map (etaleTraitIso₁ jT tU F).inv)
    (etaleTraitUnitTriangle_distinguished jT tU F gT hT hΔT)

/-- Restriction of derived sections `RΓ(U, F) → RΓ(TU, tU^* F)`. -/
def etaleLocalSquareHom₂ (F : EtaleAb U) :
    (etaleGamma U).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)) ⟶
      (etaleGamma TU).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero TU ((etaleInverseImage tU).obj F))) :=
  (etaleDerivedPullbackSections tU).app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)) ≫
    (etaleGamma TU).rightDerivedFunctorPlus.map
      (inv ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero U F)) ≫
        DerivedCategory.Plus.Q.map (etaleInverseImageDegreeZeroIso tU F).hom)

/-- `RΓ(Y, B) → RΓ(T, t^* B) → RΓ(T, B_T)`. -/
def etaleLocalSquareHom₃ (F : EtaleAb U) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hΔ : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
    {BT : DerivedCategory.Plus (EtaleAb T)} (gT : _ ⟶ BT) (hT : BT ⟶ _)
    (hΔT : Triangle.mk (etaleLocalizationArrow jT ((etaleInverseImage tU).obj F)) gT hT ∈
      distTriang _) :
    (etaleGamma Y).rightDerivedFunctorPlus.obj B ⟶ (etaleGamma T).rightDerivedFunctorPlus.obj BT :=
  (etaleDerivedPullbackSections t).app B ≫
    (etaleGamma T).rightDerivedFunctorPlus.map
      (etaleLocalBaseChangeTriangleHom j t jT tU hsq F g h hΔ gT hT hΔT).hom₃

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
/-- The local square, in the underived form: restriction of derived sections
intertwines the second arrows of the global and trait localization triangles. -/
theorem etaleLocalSquare_comm' (F : EtaleAb U) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)) ⟶ B) (h : B ⟶ _)
    (hΔ : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
    {BT : DerivedCategory.Plus (EtaleAb T)}
    (gT : (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero TU ((etaleInverseImage tU).obj F))) ⟶ BT)
    (hT : BT ⟶ _)
    (hΔT : Triangle.mk (etaleLocalizationArrow jT ((etaleInverseImage tU).obj F)) gT hT ∈
      distTriang _) :
    (etaleLeray j).inv.app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)) ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map g ≫
        etaleLocalSquareHom₃ j t jT tU hsq F g h hΔ gT hT hΔT =
      etaleLocalSquareHom₂ tU F ≫
        (etaleLeray jT).inv.app (DerivedCategory.Plus.Q.obj
          (etaleSheafInDegreeZero TU ((etaleInverseImage tU).obj F))) ≫
        (etaleGamma T).rightDerivedFunctorPlus.map gT := by
  let K := etaleSheafInDegreeZero U F
  let φ := etaleLocalBaseChangeTriangleHom j t jT tU hsq F g h hΔ gT hT hΔT
  have hc : (etaleInverseImage t).rightDerivedFunctorPlus.map g ≫ φ.hom₃ =
      etaleBaseChangeHom₂ j t jT tU hsq K ≫ ((etaleTraitIso₂ jT tU F).hom ≫ gT) := φ.comm₂
  have h1 := etaleLerayRestriction_app j t jT tU hsq (DerivedCategory.Plus.Q.obj K)
  have h1' : (etaleLeray j).inv.app (DerivedCategory.Plus.Q.obj K) ≫
      (etaleDerivedPullbackSections t).app
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj K)) ≫
      (etaleGamma T).rightDerivedFunctorPlus.map
        ((etaleDerivedBaseChange j t jT tU hsq).app (DerivedCategory.Plus.Q.obj K)) =
      (etaleDerivedPullbackSections tU).app (DerivedCategory.Plus.Q.obj K) ≫
        (etaleLeray jT).inv.app ((etaleInverseImage tU).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj K)) := by
    rw [← h1]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hn := (etaleLeray jT).inv.naturality
    (inv ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app K) ≫
      DerivedCategory.Plus.Q.map (etaleInverseImageDegreeZeroIso tU F).hom)
  simp only [Functor.comp_map] at hn
  simp only [etaleLocalSquareHom₃, etaleLocalSquareHom₂, Category.assoc]
  rw [reassoc_of% (etaleDerivedPullbackSections_naturality t g), ← Functor.map_comp, hc,
    reassoc_of% hn]
  simp only [etaleBaseChangeHom₂, etaleTraitIso₂, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% h1']

/-- The local square on the second arrows of the global and trait localization
triangles. -/
theorem etaleLocalSquare_comm (F : EtaleAb U) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hΔ : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
    {BT : DerivedCategory.Plus (EtaleAb T)} (gT : _ ⟶ BT) (hT : BT ⟶ _)
    (hΔT : Triangle.mk (etaleLocalizationArrow jT ((etaleInverseImage tU).obj F)) gT hT ∈
      distTriang _) :
    (etaleGlobalLocalizationTriangle j F g h).mor₂ ≫
        etaleLocalSquareHom₃ j t jT tU hsq F g h hΔ gT hT hΔT =
      etaleLocalSquareHom₂ tU F ≫
        (etaleGlobalLocalizationTriangle jT ((etaleInverseImage tU).obj F) gT hT).mor₂ :=
  by
    rw [etaleGlobalLocalizationTriangle_mor₂, etaleGlobalLocalizationTriangle_mor₂]
    exact (Category.assoc _ _ _).trans (etaleLocalSquare_comm' j t jT tU hsq F g h hΔ gT hT hΔT)

end ZInQ.Manuscript.RC.KatoSupport
