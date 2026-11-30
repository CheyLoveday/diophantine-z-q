module

public import ZInQKernel.Contrib.OneProof.KatoEtaleOpenSupport
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-! Derived global sections of the actual small étale direct image. The
comparison uses the given site maps and the right-derived units. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance (X : Scheme.{u}) : HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} := HasDerivedCategory.standard _

/-- Sections over the terminal object of the small étale site. -/
def etaleGamma (X : Scheme.{u}) : EtaleAb X ⥤ AddCommGrpCat.{u} :=
  (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (Opposite.op (⊤_ X.Etale))

instance etaleGamma_additive (X : Scheme.{u}) : (etaleGamma X).Additive where
  map_add := by intros; rfl

/-- Ordinary global sections of the direct image: evaluate the original
sheaf on the pullback of the terminal étale neighborhood. -/
def etaleDirectImageGammaIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    etaleDirectImage f AddCommGrpCat.{u} ⋙ etaleGamma Y ≅ etaleGamma X := by
  let _ : PreservesFiniteLimits (etaleBaseChange f) :=
    MorphismProperty.Over.instPreservesFiniteLimitsTopPullback (P := @Etale) f
  let e : (etaleBaseChange f).obj (⊤_ Y.Etale) ≅ ⊤_ X.Etale :=
    PreservesTerminal.iso (etaleBaseChange f)
  refine NatIso.ofComponents (fun F => F.obj.mapIso e.op.symm) ?_
  intro F G a
  exact (a.hom.naturality e.inv.op).symm

/-- Derived global sections on the bounded-below small étale category. -/
def etaleDerivedGamma (X : Scheme.{u}) :
    DerivedCategory.Plus (EtaleAb X) ⥤ DerivedCategory.Plus AddCommGrpCat.{u} :=
  (etaleGamma X).rightDerivedFunctorPlus

section DerivedComposition

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]
  (J : A ⥤ B) (P : B ⥤ C) [J.Additive] [P.Additive]

/-- The comparison between the bounded-below chain-map functors uses the
ordinary composition comparison in every degree. -/
def mapPlusComp : J.mapCochainComplexPlus ⋙ P.mapCochainComplexPlus ≅
    (J ⋙ P).mapCochainComplexPlus := by
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ P)) (ComplexShape.up ℤ)
  refine NatIso.ofComponents (fun K => (CochainComplex.Plus.fullyFaithfulι C).preimageIso (e.app K.obj)) ?_
  intro X Y f
  apply (CochainComplex.Plus.fullyFaithfulι C).map_injective
  exact e.hom.naturality f.hom

def derivedCompUnit :
    (J ⋙ P).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus) :=
  (isoWhiskerRight (mapPlusComp J P).symm _).hom ≫ (Functor.associator _ _ _).hom ≫
    whiskerLeft _ P.rightDerivedFunctorPlusUnit ≫ (Functor.associator _ _ _).inv ≫
    whiskerRight J.rightDerivedFunctorPlusUnit _ ≫ (Functor.associator _ _ _).hom

/-- The composed right-derived units give the right-derived composition
when the first underived functor takes injectives to injectives. -/
def rightDerivedPlusCompIsoOfInjective (hJ : ∀ I : A, Injective I → Injective (J.obj I)) :
    (J ⋙ P).rightDerivedFunctorPlus ≅ J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus := by
  let β := derivedCompUnit J P
  let _ : (J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus).IsRightDerivedFunctor β
      (CochainComplex.Plus.quasiIso A) := by
    apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus (J ⋙ P)).isRightDerivedFunctor_of_isIso
    intro I
    let JI : InjectiveObject A ⥤ InjectiveObject B :=
      ObjectProperty.lift _ (InjectiveObject.ι A ⋙ J) (fun I => hJ I.obj I.property)
    let L := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
    let _ : IsIso (P.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj L)) := by
      change IsIso (P.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι B).mapCochainComplexPlus.obj
        (JI.mapCochainComplexPlus.obj I)))
      infer_instance
    change IsIso (β.app L)
    dsimp only [β, derivedCompUnit, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
    infer_instance
  exact Functor.rightDerivedUnique (J ⋙ P).rightDerivedFunctorPlus _
    (J ⋙ P).rightDerivedFunctorPlusUnit β (CochainComplex.Plus.quasiIso A)

end DerivedComposition

/-- Leray's derived composition for this actual open immersion. The
comparison is obtained by deriving the ordinary evaluation isomorphism
and comparing the canonical units on termwise injectives. -/
def etaleDerivedDirectImageGammaIso {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    etaleDerivedDirectImage j ⋙ etaleDerivedGamma Y ≅ etaleDerivedGamma X := by
  let J := etaleDirectImage j AddCommGrpCat.{u}
  let P := etaleGamma Y
  let e := etaleDirectImageGammaIso j
  let i := rightDerivedPlusCompIsoOfInjective J P (etaleDirectImage_injective_of_etale j)
  let ec : (J ⋙ P).mapCochainComplexPlus ≅ (etaleGamma X).mapCochainComplexPlus :=
    { hom := e.hom.mapCochainComplexPlus
      inv := e.inv.mapCochainComplexPlus
      hom_inv_id := by rw [← NatTrans.mapCochainComplexPlus_comp, Iso.hom_inv_id,
        NatTrans.mapCochainComplexPlus_id]
      inv_hom_id := by rw [← NatTrans.mapCochainComplexPlus_comp, Iso.inv_hom_id,
        NatTrans.mapCochainComplexPlus_id] }
  exact i.symm ≪≫ Functor.rightDerivedNatIso (J ⋙ P).rightDerivedFunctorPlus
    (etaleGamma X).rightDerivedFunctorPlus (J ⋙ P).rightDerivedFunctorPlusUnit
    (etaleGamma X).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso (EtaleAb X))
    (isoWhiskerRight ec DerivedCategory.Plus.Q)

open CategoryTheory.Pretriangulated in
/-- Apply derived sections to the actual arithmetic localization triangle.
Only the middle object is changed by the canonical evaluation isomorphism.
The boundary object and the connecting map come from the original triangle. -/
def etaleGlobalLocalizationTriangle {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (F : EtaleAb X)
    {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : (etaleDerivedDirectImage j).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Y
      ((etaleDirectImage j AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧) :
    Triangle (DerivedCategory.Plus AddCommGrpCat.{u}) := by
  let R := etaleDerivedGamma Y
  let T := Triangle.mk (etaleLocalizationArrow j F) g h
  let _ : R.CommShift ℤ := by dsimp [R, etaleDerivedGamma]; infer_instance
  let V := R.mapTriangle.obj T
  let e := (etaleDerivedDirectImageGammaIso j).app
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))
  exact Triangle.mk (R.map (etaleLocalizationArrow j F) ≫ e.hom) (e.inv ≫ R.map g) V.mor₃

open CategoryTheory.Pretriangulated in
/-- The constructed global localization sequence is a distinguished triangle. -/
theorem etaleGlobalLocalization_triangle {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (F : EtaleAb X)
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _) :
    etaleGlobalLocalizationTriangle j F g h ∈ distTriang _ := by
  let R := etaleDerivedGamma Y
  let T := Triangle.mk (etaleLocalizationArrow j F) g h
  let _ : R.CommShift ℤ := by dsimp [R, etaleDerivedGamma]; infer_instance
  let _ : R.IsTriangulated := by dsimp [R, etaleDerivedGamma]; infer_instance
  let V := R.mapTriangle.obj T
  let e := (etaleDerivedDirectImageGammaIso j).app
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))
  refine isomorphic_distinguished V (R.map_distinguished T hT) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_
  · change (R.map (etaleLocalizationArrow j F) ≫ e.hom) ≫ e.inv =
      𝟙 _ ≫ R.map (etaleLocalizationArrow j F)
    simp
  · change (e.inv ≫ R.map g) ≫ 𝟙 _ = e.inv ≫ R.map g
    simp
  · simp [etaleGlobalLocalizationTriangle, V, T, R]

end ZInQ.Manuscript.RC.KatoSupport
