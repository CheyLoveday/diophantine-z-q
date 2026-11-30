module

public import ZInQKernel.Contrib.OneProof.KatoEtaleRestriction
public import ZInQKernel.Contrib.OneProof.KatoEtaleClosedSections
public import Mathlib.CategoryTheory.Adjunction.Mates

/-! Base change of étale direct images along a commutative square

```
  T_U --t_U--> U
   |j_T        |j
   v           v
   T  ---t---> Y
```

The sheaf-level map `t^* j_* ⟶ j_{T*} t_U^*` is the mate of the composition
isomorphism `t_{U*}` then `j_*` versus `j_{T*}` then `t_*`. Its derived version
`t^* Rj_* ⟶ Rj_{T*} t_U^*` on bounded-below objects is induced by the derived
universal property, using that `j_*` preserves injectives. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance etaleBaseChangeDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

section DerivedComposition

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [Abelian A] [Abelian B] [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]
  (J : A ⥤ B) (P : B ⥤ C) [J.Additive] [P.Additive]

/-- The composed right-derived units, as a comparison out of the composite's
complexes. -/
def derivedCompositionUnit :
    (J ⋙ P).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus) :=
  whiskerRight (etaleRestrictionMapCochainComplexPlusCompIso J P).inv DerivedCategory.Plus.Q ≫
    (Functor.associator _ _ _).hom ≫ whiskerLeft _ P.rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫ whiskerRight J.rightDerivedFunctorPlusUnit _ ≫
    (Functor.associator _ _ _).hom

theorem derivedCompositionUnit_isRightDerived (hJ : ∀ I : A, Injective I → Injective (J.obj I)) :
    (J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (derivedCompositionUnit J P) (CochainComplex.Plus.quasiIso A) := by
  apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus (J ⋙ P)).isRightDerivedFunctor_of_isIso
  intro I
  let JI : InjectiveObject A ⥤ InjectiveObject B :=
    ObjectProperty.lift _ (InjectiveObject.ι A ⋙ J) (fun I => hJ I.obj I.property)
  let L := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
  have : IsIso (P.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj L)) := by
    change IsIso (P.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι B).mapCochainComplexPlus.obj
      (JI.mapCochainComplexPlus.obj I)))
    infer_instance
  change IsIso ((derivedCompositionUnit J P).app L)
  dsimp only [derivedCompositionUnit, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  infer_instance

/-- Derived functor of a composite whose first factor preserves injectives,
with exposed construction. -/
def derivedCompositionIso (hJ : ∀ I : A, Injective I → Injective (J.obj I)) :
    (J ⋙ P).rightDerivedFunctorPlus ≅ J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus :=
  have := derivedCompositionUnit_isRightDerived J P hJ
  Functor.rightDerivedUnique (J ⋙ P).rightDerivedFunctorPlus _
    (J ⋙ P).rightDerivedFunctorPlusUnit (derivedCompositionUnit J P) (CochainComplex.Plus.quasiIso A)

theorem derivedCompositionIso_fac (hJ : ∀ I : A, Injective I → Injective (J.obj I))
    (K : CochainComplex.Plus A) :
    (J ⋙ P).rightDerivedFunctorPlusUnit.app K ≫
      (derivedCompositionIso J P hJ).hom.app (DerivedCategory.Plus.Q.obj K) =
      (derivedCompositionUnit J P).app K := by
  have := derivedCompositionUnit_isRightDerived J P hJ
  simp [derivedCompositionIso]

end DerivedComposition

variable {TU U T Y : Scheme.{u}} (j : U ⟶ Y) (t : T ⟶ Y) (jT : TU ⟶ T) (tU : TU ⟶ U)
  (hsq : jT ≫ t = tU ≫ j)

/-- The canonical isomorphism of iterated base changes of étale schemes around
the square. -/
def etaleBaseChangeSquareIso :
    etaleBaseChange t ⋙ etaleBaseChange jT ≅ etaleBaseChange j ⋙ etaleBaseChange tU :=
  (etaleBaseChangeComp jT t).symm ≪≫ eqToIso (by rw [hsq]) ≪≫ etaleBaseChangeComp tU j

/-- The composition isomorphism of direct images around the square, as a map
`t_{U*} ⋙ j_* ⟶ j_{T*} ⋙ t_*`: on sections over `V`, restriction along the
canonical isomorphism of iterated base changes of `V`. -/
def etaleDirectImageSquare :
    etaleDirectImage tU AddCommGrpCat.{u} ⋙ etaleDirectImage j AddCommGrpCat.{u} ⟶
      etaleDirectImage jT AddCommGrpCat.{u} ⋙ etaleDirectImage t AddCommGrpCat.{u} where
  app H := (Sheaf.homEquiv).symm
    (whiskerRight (NatTrans.op (etaleBaseChangeSquareIso j t jT tU hsq).hom) H.obj)
  naturality H H' φ := by
    apply Sheaf.homEquiv.injective
    refine NatTrans.ext (funext fun V => ?_)
    exact (φ.hom.naturality ((etaleBaseChangeSquareIso j t jT tU hsq).hom.app V.unop).op).symm

@[simp] theorem etaleDirectImageSquare_app_hom_app (H : EtaleAb TU) (V : Y.Etaleᵒᵖ) :
    ((etaleDirectImageSquare j t jT tU hsq).app H).hom.app V =
      H.obj.map ((etaleBaseChangeSquareIso j t jT tU hsq).hom.app V.unop).op := rfl

/-- Sheaf-level base change `t^* j_* ⟶ j_{T*} t_U^*`: the mate of the
composition isomorphism under `t_U^* ⊣ t_{U*}` and `t^* ⊣ t_*`. -/
def etaleBaseChangeMap :
    etaleDirectImage j AddCommGrpCat.{u} ⋙ etaleInverseImage t ⟶
      etaleInverseImage tU ⋙ etaleDirectImage jT AddCommGrpCat.{u} :=
  (mateEquiv (etaleInverseImageAdjunction tU) (etaleInverseImageAdjunction t)).symm
    (etaleDirectImageSquare j t jT tU hsq)

/-- The complex-level comparison inducing the derived base change. -/
def etaleDerivedBaseChangeUnit :
    (etaleDirectImage j AddCommGrpCat.{u} ⋙ etaleInverseImage t).mapCochainComplexPlus ⋙
        DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ ((etaleInverseImage tU).rightDerivedFunctorPlus ⋙
        (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus) :=
  whiskerRight (NatTrans.mapCochainComplexPlus (etaleBaseChangeMap j t jT tU hsq))
      DerivedCategory.Plus.Q ≫
    whiskerRight (etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage tU)
      (etaleDirectImage jT AddCommGrpCat.{u})).inv DerivedCategory.Plus.Q ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft (etaleInverseImage tU).mapCochainComplexPlus
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (etaleInverseImage tU).rightDerivedFunctorPlusUnit
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom

/-- Derived base change `t^* Rj_* ⟶ Rj_{T*} t_U^*` on bounded-below objects. -/
def etaleDerivedBaseChange :
    (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
        (etaleInverseImage t).rightDerivedFunctorPlus ⟶
      (etaleInverseImage tU).rightDerivedFunctorPlus ⋙
        (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus :=
  (derivedCompositionIso (etaleDirectImage j AddCommGrpCat.{u}) (etaleInverseImage t)
      (etaleDirectImage_injective j)).inv ≫
    Functor.rightDerivedDesc _
      (etaleDirectImage j AddCommGrpCat.{u} ⋙ etaleInverseImage t).rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso (EtaleAb U)) _ (etaleDerivedBaseChangeUnit j t jT tU hsq)

/-- The derived base change, precomposed with the derived comparison for the
composite, is the complex-level base change. -/
theorem etaleDerivedBaseChange_fac (K : CochainComplex.Plus (EtaleAb U)) :
    (etaleDirectImage j AddCommGrpCat.{u} ⋙ etaleInverseImage t).rightDerivedFunctorPlusUnit.app K ≫
      (derivedCompositionIso (etaleDirectImage j AddCommGrpCat.{u})
        (etaleInverseImage t) (etaleDirectImage_injective j)).hom.app
          (DerivedCategory.Plus.Q.obj K) ≫
      (etaleDerivedBaseChange j t jT tU hsq).app (DerivedCategory.Plus.Q.obj K) =
      (etaleDerivedBaseChangeUnit j t jT tU hsq).app K := by
  dsimp only [etaleDerivedBaseChange, NatTrans.comp_app]
  rw [Iso.hom_inv_id_app_assoc]
  exact Functor.rightDerived_fac_app _ _ _ _ _ K

instance etaleInverseImage_unit_isIso {T' Y' : Scheme.{u}} (g : T' ⟶ Y')
    (K : CochainComplex.Plus (EtaleAb Y')) :
    IsIso ((etaleInverseImage g).rightDerivedFunctorPlusUnit.app K) :=
  rightDerivedFunctorPlusUnit_isIso_of_exact _ K

/-- First square of the base-change triangle morphism, on a complex `K` on `U`:
after `t^*`, the comparison `j_* K ⟶ Rj_* K` followed by derived base change is the
complex-level base change followed by the comparison for `j_T`. -/
theorem etaleDerivedBaseChange_square (K : CochainComplex.Plus (EtaleAb U)) :
    (etaleInverseImage t).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) ≫
      (etaleDerivedBaseChange j t jT tU hsq).app (DerivedCategory.Plus.Q.obj K) ≫
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (inv ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app K)) =
    inv ((etaleInverseImage t).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) ≫
      DerivedCategory.Plus.Q.map
        ((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage j AddCommGrpCat.{u})
            (etaleInverseImage t)).hom.app K ≫
          (NatTrans.mapCochainComplexPlus (etaleBaseChangeMap j t jT tU hsq)).app K ≫
          (etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage tU)
            (etaleDirectImage jT AddCommGrpCat.{u})).inv.app K) ≫
      (etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((etaleInverseImage tU).mapCochainComplexPlus.obj K) := by
  rw [IsIso.eq_inv_comp]
  have h1 := derivedCompositionIso_fac (etaleDirectImage j AddCommGrpCat.{u}) (etaleInverseImage t)
    (etaleDirectImage_injective j) K
  have h2 := etaleDerivedBaseChange_fac j t jT tU hsq K
  simp only [derivedCompositionUnit, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at h1
  have h1' : (etaleInverseImage t).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      (etaleInverseImage t).rightDerivedFunctorPlus.map
        ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) =
      DerivedCategory.Plus.Q.map ((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage j AddCommGrpCat.{u})
          (etaleInverseImage t)).hom.app K) ≫
        (etaleDirectImage j AddCommGrpCat.{u} ⋙ etaleInverseImage t).rightDerivedFunctorPlusUnit.app K ≫
        (derivedCompositionIso (etaleDirectImage j AddCommGrpCat.{u}) (etaleInverseImage t)
          (etaleDirectImage_injective j)).hom.app (DerivedCategory.Plus.Q.obj K) := by
    rw [h1, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc, h1']
  simp only [Category.assoc]
  rw [reassoc_of% h2]
  simp only [etaleDerivedBaseChangeUnit, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Category.assoc]
  rw [← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  simp only [Functor.map_comp, Category.assoc]
  erw [Category.comp_id]

section Stalks

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

/-- For an exact functor, cohomology commutes with the induced functor on
derived categories. -/
def mapDerivedCategoryHomologyIso (q : ℤ) :
    P.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B q ≅
      DerivedCategory.homologyFunctor A q ⋙ P := by
  letI L₁ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (P.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) q)
      (P.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B q) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ isoWhiskerRight P.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors B q)⟩
  letI L₂ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (HomologicalComplex.homologyFunctor A (.up ℤ) q ⋙ P)
      (DerivedCategory.homologyFunctor A q ⋙ P) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (DerivedCategory.homologyFunctorFactors A q) P⟩
  refine Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
    (P.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) q)
    (HomologicalComplex.homologyFunctor A (.up ℤ) q ⋙ P)
    (P.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B q)
    (DerivedCategory.homologyFunctor A q ⋙ P)
    (NatIso.ofComponents (fun K => by exact (K.sc q).mapHomologyIso P) ?_)
  intro K L f
  exact ShortComplex.mapHomologyIso_hom_naturality ((HomologicalComplex.shortComplexFunctor A _ q).map f) P

end Stalks

local instance etaleBaseChangeDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

/-- Stalk at the geometric point over `y` given by a separable closure of the residue field. -/
abbrev etaleStalk (T : Scheme.{u}) (y : T) : EtaleAb T ⥤ AddCommGrpCat.{u} :=
  (Scheme.pointSmallEtale (etaleResiduePoint T y)).sheafFiber

instance etaleStalk_additive (T : Scheme.{u}) (y : T) : (etaleStalk T y).Additive := by
  have : PreservesBinaryBiproducts (etaleStalk T y) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Five-lemma criterion on the closed complement: for a morphism of
distinguished triangles of étale sheaf complexes whose third terms have
cohomology sheaves vanishing on the open `T_U`, the third component is an
isomorphism once the first two are isomorphisms on all cohomology stalks at the
points outside `T_U`. -/
theorem etaleTriangleHom₃_isIso_of_stalks {TU T : Scheme.{u}} (jT : TU ⟶ T) [IsOpenImmersion jT]
    {Δ Δ' : Pretriangulated.Triangle (DerivedCategory (EtaleAb T))}
    (hΔ : Δ ∈ Pretriangulated.distinguishedTriangles)
    (hΔ' : Δ' ∈ Pretriangulated.distinguishedTriangles) (φ : Δ ⟶ Δ')
    (h₃ : ∀ q : ℤ, IsZero ((etaleOrdinaryRestriction jT AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb T) q).obj Δ.obj₃)))
    (h₃' : ∀ q : ℤ, IsZero ((etaleOrdinaryRestriction jT AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb T) q).obj Δ'.obj₃)))
    (h₁ : ∀ (q : ℤ) (y : T), y ∉ Set.range jT →
      IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map φ.hom₁)))
    (h₂ : ∀ (q : ℤ) (y : T), y ∉ Set.range jT →
      IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map φ.hom₂))) :
    IsIso φ.hom₃ := by
  apply etaleDerived_isIso_of_restriction_zero jT φ.hom₃ h₃ h₃'
  intro q y hy
  let P := etaleStalk T y
  have key : ∀ {X X' : DerivedCategory (EtaleAb T)} (f : X ⟶ X'),
      (∀ n : ℤ, IsIso (P.map ((DerivedCategory.homologyFunctor (EtaleAb T) n).map f))) →
        IsIso (P.mapDerivedCategory.map f) := by
    intro X X' f hf
    rw [DerivedCategory.isIso_iff]
    intro n
    exact (NatIso.isIso_map_iff (mapDerivedCategoryHomologyIso P n) f).mpr (hf n)
  let ψ := P.mapDerivedCategory.mapTriangle.map φ
  have i₁ : IsIso ψ.hom₁ := key φ.hom₁ (fun n => h₁ n y hy)
  have i₂ : IsIso ψ.hom₂ := key φ.hom₂ (fun n => h₂ n y hy)
  have i₃ : IsIso ψ.hom₃ := Pretriangulated.isIso₃_of_isIso₁₂ ψ
    (P.mapDerivedCategory.map_distinguished Δ hΔ) (P.mapDerivedCategory.map_distinguished Δ' hΔ')
    i₁ i₂
  have : IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      (P.mapDerivedCategory.map φ.hom₃)) := by
    change IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map ψ.hom₃)
    infer_instance
  exact (NatIso.isIso_map_iff (mapDerivedCategoryHomologyIso P q) φ.hom₃).mp this

end ZInQ.Manuscript.RC.KatoSupport
