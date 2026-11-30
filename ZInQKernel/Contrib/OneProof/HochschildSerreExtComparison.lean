module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Ext groups as cohomology of the derived Hom functor

Let `C` be an abelian category with enough injectives. For `X M : C` and `n : ℕ`,
we construct an additive equivalence between `Ext X M n` and the degree `n` cohomology
of the bounded below right derived functor of `Hom(X, -)` evaluated on `M` placed
in degree `0`.
-/

@[expose] public section

universe w v u

open CategoryTheory Category Limits Abelian Opposite

namespace CategoryTheory.HochschildSerreExt

section Helpers

variable {D : Type*} [Category D] [Preadditive D]

/-- Postcomposition with an isomorphism, as an additive equivalence. -/
@[simps]
def postIsoAddEquiv {Z A B : D} (e : A ≅ B) : (Z ⟶ A) ≃+ (Z ⟶ B) where
  toFun f := f ≫ e.hom
  invFun g := g ≫ e.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by simp

/-- Precomposition with the inverse of an isomorphism, as an additive equivalence. -/
@[simps]
def preIsoAddEquiv {Z A B : D} (e : A ≅ B) : (A ⟶ Z) ≃+ (B ⟶ Z) where
  toFun f := e.inv ≫ f
  invFun g := e.hom ≫ g
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by simp

end Helpers

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The complex of morphisms from `X` placed in degree zero to `I` identifies with the
complex obtained by applying `Hom(X, -)` degreewise to `I`. -/
noncomputable def homComplexSingleIso (X : C) (I : CochainComplex C ℤ) :
    CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj X) I ≅
      ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => AddEquiv.toAddCommGrpIso
      (CochainComplex.HomComplex.Cochain.fromSingleEquiv (X := X) (K := I) (zero_add i)))
    (by
      intro i j _
      ext α
      obtain ⟨f, rfl⟩ :=
        CochainComplex.HomComplex.Cochain.fromSingleMk_surjective α i (zero_add i)
      change CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add i)
          (CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add i)) ≫ I.d i j =
        CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add j)
          (CochainComplex.HomComplex.δ i j
            (CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add i)))
      rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk _ _ j j (zero_add j),
        CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk,
        CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk])

section Resolution

variable [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory AddCommGrpCat.{v}]

/-- The object `M` placed in degree `0`, as a bounded below cochain complex. -/
noncomputable def singlePlus (M : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj M, 0, inferInstance⟩

instance (M : C) : (singlePlus M).obj.IsStrictlyGE 0 := by
  dsimp [singlePlus]
  infer_instance

omit [HasDerivedCategory C] [HasDerivedCategory AddCommGrpCat.{v}] in
lemma exists_injective_resolution (M : C) :
    ∃ (L : CochainComplex.Plus (InjectiveObject C)) (_ : L.obj.IsStrictlyGE 0)
      (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L),
        CochainComplex.Plus.quasiIso C i :=
  CochainComplex.Plus.exists_quasiIso_injective _ 0

variable (X M : C) (n : ℕ) (L : CochainComplex.Plus (InjectiveObject C))

/-- Step 1: from the derived category to the homotopy category, using that the
resolution is K-injective. -/
noncomputable def derivedHomAddEquivHomotopyHom
    (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso C i) :
    (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj X) ⟶
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj M))⟦(n : ℤ)⟧) ≃+
      ((HomotopyCategory.quotient C _).obj ((CochainComplex.singleFunctor C 0).obj X) ⟶
        (HomotopyCategory.quotient C _).obj
          ((((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)⟦(n : ℤ)⟧)) :=
  haveI : QuasiIso i.hom := hi
  haveI : IsIso (DerivedCategory.Q.map i.hom) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := i.hom)).2 inferInstance
  haveI : (((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj).IsKInjective :=
    (inferInstance : CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj))
  (postIsoAddEquiv ((shiftFunctor (DerivedCategory C) (n : ℤ)).mapIso
      (asIso (DerivedCategory.Q.map i.hom)))).trans <|
  (preIsoAddEquiv ((DerivedCategory.quotientCompQhIso C).app _).symm).trans <|
  (postIsoAddEquiv ((DerivedCategory.Q.commShiftIso (n : ℤ)).symm.app _ ≪≫
      ((DerivedCategory.quotientCompQhIso C).app _).symm)).trans <|
  (AddEquiv.ofBijective (DerivedCategory.Qh.mapAddHom)
    (CochainComplex.IsKInjective.Qh_map_bijective _ _)).symm

/-- Step 2: the isomorphism `M[0] ≅ L` in the bounded below derived category. -/
noncomputable def singleIsoQ
    (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso C i) :
    (DerivedCategory.Plus.singleFunctor C 0).obj M ≅
      DerivedCategory.Plus.Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L) :=
  haveI : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) i hi
  let e : DerivedCategory.Plus.Q.obj (singlePlus M) ≅
      DerivedCategory.Plus.Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L) :=
    asIso (DerivedCategory.Plus.Q.map i)
  ObjectProperty.isoMk _ (Iso.refl _) ≪≫ e

/-- Step 3: the cohomology of `Hom(X, L)` identifies with the cohomology of the
right derived functor of `Hom(X, -)` evaluated on `M[0]`. -/
noncomputable def homologyMapIsoRightDerived
    (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso C i) :
    (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)).homology
          (n : ℤ) ≅
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).obj
        ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor C 0).obj M)) :=
  ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} (n : ℤ)).app _).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).mapIso
      (asIso ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj L))) ≪≫
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).mapIso
      ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.mapIso (singleIsoQ M L i hi).symm)

variable [HasExt.{w} C]

/-- The comparison with a fixed injective resolution `i : M[0] ⟶ L`. -/
noncomputable def extAddEquivOfResolution
    (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso C i) :
    Ext.{w} X M n ≃+ ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).obj
      ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor C 0).obj M))) :=
  Ext.homAddEquiv.trans <|
  (derivedHomAddEquivHomotopyHom X M n L i hi).trans <|
  CochainComplex.HomComplex.CohomologyClass.homAddEquiv.symm.trans <|
  (CochainComplex.HomComplex.homologyAddEquiv _ _ _).symm.trans <|
  ((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) (n : ℤ)).mapIso
    (homComplexSingleIso X _)).addCommGroupIsoToAddEquiv.trans <|
  (homologyMapIsoRightDerived X M n L i hi).addCommGroupIsoToAddEquiv

end Resolution

section Main

variable [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory AddCommGrpCat.{v}]
  [HasExt.{w} C]

/-- `Ext^n(X, M) ≅ H^n(R Hom(X, -)(M[0]))`. -/
noncomputable def extAddEquivHomologyRightDerivedHom (X M : C) (n : ℕ) :
    Ext.{w} X M n ≃+ ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).obj
      ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor C 0).obj M))) :=
  extAddEquivOfResolution X M n (exists_injective_resolution M).choose
    (exists_injective_resolution M).choose_spec.choose_spec.choose
    (exists_injective_resolution M).choose_spec.choose_spec.choose_spec

end Main

section General

variable {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]
  [EnoughInjectives C] [HasDerivedCategory C]

/-- An isomorphism of additive functors induces an isomorphism of the right derived
functors on the bounded below derived categories. -/
noncomputable def rightDerivedFunctorPlusIsoOfIso {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) : F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus where
  hom := NatTrans.rightDerivedFunctorPlus e.hom
  inv := NatTrans.rightDerivedFunctorPlus e.inv
  hom_inv_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id,
      NatTrans.rightDerivedFunctorPlus_id]
  inv_hom_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id,
      NatTrans.rightDerivedFunctorPlus_id]

variable [HasDerivedCategory AddCommGrpCat.{v}] [HasExt.{w} C]

/-- Version of `extAddEquivHomologyRightDerivedHom` for an additive functor `F`
equipped with an isomorphism `F ≅ Hom(X, -)`. -/
noncomputable def extAddEquivHomologyRightDerivedOfIso (X M : C) (n : ℕ)
    (F : C ⥤ AddCommGrpCat.{v}) [F.Additive] (e : F ≅ preadditiveCoyoneda.obj (op X)) :
    Ext.{w} X M n ≃+ ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj M))) :=
  (extAddEquivHomologyRightDerivedHom X M n).trans
    ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).mapIso
      ((rightDerivedFunctorPlusIsoOfIso e).symm.app _)).addCommGroupIsoToAddEquiv

/-- Version of `extAddEquivHomologyRightDerivedHom` stated with the module-valued
coyoneda functor composed with the forgetful functor to abelian groups. -/
noncomputable def extAddEquivHomologyRightDerivedCoyonedaObj (X M : C) (n : ℕ) :
    Ext.{w} X M n ≃+ ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).obj
      ((preadditiveCoyonedaObj X ⋙ forget₂ _ AddCommGrpCat.{v}).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor C 0).obj M))) :=
  extAddEquivHomologyRightDerivedOfIso X M n _ (Iso.refl _)

end General

end CategoryTheory.HochschildSerreExt

end
