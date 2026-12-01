module

public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedNeighborhood
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-! Cohomology sheaves and stalks of the bounded below derived direct image.

Let `j : U ⟶ X` be a map of schemes, `F` an abelian sheaf on the small étale
site of `U` and `F[0] ⟶ I^•` a quasi-isomorphism to a bounded below complex
of injective sheaves. The `q`-th cohomology sheaf of `Rj_* F` is the
sheafification of the presheaf `V ↦ H^q(Γ(V ×_X U, I^•))` on `X_et`, and its
stalk at a geometric point `s : Spec Ω ⟶ X` (`Ω` separably closed) is the
colimit of these groups over the category of étale neighborhoods of `s`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Homology of complexes commutes with a functor preserving homology. -/
def mapHomologicalComplexHomologyIso {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι) :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) :=
  (K.sc i).mapHomologyIso F

/-- The cohomology in degree `q` of the image of a bounded below complex in the
bounded below derived category is its homology. -/
def plusHomologyQIso {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (L : CochainComplex.Plus C) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor C q).obj (DerivedCategory.Plus.Q.obj L) ≅
      L.obj.homology q :=
  (DerivedCategory.homologyFunctor C q).mapIso ((DerivedCategory.Plus.QCompιIso C).app L) ≪≫
    (DerivedCategory.homologyFunctorFactors C q).app L.obj

local instance (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  HasDerivedCategory.standard _

variable {X U : Scheme.{u}}

/-- The complex of presheaves underlying a complex of étale sheaves. -/
abbrev etalePresheafComplex
    (L : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ℤ) :
    CochainComplex (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ :=
  ((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapHomologicalComplex _).obj L

/-- The complex of abelian groups `Γ(W, L^•)` of sections over `W`. -/
abbrev etaleSectionsComplex
    (L : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ℤ) (W : X.Etale) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  ((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (evaluation _ _).obj (op W)).mapHomologicalComplex _).obj L

/-- A complex of étale sheaves is the sheafification of its complex of presheaves. -/
def etaleSheafifyPresheafComplexIso
    (L : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ℤ) :
    ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (etalePresheafComplex L) ≅ L :=
  (Functor.mapHomologicalComplexCompIso
      (asIso (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).counit) _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _).app L

/-- The homology sheaf of a complex of étale sheaves is the sheafification of
the homology presheaf of the underlying complex of presheaves. -/
def etaleSheafHomologyIso
    (L : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ℤ) (q : ℤ) :
    L.homology q ≅ (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      ((etalePresheafComplex L).homology q) :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso (etaleSheafifyPresheafComplexIso L).symm ≪≫
    mapHomologicalComplexHomologyIso _ _ q

/-- Homology presheaves are computed sectionwise. -/
def etalePresheafHomologyObjIso
    (L : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ℤ) (q : ℤ)
    (W : X.Etale) :
    ((etalePresheafComplex L).homology q).obj (op W) ≅ (etaleSectionsComplex L W).homology q :=
  (mapHomologicalComplexHomologyIso ((evaluation _ _).obj (op W)) _ q).symm

/-- The presheaf `V ↦ H^q(Γ(V ×_X U, L^•))` on `X_et`, for a bounded below
complex `L` of sheaves on `U_et`: the `q`-th homology presheaf of `j_* L`. -/
abbrev etaleDirectImageSectionsHomology (j : U ⟶ X)
    (L : CochainComplex.Plus (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})) (q : ℤ) :
    X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (etalePresheafComplex
    ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj L).obj).homology q

/-- The value of that presheaf at `V` is `H^q(Γ(V ×_X U, L^•))`, where `V ×_X U`
is the actual étale base change of `V` along `j`. -/
def etaleDirectImageSectionsHomologyObjIso (j : U ⟶ X)
    (L : CochainComplex.Plus (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})) (q : ℤ)
    (V : X.Etale) :
    (etaleDirectImageSectionsHomology j L q).obj (op V) ≅
      (etaleSectionsComplex L.obj ((etaleBaseChange j).obj V)).homology q :=
  etalePresheafHomologyObjIso _ q V

/-- Every abelian sheaf on `U_et` has an injective resolution `F[0] ⟶ I^•` by a
bounded below complex of injective sheaves. -/
theorem etaleSheaf_exists_injectiveResolution (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    ∃ (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
      (i : etaleSheafInDegreeZero U F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj K),
      CochainComplex.Plus.quasiIso _ i := by
  have : (etaleSheafInDegreeZero U F).obj.IsStrictlyGE 0 :=
    inferInstanceAs (((CochainComplex.singleFunctor _ 0).obj F).IsStrictlyGE 0)
  obtain ⟨K, _, i, hi⟩ :=
    CochainComplex.Plus.exists_quasiIso_injective (etaleSheafInDegreeZero U F) 0
  exact ⟨K, i, hi⟩

/-- `Rj_* F` computed by an injective resolution `F[0] ⟶ I^•`: it is the image
of the complex `j_* I^•`. -/
def etaleDerivedDirectImageResolutionIso (j : U ⟶ X)
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) :
    (etaleDerivedDirectImage j).obj (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)) ≅
      DerivedCategory.Plus.Q.obj ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj K)) :=
  haveI := Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) i hi
  (etaleDerivedDirectImage j).mapIso (asIso (DerivedCategory.Plus.Q.map i)) ≪≫
    (asIso ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj K))).symm

/-- The `q`-th cohomology sheaf of `Rj_* F` is the sheafification of the presheaf
`V ↦ H^q(Γ(V ×_X U, I^•))`, for an injective resolution `F[0] ⟶ I^•`. -/
def etaleDerivedDirectImageCohomologyIso (j : U ⟶ X)
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor _ q).obj
        ((etaleDerivedDirectImage j).obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F))) ≅
      (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (etaleDirectImageSectionsHomology j
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj K) q) :=
  (DerivedCategory.Plus.homologyFunctor _ q).mapIso
      (etaleDerivedDirectImageResolutionIso j F K i hi) ≪≫
    plusHomologyQIso _ q ≪≫ etaleSheafHomologyIso _ q

/-- Stalk formula: at a geometric point `s : Spec Ω ⟶ X`, the stalk of the
`q`-th cohomology sheaf of `Rj_* F` is the colimit, over the category of étale
neighborhoods `(V, v)` of `s`, of the groups `H^q(Γ(V ×_X U, I^•))`. -/
def etaleDerivedDirectImageStalkIso (j : U ⟶ X)
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) (q : ℤ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    (Scheme.pointSmallEtale s).sheafFiber.obj
        ((DerivedCategory.Plus.homologyFunctor _ q).obj
          ((etaleDerivedDirectImage j).obj
            (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)))) ≅
      colimit ((Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙
        etaleDirectImageSectionsHomology j ((InjectiveObject.ι _).mapCochainComplexPlus.obj K) q) :=
  (Scheme.pointSmallEtale s).sheafFiber.mapIso
      (etaleDerivedDirectImageCohomologyIso j F K i hi q) ≪≫
    ((Scheme.pointSmallEtale s).presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}).app _

end ZInQ.Manuscript.RC.KatoSupport
