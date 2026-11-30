module

public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedNeighborhoodStalk
public import ZInQKernel.Contrib.OneProof.SheafCohomologyPresheafResolution
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-! The stalk formula for the cohomology sheaves of `Rj_*`, restated with Mathlib's
sheaf cohomology presheaf: at a geometric point `s` of `X`, the stalk of
`H^q(Rj_* F)` is the colimit over étale neighborhoods `V` of `s` of
`(F.cohomologyPresheaf q).obj (op (V ×_X U))`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  HasDerivedCategory.standard _

variable {X U : Scheme.{u}}

/-- A bounded below complex of injective étale sheaves is K-injective. -/
scoped instance etaleInjectivePlus_isKInjective
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}))) :
    ((InjectiveObject.ι _).mapCochainComplexPlus.obj K).obj.IsKInjective := by
  obtain ⟨d, hd⟩ := ((InjectiveObject.ι _).mapCochainComplexPlus.obj K).property
  have : ∀ n : ℤ, Injective (((InjectiveObject.ι _).mapCochainComplexPlus.obj K).obj.X n) :=
    fun n => (K.obj.X n).property
  exact CochainComplex.isKInjective_of_injective _ d

/-- The underlying map `F[0] ⟶ I^•` of complexes of an injective resolution. -/
abbrev etaleResolutionHom (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj K) :
    (CochainComplex.singleFunctor (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) 0).obj F ⟶
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj K).obj :=
  i.hom

lemma etaleResolutionHom_quasiIso (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) : QuasiIso (etaleResolutionHom F K i) :=
  hi

/-- The presheaf `P_q` of the stalk formula is the presheaf
`V ↦ (F.cohomologyPresheaf q).obj (op (V ×_X U))` on `X_et`, naturally in `V`. -/
def etaleDirectImageSectionsHomologyIsoCohomologyPresheaf (j : U ⟶ X)
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) (q : ℕ) :
    etaleDirectImageSectionsHomology j ((InjectiveObject.ι _).mapCochainComplexPlus.obj K) q ≅
      (etaleBaseChange j).op ⋙ F.cohomologyPresheaf q :=
  haveI := etaleResolutionHom_quasiIso F K i hi
  (((sheafPresheafComplex ((InjectiveObject.ι _).mapCochainComplexPlus.obj K).obj).sc
      q).mapHomologyIso
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (etaleBaseChange j).op) :) ≪≫
    Functor.isoWhiskerLeft (etaleBaseChange j).op
      (sheafHomologyPresheafIsoCohomologyPresheaf F _ (etaleResolutionHom F K i) q)

/-- The identification of the colimit diagrams of the stalk formula, over the category
of étale neighborhoods `(V, v)` of `s`: natural in `(V, v)`. -/
def etaleStalkDiagramIsoCohomologyPresheaf (j : U ⟶ X)
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) (q : ℕ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    (Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙
        etaleDirectImageSectionsHomology j ((InjectiveObject.ι _).mapCochainComplexPlus.obj K) q ≅
      (Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙
        (etaleBaseChange j).op ⋙ F.cohomologyPresheaf q :=
  Functor.isoWhiskerLeft _ (etaleDirectImageSectionsHomologyIsoCohomologyPresheaf j F K i hi q)

/-- **Stalk formula with Mathlib's sheaf cohomology.** For a geometric point
`s : Spec Ω ⟶ X` (`Ω` separably closed), the stalk at `s` of the `q`-th cohomology
sheaf of `Rj_* F` is the colimit, over étale neighborhoods `(V, v)` of `s`, of
`(F.cohomologyPresheaf q).obj (op (V ×_X U))`, where `V ×_X U = (etaleBaseChange j).obj V`.
The injective resolution `F[0] ⟶ I^•` is only used to construct the isomorphism. -/
def etaleDerivedDirectImageStalkIsoColimitCohomologyPresheaf (j : U ⟶ X)
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (K : CochainComplex.Plus (InjectiveObject (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})))
    (i : etaleSheafInDegreeZero U F ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj K)
    (hi : CochainComplex.Plus.quasiIso _ i) (q : ℕ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    (Scheme.pointSmallEtale s).sheafFiber.obj
        ((DerivedCategory.Plus.homologyFunctor _ q).obj
          ((etaleDerivedDirectImage j).obj
            (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)))) ≅
      colimit ((Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙
        (etaleBaseChange j).op ⋙ F.cohomologyPresheaf q) :=
  etaleDerivedDirectImageStalkIso j F K i hi q s ≪≫
    HasColimit.isoOfNatIso (etaleStalkDiagramIsoCohomologyPresheaf j F K i hi q s)

/-- The stalk formula of `etaleDerivedDirectImageStalkIsoColimitCohomologyPresheaf`, with
the injective resolution chosen by `etaleSheaf_exists_injectiveResolution`; its statement
does not mention any resolution. -/
def etaleDerivedDirectImageStalkIsoColimitCohomologyPresheaf' (j : U ⟶ X)
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    (Scheme.pointSmallEtale s).sheafFiber.obj
        ((DerivedCategory.Plus.homologyFunctor _ q).obj
          ((etaleDerivedDirectImage j).obj
            (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)))) ≅
      colimit ((Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙
        (etaleBaseChange j).op ⋙ F.cohomologyPresheaf q) :=
  etaleDerivedDirectImageStalkIsoColimitCohomologyPresheaf j F
    (etaleSheaf_exists_injectiveResolution F).choose
    (etaleSheaf_exists_injectiveResolution F).choose_spec.choose
    (etaleSheaf_exists_injectiveResolution F).choose_spec.choose_spec q s

end ZInQ.Manuscript.RC.KatoSupport
