import ZInQKernel.Contrib.OneProof.HochschildSerreExtExactFunctor
import ZInQKernel.Contrib.OneProof.KatoK16HqUSheafH

/-! # The link `H^q(RΓ(F[0])) ≃ Sheaf.H F q` through an injective resolution

* `extAddEquivHomologyRightDerivedHom_eq_ofResolution`: `Ext ≅ H(R Hom)` is independent of the
  injective resolution.
* `etaleHqULiftIsoD`: the universe-lift isomorphism of the link on the derived category;
  `etaleHqEquivSheafH_apply'` unfolds the link.
* `etaleHqResolutionClass`, `etaleHqEquivSheafH_resolutionClass`: the class in `H^q(RΓ(F[0]))` attached
  to `z ∈ H^q(R Hom(ℤ, −)(L))` is sent by the link to the Ext class of `z` for the resolution `L`.
-/

noncomputable section

universe w v u

open CategoryTheory Category Limits Abelian Opposite

namespace CategoryTheory.HochschildSerreExt

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasDerivedCategory C]
  [HasDerivedCategory AddCommGrpCat.{v}] [HasExt.{w} C]

/-- The identification `Ext ≅ H(R Hom)` does not depend on the injective resolution. -/
theorem extAddEquivHomologyRightDerivedHom_eq_ofResolution (X M : C) (n : ℕ)
    (L : CochainComplex.Plus (InjectiveObject C))
    (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso C i) (x : Ext.{w} X M n) :
    extAddEquivHomologyRightDerivedHom X M n x = extAddEquivOfResolution X M n L i hi x := by
  obtain ⟨φ, hφ⟩ := exists_resolution_lift (𝟙 M)
    (exists_injective_resolution M).choose_spec.choose_spec.choose
    (exists_injective_resolution M).choose_spec.choose_spec.choose_spec i
  have h := extAddEquivOfResolution_naturality X (𝟙 M) n _
    (exists_injective_resolution M).choose_spec.choose_spec.choose_spec _ hi φ hφ x
  rw [Ext.comp_mk₀_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at h
  exact h.symm

end CategoryTheory.HochschildSerreExt

namespace ZInQ.Manuscript.RC.KatoSupport

open CategoryTheory.HochschildSerreExt ZInQ.Contrib.HochschildSerre AlgebraicGeometry

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb etaleHqDerivedAbSucc

variable (X : Scheme.{u}) (q : ℕ)

/-- `H^q(R(Γ ⋙ ULift)) ≅ ULift ∘ H^q(RΓ)` on the bounded below derived category. -/
def etaleHqULiftIsoD :
    (etaleGammaULift X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q ≅
      (etaleGamma X).rightDerivedFunctorPlus ⋙ (DerivedCategory.Plus.ι ⋙
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  Functor.isoWhiskerRight (rightDerivedPlusCompIsoOfExact (etaleGamma X)
      AddCommGrpCat.uliftFunctor.{u + 1, u}) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (rightDerivedFunctorPlusHomologyIsoOfExact AddCommGrpCat.uliftFunctor.{u + 1, u} q)

theorem etaleHqULiftIso_app (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleHqULiftIso X q).app F = (etaleHqULiftIsoD X q).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) := by
  ext : 1
  simp only [etaleHqULiftIso, etaleHqULiftIsoD, etaleSingleIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Iso.app_hom]
  refine (whisker_eq _ ?_).trans (Category.comp_id _)
  exact CategoryTheory.Functor.map_id _ _

variable {X} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
  (L : CochainComplex.Plus (InjectiveObject (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})))
  (i : HochschildSerreExt.singlePlus F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L)
  (hi : CochainComplex.Plus.quasiIso _ i)

theorem etaleHqEquivSheafH_apply'
    (y : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma X).rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)))) :
    etaleHqEquivSheafH X q F y = (extAddEquivHomologyRightDerivedHom (etaleConstZ X) F q).symm
      (((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).map
        ((HochschildSerreExt.rightDerivedFunctorPlusIsoOfIso (etaleGammaULiftCoyonedaIso X)).hom.app
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F))).hom
        (((etaleHqULiftIsoD X q).inv.app ((DerivedCategory.Plus.singleFunctor _ 0).obj F)).hom (ULift.up y))) := by
  rw [← Iso.app_inv, ← etaleHqULiftIso_app]
  rfl

/-- The derived part of the comparison: `H^q(R Hom(ℤ, −)(L)) → ULift H^q(RΓ(F[0]))`. -/
def etaleHqResolutionMapD :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).obj
      ((preadditiveCoyoneda.obj (op (etaleConstZ X))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))) ⟶
    AddCommGrpCat.uliftFunctor.{u + 1, u}.obj ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj
      (DerivedCategory.Plus.ι.obj
        ((etaleGamma X).rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)))) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map (DerivedCategory.Plus.ι.map
      ((HochschildSerreExt.rightDerivedFunctorPlusIsoOfIso (etaleGammaULiftCoyonedaIso X)).inv.app
        (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)))) ≫
    (etaleHqULiftIsoD X q).hom.app (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)) ≫
    AddCommGrpCat.uliftFunctor.{u + 1, u}.map ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      (DerivedCategory.Plus.ι.map ((etaleGamma X).rightDerivedFunctorPlus.map (singleIsoQ F L i hi).inv)))

theorem etaleHqResolutionMapD_comp :
    etaleHqResolutionMapD q F L i hi ≫
        (etaleHqULiftIsoD X q).inv.app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≫
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).map
          ((HochschildSerreExt.rightDerivedFunctorPlusIsoOfIso (etaleGammaULiftCoyonedaIso X)).hom.app
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) =
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).map
        ((preadditiveCoyoneda.obj (op (etaleConstZ X))).rightDerivedFunctorPlus.map (singleIsoQ F L i hi).inv) := by
  have n1 := (etaleHqULiftIsoD X q).hom.naturality (singleIsoQ F L i hi).inv
  have n3 := (HochschildSerreExt.rightDerivedFunctorPlusIsoOfIso (etaleGammaULiftCoyonedaIso X)).hom.naturality
    (singleIsoQ F L i hi).inv
  simp only [Functor.comp_map] at n1 n3
  have key1 : (etaleHqULiftIsoD X q).hom.app (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)) ≫
      AddCommGrpCat.uliftFunctor.{u + 1, u}.map ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
        (DerivedCategory.Plus.ι.map ((etaleGamma X).rightDerivedFunctorPlus.map (singleIsoQ F L i hi).inv))) ≫
      (etaleHqULiftIsoD X q).inv.app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map (DerivedCategory.Plus.ι.map
        ((etaleGammaULift X).rightDerivedFunctorPlus.map (singleIsoQ F L i hi).inv)) := by
    rw [← Category.assoc, ← n1, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have key2 : (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map (DerivedCategory.Plus.ι.map
      ((HochschildSerreExt.rightDerivedFunctorPlusIsoOfIso (etaleGammaULiftCoyonedaIso X)).inv.app
        (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)))) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map (DerivedCategory.Plus.ι.map
        ((etaleGammaULift X).rightDerivedFunctorPlus.map (singleIsoQ F L i hi).inv)) ≫
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).map
          ((HochschildSerreExt.rightDerivedFunctorPlusIsoOfIso (etaleGammaULiftCoyonedaIso X)).hom.app
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) =
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).map
        ((preadditiveCoyoneda.obj (op (etaleConstZ X))).rightDerivedFunctorPlus.map (singleIsoQ F L i hi).inv) := by
    have e := congrArg (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).map
      ((whisker_eq _ n3).trans (Iso.inv_hom_id_app_assoc _ _ _))
    simp only [Functor.map_comp] at e
    exact e
  unfold etaleHqResolutionMapD
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).trans ((whisker_eq _ ((whisker_eq _
    (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)).trans
      ((Category.assoc _ _ _).symm.trans (eq_whisker key1 _))))).trans ?_
  exact key2

/-- The class in `H^q(RΓ(F[0]))` attached through the resolution `L` to `z ∈ H^q(R Hom(ℤ, −)(L))`. -/
def etaleHqResolutionClass
    (z : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).obj
      ((preadditiveCoyoneda.obj (op (etaleConstZ X))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)))) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma X).rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :=
  ULift.down ((etaleHqResolutionMapD q F L i hi).hom z)

/-- **(B3)** The link `H^q(RΓ(F[0])) ≃ Sheaf.H F q` on the class attached to a resolution. -/
theorem etaleHqEquivSheafH_resolutionClass
    (z : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).obj
      ((preadditiveCoyoneda.obj (op (etaleConstZ X))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)))) :
    etaleHqEquivSheafH X q F (etaleHqResolutionClass q F L i hi z) =
      (extAddEquivOfResolution (etaleConstZ X) F q L i hi).symm
        (((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).map
          ((preadditiveCoyoneda.obj (op (etaleConstZ X))).rightDerivedFunctorPlus.map
            (singleIsoQ F L i hi).inv)).hom z) := by
  have hE : extAddEquivHomologyRightDerivedHom (etaleConstZ X) F q =
      extAddEquivOfResolution (etaleConstZ X) F q L i hi :=
    AddEquiv.ext (extAddEquivHomologyRightDerivedHom_eq_ofResolution _ F q L i hi)
  rw [← hE, etaleHqEquivSheafH_apply']
  refine congrArg (extAddEquivHomologyRightDerivedHom (etaleConstZ X) F q).symm ?_
  exact ConcreteCategory.congr_hom (etaleHqResolutionMapD_comp q F L i hi) z

end ZInQ.Manuscript.RC.KatoSupport
