import ZInQKernel.Contrib.OneProof.EtaleRUExtLink
import ZInQKernel.Contrib.OneProof.EtaleRUExtUnit
import ZInQKernel.Contrib.OneProof.EtaleRUExtResolution

/-! # The class attached to a resolution, computed on global sections

`uliftHomologyMap q K : H^q(ULift K) → ULift H^q(K)` (natural in `K`, `uliftHomologyMap_naturality`);
`etaleCoyonedaChain L : Hom(ℤ, L) ⟶ ULift Γ(L)`; `etaleHqResolutionMapD_unit`: on the image of the
unit of `R Hom(ℤ, −)` at `L`, the derived comparison `etaleHqResolutionMapD` is `H^q` of the chain map
`Hom(ℤ, L) ⟶ ULift Γ(L)`, `uliftHomologyMap`, and the unit of `RΓ` at `L` followed by `L ≅ F[0]`.
-/

noncomputable section

universe u

open CategoryTheory Category Limits Abelian Opposite AlgebraicGeometry

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.HochschildSerre

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb etaleHqDerivedAbSucc

variable (q : ℕ)

/-- `H^q(ULift K) → ULift H^q(K)` for a bounded below complex `K` of abelian groups. -/
def uliftHomologyMap (K : CochainComplex.Plus AddCommGrpCat.{u}) :
    (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) (q : ℤ)).obj K.obj ⟶
      AddCommGrpCat.uliftFunctor.{u + 1, u}.obj ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj
        (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj K))) :=
  (mapHomologicalComplexHomologyIsoOfExact AddCommGrpCat.uliftFunctor.{u + 1, u} q).hom.app K.obj ≫
    AddCommGrpCat.uliftFunctor.{u + 1, u}.map ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} q).inv.app K.obj) ≫
    AddCommGrpCat.uliftFunctor.{u + 1, u}.map
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map ((DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).inv.app K))

theorem uliftHomologyMap_naturality {K K' : CochainComplex.Plus AddCommGrpCat.{u}} (f : K ⟶ K') :
    (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) (q : ℤ)).map f.hom ≫
        uliftHomologyMap q K' =
      uliftHomologyMap q K ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.map ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
        (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map f))) := by
  have h1 := (mapHomologicalComplexHomologyIsoOfExact AddCommGrpCat.uliftFunctor.{u + 1, u} q).hom.naturality f.hom
  have h2 := (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} q).inv.naturality f.hom
  have h3 := (DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).inv.naturality f
  have h3' := congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map h3
  have h2' := congrArg AddCommGrpCat.uliftFunctor.{u + 1, u}.map h2
  have h3'' := congrArg AddCommGrpCat.uliftFunctor.{u + 1, u}.map h3'
  simp only [Functor.map_comp, Functor.comp_map] at h2' h3''
  unfold uliftHomologyMap
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_
    ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm)
  refine whisker_eq _ ?_
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker h2' _).trans ?_)
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  exact h3''

/-- The chain-level front: `H(Q f)` between the homology identifications is `H(f)`. -/
@[reassoc]
theorem uliftFront {M : CochainComplex.Plus AddCommGrpCat.{u + 1}} {N : CochainComplex.Plus AddCommGrpCat.{u}}
    (f : M ⟶ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlus.obj N) :
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u + 1} (q : ℤ)).inv.app M.obj ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map (DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Q.map f)) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
        ((DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u + 1}).hom.app
            (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlus.obj N)) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
          (DerivedCategory.Q.map (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app N)) ≫
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u + 1} (q : ℤ)).hom.app
        ((AddCommGrpCat.uliftFunctor.{u + 1, u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.Plus.ι AddCommGrpCat.{u}).obj N)) =
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) (q : ℤ)).map
        (f.hom ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app N) := by
  have hn := DerivedCategory.homologyFunctorFactors_hom_naturality (C := AddCommGrpCat.{u + 1}) (n := (q : ℤ))
    (f.hom ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app N)
  have hid : (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
      ((DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u + 1}).hom.app
          (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlus.obj N)) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have hQ : (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map (DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Q.map f)) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
          (DerivedCategory.Q.map (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app N)) =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map (DerivedCategory.Q.map
        (f.hom ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app N)) :=
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map_comp _ _).symm.trans
      (congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map (DerivedCategory.Q.map_comp f.hom
        (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app N)).symm)
  refine (whisker_eq _ ((whisker_eq _ ((eq_whisker hid _).trans (Category.id_comp _))).trans
    ((Category.assoc _ _ _).symm.trans (eq_whisker hQ _)))).trans ?_
  exact (whisker_eq _ hn).trans (Iso.inv_hom_id_app_assoc _ _ _)

section Explicit

open CategoryTheory.HochschildSerreExt

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
  (L : CochainComplex.Plus (InjectiveObject (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})))
  (i : HochschildSerreExt.singlePlus F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L)
  (hi : CochainComplex.Plus.quasiIso _ i)

/-- The chain map `Hom(ℤ, L) ⟶ ULift Γ(L)` of the corepresentation. -/
def etaleCoyonedaChain :
    ((preadditiveCoyoneda.obj (op (etaleConstZ X))).mapCochainComplexPlus.obj
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)) ⟶
    AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlus.obj
      ((etaleGamma X).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)) :=
  (NatTrans.mapCochainComplexPlus (etaleGammaULiftCoyonedaIso X).inv).app _ ≫
    (mapPlusComp (etaleGamma X) AddCommGrpCat.uliftFunctor.{u + 1, u}).inv.app _

/-- The chain-level part. -/
@[reassoc]
theorem etaleCoyonedaChain_homology :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
        (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
          ((NatTrans.mapCochainComplexPlus (etaleGammaULiftCoyonedaIso X).inv).app
            ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)))) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
        (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
          ((mapPlusComp (etaleGamma X) AddCommGrpCat.uliftFunctor.{u + 1, u}).inv.app
            ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)))) =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
        (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (etaleCoyonedaChain L))) :=
  ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map_comp _ _).symm.trans
    (congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
      (((DerivedCategory.Plus.ι).map_comp _ _).symm.trans (congrArg DerivedCategory.Plus.ι.map
        ((DerivedCategory.Plus.Q).map_comp _ _).symm)))

/-- **(B3, explicit)** The class attached to a unit image is computed on `Γ(L)`. -/
theorem etaleHqResolutionMapD_unit :
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u + 1} (q : ℤ)).inv.app
        ((preadditiveCoyoneda.obj (op (etaleConstZ X))).mapCochainComplexPlus.obj
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)).obj ≫
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).map
        ((preadditiveCoyoneda.obj (op (etaleConstZ X))).rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)) ≫
      etaleHqResolutionMapD q F L i hi =
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) (q : ℤ)).map
        ((etaleCoyonedaChain L).hom ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app
          ((etaleGamma X).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))) ≫
      uliftHomologyMap q ((etaleGamma X).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)) ≫
      AddCommGrpCat.uliftFunctor.{u + 1, u}.map ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
        (DerivedCategory.Plus.ι.map ((etaleGamma X).rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ≫
          (etaleGamma X).rightDerivedFunctorPlus.map (singleIsoQ F L i hi).inv))) := by
  have fa := NatTrans.rightDerivedFunctorPlus_fac_app (etaleGammaULiftCoyonedaIso X).inv
    ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)
  have fb := rightDerivedPlusCompIsoOfExact_fac (etaleGamma X) AddCommGrpCat.uliftFunctor.{u + 1, u}
    ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)
  have fc := (rightDerivedFunctorPlusHomologyIsoOfExact AddCommGrpCat.uliftFunctor.{u + 1, u} q).hom.naturality
    ((etaleGamma X).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))
  have fd := rightDerivedFunctorPlusHomologyIsoOfExact_unit AddCommGrpCat.uliftFunctor.{u + 1, u} q
    ((etaleGamma X).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))
  simp only [derivedCompUnit, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app, Category.id_comp,
    Iso.symm_hom] at fb
  simp only [Functor.comp_map] at fc
  simp only [etaleHqResolutionMapD, etaleHqULiftIsoD, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp, Functor.comp_map]
  have s1 := congrArg (fun x => (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
    (DerivedCategory.Plus.ι.map x)) fa
  have s2 := congrArg (fun x => (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
    (DerivedCategory.Plus.ι.map x)) fb
  simp only [Functor.map_comp, Category.comp_id] at s1 s2
  simp only [Category.assoc]
  erw [reassoc_of% s1, reassoc_of% s2, reassoc_of% fc]
  erw [reassoc_of% fd]
  have hn := DerivedCategory.homologyFunctorFactors_hom_naturality (C := AddCommGrpCat.{u + 1}) (n := (q : ℤ))
    (etaleCoyonedaChain L).hom
  have hid : (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
      ((DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u + 1}).hom.app
          (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlus.obj
            ((etaleGamma X).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))) ≫
        DerivedCategory.Q.map (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app
          ((etaleGamma X).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)))) = 𝟙 _ :=
    (congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
      ((Category.id_comp _).trans (DerivedCategory.Q.map_id _))).trans (CategoryTheory.Functor.map_id _ _)
  simp only [etaleCoyonedaChain_homology_assoc]
  simp only [uliftHomologyMap, Functor.map_comp, Category.assoc]
  simp only [uliftFront_assoc]
  simp only [Functor.map_comp, Category.assoc]

end Explicit

end ZInQ.Manuscript.RC.KatoSupport
