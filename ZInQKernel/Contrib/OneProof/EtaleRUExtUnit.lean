import ZInQKernel.Contrib.OneProof.HochschildSerreExtExactFunctor
import ZInQKernel.Contrib.OneProof.KatoK16HqUSheafH

/-! # Unit compatibilities of the derived-functor isomorphisms for an exact functor

* `rightDerivedPlusCompIsoOfExact_fac`: after the unit of `R(J ⋙ P)`, the isomorphism
  `R(J ⋙ P) ≅ RJ ⋙ RP` is the composite unit `derivedCompUnit J P`.
* `mapDerivedCategoryHomologyIsoOfExact_hom_app_Q`, `rightDerivedFunctorPlusιIsoOfExact_hom_app_Q`,
  `rightDerivedFunctorPlusHomologyIsoOfExact_unit`: the isomorphism `H^n ∘ RE ≅ E ∘ H^n` after the unit
  of `RE`, at a complex, is the chain-level isomorphism `H^n(E K) ≅ E(H^n K)`.
-/

noncomputable section

open CategoryTheory Category Limits Abelian Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

section CompExactFac

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory D] [EnoughInjectives A] [EnoughInjectives B]
  (J : A ⥤ B) (P : B ⥤ D) [J.Additive] [P.Additive] [PreservesFiniteLimits P]
  [PreservesFiniteColimits P]

theorem rightDerivedPlusCompIsoOfExact_fac (K : CochainComplex.Plus A) :
    (J ⋙ P).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedPlusCompIsoOfExact J P).hom.app (DerivedCategory.Plus.Q.obj K) =
      (derivedCompUnit J P).app K := by
  unfold rightDerivedPlusCompIsoOfExact
  dsimp only
  rw [Functor.rightDerivedNatIso_hom]
  erw [Functor.rightDerivedNatTrans_app]
  exact Category.id_comp _

end CompExactFac

section HomologyExactFac

open ZInQ.Contrib.HochschildSerre

variable {ℬ 𝒞 : Type*} [Category* ℬ] [Category* 𝒞] [Abelian ℬ] [Abelian 𝒞]
  [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞] [EnoughInjectives ℬ]
  (E : ℬ ⥤ 𝒞) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

omit [EnoughInjectives ℬ] in
theorem mapDerivedCategoryHomologyIsoOfExact_hom_app_Q (n : ℤ) (K : CochainComplex ℬ ℤ) :
    (mapDerivedCategoryHomologyIsoOfExact E n).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor 𝒞 n).map (E.mapDerivedCategoryFactors.hom.app K) ≫
        (DerivedCategory.homologyFunctorFactors 𝒞 n).hom.app _ ≫
        (mapHomologicalComplexHomologyIsoOfExact E n).hom.app K ≫
        E.map ((DerivedCategory.homologyFunctorFactors ℬ n).inv.app K) := by
  unfold mapDerivedCategoryHomologyIsoOfExact
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  simp

theorem rightDerivedFunctorPlusιIsoOfExact_hom_app_Q (K : CochainComplex.Plus ℬ) :
    DerivedCategory.Plus.ι.map (E.rightDerivedFunctorPlusUnit.app K) ≫
        (rightDerivedFunctorPlusιIsoOfExact E).hom.app (DerivedCategory.Plus.Q.obj K) =
      (DerivedCategory.Plus.QCompιIso 𝒞).hom.app (E.mapCochainComplexPlus.obj K) ≫
        DerivedCategory.Q.map (E.mapCochainComplexPlusCompι.hom.app K) ≫
        E.mapDerivedCategoryFactors.inv.app K.obj ≫
        E.mapDerivedCategory.map ((DerivedCategory.Plus.QCompιIso ℬ).inv.app K) := by
  unfold rightDerivedFunctorPlusιIsoOfExact
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  simp

theorem rightDerivedFunctorPlusHomologyIsoOfExact_unit (n : ℤ) (K : CochainComplex.Plus ℬ) :
    (DerivedCategory.homologyFunctor 𝒞 n).map (DerivedCategory.Plus.ι.map (E.rightDerivedFunctorPlusUnit.app K)) ≫
        (rightDerivedFunctorPlusHomologyIsoOfExact E n).hom.app (DerivedCategory.Plus.Q.obj K) =
      (DerivedCategory.homologyFunctor 𝒞 n).map ((DerivedCategory.Plus.QCompιIso 𝒞).hom.app (E.mapCochainComplexPlus.obj K) ≫
          DerivedCategory.Q.map (E.mapCochainComplexPlusCompι.hom.app K)) ≫
        (DerivedCategory.homologyFunctorFactors 𝒞 n).hom.app _ ≫
        (mapHomologicalComplexHomologyIsoOfExact E n).hom.app K.obj ≫
        E.map ((DerivedCategory.homologyFunctorFactors ℬ n).inv.app K.obj ≫
          (DerivedCategory.homologyFunctor ℬ n).map ((DerivedCategory.Plus.QCompιIso ℬ).inv.app K)) := by
  have h1 := rightDerivedFunctorPlusιIsoOfExact_hom_app_Q E K
  have h2 := (mapDerivedCategoryHomologyIsoOfExact E n).hom.naturality ((DerivedCategory.Plus.QCompιIso ℬ).inv.app K)
  have h3 := mapDerivedCategoryHomologyIsoOfExact_hom_app_Q E n K.obj
  simp only [rightDerivedFunctorPlusHomologyIsoOfExact, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp,
    Functor.comp_obj, Functor.comp_map, Iso.symm_hom] at h2 ⊢
  rw [← Functor.map_comp_assoc, h1]
  simp only [Functor.map_comp, Category.assoc]
  rw [h2]
  erw [h3]
  simp only [← Functor.map_comp_assoc]
  simp

end HomologyExactFac

end ZInQ.Manuscript.RC.KatoSupport
