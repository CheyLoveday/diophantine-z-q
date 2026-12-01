import ZInQKernel.Contrib.OneProof.HochschildSerreExtExactFunctor
import ZInQKernel.Contrib.OneProof.KatoK16HqUSheafH
import ZInQKernel.Contrib.OneProof.KatoEtaleFiniteBaseChange

/-! # The derived restriction along `g : T ⟶ Y` on injective resolutions

For injective resolutions `i : F[0] ⟶ L` on `Y` and `i' : (g^* F)[0] ⟶ L'` on `T`, and a chain map
`φ : g^* L ⟶ L'` over `g^* F` (in the derived category), `etaleLocalSquareHom₂_resolution`: after the unit
of `RΓ_Y` at `L` and `F[0] ≅ L`, the derived restriction `etaleLocalSquareHom₂ g F` is pull-back of sections
followed by `Γ_T(φ)` (`etaleGammaPullbackComplex`), the unit of `RΓ_T` at `L'` and `L' ≅ (g^* F)[0]`.
-/

noncomputable section

open CategoryTheory Category Limits Abelian Opposite AlgebraicGeometry
open CategoryTheory.HochschildSerreExt

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable {T Y : Scheme.{u}} (g : T ⟶ Y)

/-- Pull-back of sections followed by `Γ_T(φ)`, on bounded below complexes. -/
def etaleGammaPullbackComplex (L : CochainComplex.Plus (EtaleAb Y)) {L' : CochainComplex.Plus (EtaleAb T)}
    (φ : (etaleInverseImage g).mapCochainComplexPlus.obj L ⟶ L') :
    (etaleGamma Y).mapCochainComplexPlus.obj L ⟶ (etaleGamma T).mapCochainComplexPlus.obj L' :=
  (NatTrans.mapCochainComplexPlus (etaleGammaPullback g)).app L ≫
    (etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage g) (etaleGamma T)).inv.app L ≫
    (etaleGamma T).mapCochainComplexPlus.map φ

/-- The inner identity in the derived category of `T`. -/
theorem etaleLocalSquare_inner (F : EtaleAb Y)
    (L : CochainComplex.Plus (InjectiveObject (EtaleAb Y)))
    (i : singlePlus F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso _ i)
    (L' : CochainComplex.Plus (InjectiveObject (EtaleAb T)))
    (i' : singlePlus ((etaleInverseImage g).obj F) ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L')
    (hi' : CochainComplex.Plus.quasiIso _ i')
    (φ : (etaleInverseImage g).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj L')
    (hφ : DerivedCategory.Plus.Q.map ((etaleInverseImage g).mapCochainComplexPlus.map i ≫ φ) =
      DerivedCategory.Plus.Q.map ((etaleInverseImageDegreeZeroIso g F).hom ≫ i')) :
    (etaleInverseImage g).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ≫
      (etaleDerivedInverseImage g).map (singleIsoQ F L i hi).inv ≫
      (etaleFBCInverseImageDegreeZero g F).hom =
      DerivedCategory.Plus.Q.map φ ≫ (singleIsoQ _ L' i' hi').inv := by
  have hQi : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) i hi
  have hQi' : IsIso (DerivedCategory.Plus.Q.map i') :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) i' hi'
  have hQGi : IsIso (DerivedCategory.Plus.Q.map ((etaleInverseImage g).mapCochainComplexPlus.map i)) := by
    have := ZInQ.Contrib.HochschildSerre.preservesHomology_of_exact (etaleInverseImage g)
    have : QuasiIso i.hom := hi
    have hEi : QuasiIso ((etaleInverseImage g).mapCochainComplexPlus.map i).hom := by
      rw [Functor.mapCochainComplexPlus_map_hom]
      infer_instance
    exact Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hEi
  have h4 := ((etaleInverseImage g).rightDerivedFunctorPlusUnit.naturality i)
  simp only [Functor.comp_map] at h4
  have e1 : (singleIsoQ F L i hi).inv = inv (DerivedCategory.Plus.Q.map i) := by
    simp only [singleIsoQ]
    exact Category.comp_id _
  have e2 : (singleIsoQ _ L' i' hi').inv = inv (DerivedCategory.Plus.Q.map i') := by
    simp only [singleIsoQ]
    exact Category.comp_id _
  rw [e1, e2]
  have hφ' : DerivedCategory.Plus.Q.map ((etaleInverseImage g).mapCochainComplexPlus.map i) ≫
      DerivedCategory.Plus.Q.map φ = DerivedCategory.Plus.Q.map (etaleInverseImageDegreeZeroIso g F).hom ≫
        DerivedCategory.Plus.Q.map i' :=
    (Functor.map_comp _ _ _).symm.trans (hφ.trans (Functor.map_comp _ _ _))
  have hE : Epi (DerivedCategory.Plus.Q.map ((etaleInverseImage g).mapCochainComplexPlus.map i)) :=
    @IsIso.epi_of_iso _ _ _ _ _ hQGi
  have hU : IsIso ((etaleInverseImage g).rightDerivedFunctorPlusUnit.app (singlePlus F)) :=
    ZInQ.Contrib.HochschildSerre.isIso_rightDerivedFunctorPlusUnit_app_of_exact _ _
  have s1 : DerivedCategory.Plus.Q.map ((etaleInverseImage g).mapCochainComplexPlus.map i) ≫
      (etaleInverseImage g).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ≫
      (etaleDerivedInverseImage g).map (inv (DerivedCategory.Plus.Q.map i)) ≫
      (etaleFBCInverseImageDegreeZero g F).hom =
      DerivedCategory.Plus.Q.map (etaleInverseImageDegreeZeroIso g F).hom := by
    refine (Category.assoc _ _ _).symm.trans ((eq_whisker h4 _).trans ?_)
    have e3 : (etaleInverseImage g).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫
        (etaleDerivedInverseImage g).map (inv (DerivedCategory.Plus.Q.map i)) ≫
          (etaleFBCInverseImageDegreeZero g F).hom = (etaleFBCInverseImageDegreeZero g F).hom :=
      (Category.assoc _ _ _).symm.trans ((eq_whisker ((Functor.map_comp _ _ _).symm.trans
        ((congrArg (etaleInverseImage g).rightDerivedFunctorPlus.map (IsIso.hom_inv_id _)).trans
          (CategoryTheory.Functor.map_id _ _))) _).trans (Category.id_comp _))
    refine (Category.assoc _ _ _).trans ((whisker_eq _ e3).trans ?_)
    exact IsIso.hom_inv_id_assoc _ _
  have s2 : DerivedCategory.Plus.Q.map ((etaleInverseImage g).mapCochainComplexPlus.map i) ≫
      DerivedCategory.Plus.Q.map φ ≫ inv (DerivedCategory.Plus.Q.map i') =
      DerivedCategory.Plus.Q.map (etaleInverseImageDegreeZeroIso g F).hom :=
    (Category.assoc _ _ _).symm.trans ((eq_whisker hφ' _).trans ((Category.assoc _ _ _).trans
      ((whisker_eq _ (IsIso.hom_inv_id (DerivedCategory.Plus.Q.map i'))).trans (Category.comp_id _))))
  exact (cancel_epi _).1 (s1.trans s2.symm)

/-- **(B1)** The derived restriction `etaleLocalSquareHom₂` evaluated through injective resolutions:
pull-back of sections followed by `Γ_T(φ)`. -/
theorem etaleLocalSquareHom₂_resolution (F : EtaleAb Y)
    (L : CochainComplex.Plus (InjectiveObject (EtaleAb Y)))
    (i : singlePlus F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso _ i)
    (L' : CochainComplex.Plus (InjectiveObject (EtaleAb T)))
    (i' : singlePlus ((etaleInverseImage g).obj F) ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L')
    (hi' : CochainComplex.Plus.quasiIso _ i')
    (φ : (etaleInverseImage g).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj L')
    (hφ : DerivedCategory.Plus.Q.map ((etaleInverseImage g).mapCochainComplexPlus.map i ≫ φ) =
      DerivedCategory.Plus.Q.map ((etaleInverseImageDegreeZeroIso g F).hom ≫ i')) :
    (etaleGamma Y).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map (singleIsoQ F L i hi).inv ≫ etaleLocalSquareHom₂ g F =
      DerivedCategory.Plus.Q.map (etaleGammaPullbackComplex g _ φ) ≫
        (etaleGamma T).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ≫
        (etaleGamma T).rightDerivedFunctorPlus.map (singleIsoQ _ L' i' hi').inv := by
  have h1 := etaleDerivedPullbackSections_naturality g (singleIsoQ F L i hi).inv
  have h2 := etaleDerivedPullbackSections_fac g ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)
  have h3 := ((etaleGamma T).rightDerivedFunctorPlusUnit.naturality φ).symm
  have hin := etaleLocalSquare_inner g F L i hi L' i' hi' φ hφ
  simp only [Functor.comp_map] at h3
  unfold etaleLocalSquareHom₂
  erw [reassoc_of% h1]
  rw [reassoc_of% h2]
  simp only [etaleDerivedPullbackSectionsUnit, etaleGammaPullbackComplex, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Category.id_comp, Category.assoc, Functor.map_comp]
  refine whisker_eq _ (whisker_eq _ ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((eq_whisker h3 _).trans (Category.assoc _ _ _)))
  refine whisker_eq _ ?_
  refine (whisker_eq _ (whisker_eq _ ((etaleGamma T).rightDerivedFunctorPlus.map_comp _ _).symm)).trans ?_
  refine (whisker_eq _ ((etaleGamma T).rightDerivedFunctorPlus.map_comp _ _).symm).trans ?_
  refine ((etaleGamma T).rightDerivedFunctorPlus.map_comp _ _).symm.trans ?_
  refine (congrArg (etaleGamma T).rightDerivedFunctorPlus.map hin).trans ?_
  exact (etaleGamma T).rightDerivedFunctorPlus.map_comp _ _

end ZInQ.Manuscript.RC.KatoSupport
