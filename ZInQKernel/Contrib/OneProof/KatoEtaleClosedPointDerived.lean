import ZInQKernel.Contrib.OneProof.KatoEtaleBaseChangeTriangle
import ZInQKernel.Contrib.OneProof.KatoEtaleCofiberCohomology

/-! Cohomology stalks of the components of the base-change triangle morphism at a
point `y` of `T` where the sheaf-level base change `t^* j_* ⟶ j_{T*} t_U^*` is an
isomorphism on stalks.

* The first component (complex-level base change) is an isomorphism on all
  cohomology stalks at `y`, because the stalk functor is exact and the
  complex-level base change is a stalkwise isomorphism in every degree.
* For a sheaf placed in degree zero, the second component (derived base change)
  is an isomorphism on the degree-zero cohomology stalk at `y`, by the first
  square of the triangle morphism, left exactness of direct images, and
  exactness of the inverse image. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section General

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

/-- For an exact functor `P` and a map of bounded-below complexes which becomes an
isomorphism after `P` in every degree, `P` of its cohomology in the derived category is
an isomorphism in every degree. -/
theorem closedPointDerived_map_homology_plusQ_isIso {K L : CochainComplex.Plus A}
    (c : K ⟶ L) (hc : ∀ n : ℤ, IsIso (P.map (c.hom.f n))) (q : ℤ) :
    IsIso (P.map ((DerivedCategory.homologyFunctor A q).map
      (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map c)))) := by
  have h₁ : IsIso ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map c.hom) := by
    have : ∀ n : ℤ, IsIso (((P.mapHomologicalComplex (ComplexShape.up ℤ)).map c.hom).f n) := hc
    exact HomologicalComplex.Hom.isIso_of_components _
  have h₂ : IsIso (P.mapDerivedCategory.map (DerivedCategory.Q.map c.hom)) :=
    (NatIso.isIso_map_iff P.mapDerivedCategoryFactors c.hom).mpr
      (inferInstanceAs (IsIso (DerivedCategory.Q.map
        ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map c.hom))))
  have h₃ : IsIso (P.mapDerivedCategory.map
      (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map c))) :=
    (NatIso.isIso_map_iff
      (isoWhiskerRight (DerivedCategory.Plus.QCompιIso A) P.mapDerivedCategory) c).mpr h₂
  have h₄ : IsIso ((DerivedCategory.homologyFunctor B q).map (P.mapDerivedCategory.map
      (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map c)))) := inferInstance
  exact (NatIso.isIso_map_iff (mapDerivedCategoryHomologyIso P q) _).mp h₄

variable [EnoughInjectives A]

/-- For an exact functor, the right-derived functor on bounded-below objects agrees,
naturally, with the induced functor on the unbounded derived category. -/
def closedPointDerivedRightDerivedIotaIso :
    P.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ P.mapDerivedCategory := by
  have : IsIso P.rightDerivedFunctorPlusUnit := by
    have := fun K => rightDerivedFunctorPlusUnit_isIso_of_exact P K
    exact NatIso.isIso_of_isIso_app _
  refine (Localization.fullyFaithfulWhiskeringLeft DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso A) (DerivedCategory B)).preimageIso ?_
  exact (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (asIso P.rightDerivedFunctorPlusUnit).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (DerivedCategory.Plus.QCompιIso B) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight P.mapCochainComplexPlusCompι _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ P.mapDerivedCategoryFactors.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (DerivedCategory.Plus.QCompιIso A).symm _ ≪≫ Functor.associator _ _ _

/-- The right-derived functor of an exact functor preserves isomorphy on cohomology
in each degree. -/
theorem closedPointDerived_homology_rightDerivedFunctorPlus_map_isIso
    {X Y : DerivedCategory.Plus A} (f : X ⟶ Y) (q : ℤ)
    (hf : IsIso ((DerivedCategory.homologyFunctor A q).map (DerivedCategory.Plus.ι.map f))) :
    IsIso ((DerivedCategory.homologyFunctor B q).map
      (DerivedCategory.Plus.ι.map (P.rightDerivedFunctorPlus.map f))) := by
  have h₁ : IsIso ((DerivedCategory.homologyFunctor B q).map
      (P.mapDerivedCategory.map (DerivedCategory.Plus.ι.map f))) :=
    (NatIso.isIso_map_iff (mapDerivedCategoryHomologyIso P q) _).mpr
      (inferInstanceAs (IsIso (P.map ((DerivedCategory.homologyFunctor A q).map
        (DerivedCategory.Plus.ι.map f)))))
  exact (NatIso.isIso_map_iff (isoWhiskerRight (closedPointDerivedRightDerivedIotaIso P)
    (DerivedCategory.homologyFunctor B q)) f).mpr h₁

end General

noncomputable local instance closedPointDerivedDerivedCat (X : Scheme.{u}) : HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

noncomputable local instance closedPointDerivedDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

variable {TU U T Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (t : T ⟶ Y)
  (jT : TU ⟶ T) [IsOpenImmersion jT] (tU : TU ⟶ U) (hsq : jT ≫ t = tU ≫ j) (y : T)
  (hCL : ∀ G : EtaleAb U, IsIso ((etaleStalk T y).map ((etaleBaseChangeMap j t jT tU hsq).app G)))

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
include hCL in
/-- The complex-level base change underlying the first component is a stalkwise
isomorphism at `y` in every degree. -/
theorem closedPointDerived_baseChangeComplex_stalk_isIso (K : CochainComplex.Plus (EtaleAb U))
    (n : ℤ) :
    IsIso ((etaleStalk T y).map
      (((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage j AddCommGrpCat.{u})
          (etaleInverseImage t)).hom.app K ≫
        (NatTrans.mapCochainComplexPlus (etaleBaseChangeMap j t jT tU hsq)).app K ≫
        (etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage tU)
          (etaleDirectImage jT AddCommGrpCat.{u})).inv.app K).hom.f n)) := by
  have i₁ : IsIso ((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage j AddCommGrpCat.{u})
      (etaleInverseImage t)).hom.app K).hom :=
    inferInstanceAs (IsIso ((CochainComplex.Plus.ι _).map
      ((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage j AddCommGrpCat.{u})
        (etaleInverseImage t)).hom.app K)))
  have i₂ : IsIso ((etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage tU)
      (etaleDirectImage jT AddCommGrpCat.{u})).inv.app K).hom :=
    inferInstanceAs (IsIso ((CochainComplex.Plus.ι _).map
      ((etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage tU)
        (etaleDirectImage jT AddCommGrpCat.{u})).inv.app K)))
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f,
    NatTrans.mapCochainComplexPlus_app_hom, NatTrans.mapHomologicalComplex_app_f,
    Functor.map_comp]
  have j₁ : IsIso (((etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage j AddCommGrpCat.{u})
      (etaleInverseImage t)).hom.app K).hom.f n) :=
    inferInstance
  have j₂ : IsIso (((etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage tU)
      (etaleDirectImage jT AddCommGrpCat.{u})).inv.app K).hom.f n) :=
    inferInstance
  exact IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso' (hCL _) (Functor.map_isIso _ _))

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
include hCL in
/-- The first component of the base-change triangle morphism is an isomorphism on all
cohomology stalks at `y`. -/
theorem etaleBaseChangeHom₁_stalk_isIso (K : CochainComplex.Plus (EtaleAb U)) (q : ℤ) :
    IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) q).map
      (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ j t jT tU hsq K)))) := by
  rw [etaleBaseChangeHom₁, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' inferInstance (closedPointDerived_map_homology_plusQ_isIso _ _
    (closedPointDerived_baseChangeComplex_stalk_isIso j t jT tU hsq y hCL K) q)

omit [IsOpenImmersion j] [IsOpenImmersion jT] in
include hCL in
/-- For a sheaf in degree zero, the second component of the base-change triangle
morphism is an isomorphism on the degree-zero cohomology stalk at `y`. -/
theorem etaleBaseChangeHom₂_stalk_isIso_zero (F : EtaleAb U) :
    IsIso ((etaleStalk T y).map ((DerivedCategory.homologyFunctor (EtaleAb T) 0).map
      (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ j t jT tU hsq (etaleSheafInDegreeZero U F))))) := by
  let K := etaleSheafInDegreeZero U F
  have hK : K.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE ((CochainComplex.singleFunctor _ 0).obj F) 0
    infer_instance
  have hK' : ((etaleInverseImage tU).mapCochainComplexPlus.obj K).obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((etaleInverseImage tU).mapHomologicalComplex _).obj K.obj) 0
    infer_instance
  let Φ := DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (EtaleAb T) 0 ⋙
    etaleStalk T y
  have w := congrArg Φ.map (etaleBaseChangeHom_comm j t jT tU hsq K)
  rw [Φ.map_comp, Φ.map_comp] at w
  have i₁ : IsIso (Φ.map (etaleBaseChangeHom₁ j t jT tU hsq K)) :=
    etaleBaseChangeHom₁_stalk_isIso j t jT tU hsq y hCL K 0
  have i₃ : IsIso (Φ.map ((etaleDirectImage jT AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
      ((etaleInverseImage tU).mapCochainComplexPlus.obj K))) := by
    have := rightDerivedFunctorPlusUnit_homology_zero_isIso
      (etaleDirectImage jT AddCommGrpCat.{u}) ((etaleInverseImage tU).mapCochainComplexPlus.obj K)
    exact Functor.map_isIso (etaleStalk T y) _
  have i₀ : IsIso (Φ.map ((etaleInverseImage t).rightDerivedFunctorPlus.map
      ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K))) := by
    have h₀ := rightDerivedFunctorPlusUnit_homology_zero_isIso
      (etaleDirectImage j AddCommGrpCat.{u}) K
    have := closedPointDerived_homology_rightDerivedFunctorPlus_map_isIso
      (etaleInverseImage t) _ 0 h₀
    exact Functor.map_isIso (etaleStalk T y) _
  exact IsIso.of_isIso_fac_left w

end ZInQ.Manuscript.RC.KatoSupport
