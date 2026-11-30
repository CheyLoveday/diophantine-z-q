module

public import ZInQKernel.Contrib.OneProof.HochschildSerreRestriction
public import ZInQKernel.Contrib.OneProof.HochschildSerreDerived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Subgroup cohomology is the cohomology of the subgroup

Let `D` be a topological group and `I` a normal subgroup. The Hochschild–Serre
package defines `subgroupCoh I q M := H^q(R(−)^I(M[0]))`, a discrete `D ⧸ I`-module.
Here we identify its underlying abelian group with the cohomology
`groupCoh I q (M|_I)` of the topological group `I` (subspace topology), provided
restriction `DiscMod D ⥤ DiscMod I` takes injectives to injectives
(Serre, *Galois Cohomology*, I.2.2 and I.2.5; Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, (1.3.?)–(1.6.?) and II.4: for profinite `D` and closed
`I` an injective discrete `D`-module is injective as a discrete `I`-module).

Generic tools (for abelian categories with enough injectives):
* for an exact functor `E`, the right-derived unit is an isomorphism, so
  `RE ⋙ ι ≅ ι ⋙ E.mapDerivedCategory` and `H^n ∘ RE ≅ E ∘ H^n`;
* for an exact functor `R` preserving injectives,
  `R(R ⋙ P)(M[0]) ≅ RP((R M)[0])` naturally in `M`.

Main results:
* `subgroupCohForgetIso I hres q : (forget ∘ subgroupCoh I q) ≅ groupCoh I q ∘ res`,
  natural in `M` (`subgroupCohForgetIsoApp` objectwise), for `hres` the injectivity
  of restriction;
* `groupCohTransportIso e q M : groupCoh G' q (e^* M) ≅ groupCoh G q M` for a
  topological-group isomorphism `e : G' ≃ₜ* G`.
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits DerivedCategory ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section ExactFunctor

variable {ℬ 𝒞 : Type*} [Category* ℬ] [Category* 𝒞] [Abelian ℬ] [Abelian 𝒞]
  [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞] [EnoughInjectives ℬ]
  (E : ℬ ⥤ 𝒞) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

omit [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞] [EnoughInjectives ℬ] in
theorem preservesHomology_of_exact : E.PreservesHomology :=
  ((Functor.exact_tfae E).out 4 3).mp
    (⟨inferInstance, inferInstance⟩ : PreservesFiniteLimits E ∧ PreservesFiniteColimits E)

/-- For an exact functor, the right-derived unit is an isomorphism on every bounded
below complex: compare with an injective resolution, which `E` maps to a
quasi-isomorphic complex. -/
scoped instance isIso_rightDerivedFunctorPlusUnit_app_of_exact (K : CochainComplex.Plus ℬ) :
    IsIso (E.rightDerivedFunctorPlusUnit.app K) := by
  have := preservesHomology_of_exact E
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨L, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have hi' : QuasiIso i.hom := hi
  have h₁ : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso ℬ) _ hi
  have hEi : QuasiIso (E.mapCochainComplexPlus.map i).hom := by
    rw [Functor.mapCochainComplexPlus_map_hom]
    infer_instance
  have h₂ : IsIso (DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso 𝒞) _ hEi
  have h₃ : IsIso (E.rightDerivedFunctorPlusUnit.app K ≫
      E.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) := by
    have w : E.rightDerivedFunctorPlusUnit.app K ≫
        E.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) =
        DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map i) ≫
          E.rightDerivedFunctorPlusUnit.app _ :=
      (E.rightDerivedFunctorPlusUnit.naturality i).symm
    rw [w]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (E.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i))

scoped instance isIso_rightDerivedFunctorPlusUnit_of_exact : IsIso E.rightDerivedFunctorPlusUnit :=
  NatIso.isIso_of_isIso_app _

/-- For an exact functor `E`, the bounded-below right derived functor is the functor
induced by `E` on derived categories. -/
def rightDerivedFunctorPlusιIsoOfExact :
    E.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ E.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso ℬ)
    (DerivedCategory.Plus.Q ⋙ E.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι)
    (DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι ⋙ E.mapDerivedCategory) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso E.rightDerivedFunctorPlusUnit).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.Plus.QCompιIso 𝒞) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.mapCochainComplexPlusCompι _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso ℬ).symm _ ≪≫
      Functor.associator _ _ _)

/-- The short complex in degree `n` of `E` applied to a complex is `E` applied to the
short complex in degree `n`. -/
def mapHomologicalComplexShortComplexIso (n : ℤ) :
    E.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.shortComplexFunctor 𝒞 (ComplexShape.up ℤ) n ≅
      HomologicalComplex.shortComplexFunctor ℬ (ComplexShape.up ℤ) n ⋙ E.mapShortComplex :=
  NatIso.ofComponents
    (fun K => ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor'])
      (by simp [HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']))
    (fun f => by
      ext <;> simp [HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor'])

/-- An exact functor commutes with homology of complexes. -/
def mapHomologicalComplexHomologyIsoOfExact (n : ℤ) :
    E.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor 𝒞 (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor ℬ (ComplexShape.up ℤ) n ⋙ E :=
  have := preservesHomology_of_exact E
  Functor.isoWhiskerLeft _ (HomologicalComplex.homologyFunctorIso 𝒞 _ n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapHomologicalComplexShortComplexIso E n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (ShortComplex.homologyFunctorIso E) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (HomologicalComplex.homologyFunctorIso ℬ _ n).symm E

/-- The functor induced by an exact functor on derived categories commutes with
cohomology. -/
def mapDerivedCategoryHomologyIsoOfExact (n : ℤ) :
    E.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor 𝒞 n ≅
      DerivedCategory.homologyFunctor ℬ n ⋙ E :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso ℬ (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ E.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor 𝒞 n)
    (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor ℬ n ⋙ E) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors 𝒞 n) ≪≫
      mapHomologicalComplexHomologyIsoOfExact E n ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors ℬ n).symm E ≪≫
      Functor.associator _ _ _)

/-- **`H^n ∘ RE ≅ E ∘ H^n`** for an exact functor `E`. -/
def rightDerivedFunctorPlusHomologyIsoOfExact (n : ℤ) :
    E.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor 𝒞 n ≅
      DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor ℬ n ⋙ E :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (rightDerivedFunctorPlusιIsoOfExact E) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (mapDerivedCategoryHomologyIsoOfExact E n)

end ExactFunctor

section ExactSingle

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
  [Abelian 𝒜] [Abelian ℬ] [Abelian 𝒞]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞]
  [EnoughInjectives 𝒜] [EnoughInjectives ℬ]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- Auxiliary isomorphism after the inclusion into the unbounded derived category. -/
def singleRightDerivedιIsoOfExact :
    DerivedCategory.Plus.singleFunctor 𝒜 0 ⋙ R.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅
      R ⋙ DerivedCategory.Plus.singleFunctor ℬ 0 ⋙ DerivedCategory.Plus.ι :=
  Functor.isoWhiskerLeft _ (rightDerivedFunctorPlusιIsoOfExact R) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso 𝒜 0) _ ≪≫
    R.mapDerivedCategorySingleFunctor 0 ≪≫
    Functor.isoWhiskerLeft R (DerivedCategory.Plus.singleFunctorιIso ℬ 0).symm

/-- For an exact functor `R`, `RR(M[0]) ≅ (R M)[0]` naturally in `M`. -/
def singleRightDerivedIsoOfExact :
    DerivedCategory.Plus.singleFunctor 𝒜 0 ⋙ R.rightDerivedFunctorPlus ≅
      R ⋙ DerivedCategory.Plus.singleFunctor ℬ 0 :=
  NatIso.ofComponents
    (fun M => DerivedCategory.Plus.ι.preimageIso ((singleRightDerivedιIsoOfExact R).app M))
    (fun {M N} f => DerivedCategory.Plus.ι.map_injective (by
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      exact (singleRightDerivedιIsoOfExact R).hom.naturality f))

/-- For an exact functor `R` taking injectives to injectives and any additive `P`,
`R(R ⋙ P)(M[0]) ≅ RP((R M)[0])` naturally in `M`. -/
def singleRightDerivedCompIso (hR : ∀ J : 𝒜, Injective J → Injective (R.obj J))
    (P : ℬ ⥤ 𝒞) [P.Additive] :
    DerivedCategory.Plus.singleFunctor 𝒜 0 ⋙ (R ⋙ P).rightDerivedFunctorPlus ≅
      R ⋙ DerivedCategory.Plus.singleFunctor ℬ 0 ⋙ P.rightDerivedFunctorPlus :=
  Functor.isoWhiskerLeft _
      (ZInQ.Manuscript.RC.KatoSupport.rightDerivedPlusCompIsoOfInjective R P hR) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (singleRightDerivedIsoOfExact R) _ ≪≫
    Functor.associator _ _ _

end ExactSingle

end ZInQ.Contrib.HochschildSerre
