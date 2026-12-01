import ZInQKernel.Contrib.OneProof.KatoEtaleK16Naturality

/-! # Additivity of the K16 cohomology functors

`H²(Y, j_*(-))` and `H²(U, -)` (`katoK16H2Y`, `katoK16H2U`) are additive functors of the
coefficient sheaf, so identities between maps of sheaves built from sums pass to them. The same
holds in every degree `q` (`katoK16HqY`, `katoK16HqU`), and the first K16 map in degree `q`
(`katoK16GlobalNatQ`, `H^q(Y, j_*F) → H^q(U, F)`) is natural in `F`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

open NumberField

section Generic

theorem katoK16Add_deg0 (X : Scheme.{0}) : (etaleK16DegreeZeroFunctor X).Additive where
  map_add {_ _ _ _} := by
    ext1
    exact (CochainComplex.singleFunctor (EtaleAb X) 0).map_add

theorem katoK16Add_Q (X : Scheme.{0}) : (DerivedCategory.Plus.Q (C := EtaleAb X)).Additive :=
  inferInstance

theorem katoK16Add_gamma (X : Scheme.{0}) : (etaleGamma X).rightDerivedFunctorPlus.Additive :=
  inferInstance

theorem katoK16Add_iota : (DerivedCategory.Plus.ι (C := AddCommGrpCat.{0})).Additive :=
  inferInstance

theorem katoK16Add_homology : (DerivedCategory.homologyFunctor AddCommGrpCat.{0} 2).Additive :=
  inferInstance

end Generic


/-- `H²(Y, j_*(-))` is additive. -/
theorem katoK16H2Y_additive (K : Type) [Field K] (M : ℕ) : (katoK16H2Y K (M := M)).Additive := by
  have := katoK16Add_deg0 (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))
  have := katoK16Add_Q (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))
  have := katoK16Add_gamma (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))
  have := katoK16Add_iota
  have := katoK16Add_homology
  unfold katoK16H2Y
  infer_instance

/-- `H²(U, -)` is additive. -/
theorem katoK16H2U_additive (K : Type) [Field K] (M : ℕ) : (katoK16H2U K (M := M)).Additive := by
  have := katoK16Add_deg0 (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))
  have := katoK16Add_Q (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))
  have := katoK16Add_gamma (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))
  have := katoK16Add_iota
  have := katoK16Add_homology
  unfold katoK16H2U
  infer_instance

/-- `H^q(Y, j_* F)` as a functor of `F`. -/
def katoK16HqY (K : Type) [Field K] (M q : ℕ) :
    EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) ⥤
      AddCommGrpCat.{0} :=
  etaleDirectImage (katoFullOpen K M) AddCommGrpCat.{0} ⋙ etaleK16DegreeZeroFunctor _ ⋙
    DerivedCategory.Plus.Q ⋙
      (etaleGamma (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι ⋙
      DerivedCategory.homologyFunctor AddCommGrpCat.{0} q

/-- `H^q(U, F)` as a functor of `F`. -/
def katoK16HqU (K : Type) [Field K] (M q : ℕ) :
    EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) ⥤
      AddCommGrpCat.{0} :=
  etaleK16DegreeZeroFunctor _ ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{0} q

theorem katoK16HqY_two (K : Type) [Field K] (M : ℕ) : katoK16HqY K M 2 = katoK16H2Y K (M := M) :=
  rfl

theorem katoK16HqU_two (K : Type) [Field K] (M : ℕ) : katoK16HqU K M 2 = katoK16H2U K (M := M) :=
  rfl

/-- `H^q(Y, j_*(-))` is additive. -/
theorem katoK16HqY_additive (K : Type) [Field K] (M q : ℕ) : (katoK16HqY K M q).Additive := by
  have := katoK16Add_deg0 (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))
  have := katoK16Add_Q (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))
  have := katoK16Add_gamma (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))
  have := katoK16Add_iota
  have : (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).Additive := inferInstance
  unfold katoK16HqY
  infer_instance

/-- `H^q(U, -)` is additive. -/
theorem katoK16HqU_additive (K : Type) [Field K] (M q : ℕ) : (katoK16HqU K M q).Additive := by
  have := katoK16Add_deg0 (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))
  have := katoK16Add_Q (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))
  have := katoK16Add_gamma (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))
  have := katoK16Add_iota
  have : (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).Additive := inferInstance
  unfold katoK16HqU
  infer_instance

/-- The first K16 map in degree `q`, `H^q(Y, j_* F) → H^q(U, F)`, natural in `F`. -/
def katoK16GlobalNatQ (K : Type) [Field K] (M q : ℕ) : katoK16HqY K M q ⟶ katoK16HqU K M q where
  app F := (DerivedCategory.homologyFunctor AddCommGrpCat.{0} q).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{0})).map (etaleK16GlobalArrow (katoFullOpen K M) F))
  naturality {F G} a := by
    dsimp only [katoK16HqY, katoK16HqU, Functor.comp_map, Functor.comp_obj,
      etaleK16DegreeZeroFunctor]
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      etaleK16GlobalArrow_naturality]

theorem katoK16GlobalNatQ_two (K : Type) [Field K] (M : ℕ) :
    katoK16GlobalNatQ K M 2 = katoK16GlobalNat K (M := M) := rfl

end ZInQ.Manuscript.RC.KatoSupport
