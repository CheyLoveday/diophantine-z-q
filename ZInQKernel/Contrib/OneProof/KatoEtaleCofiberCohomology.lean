module

public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedSupport
public import Mathlib.Algebra.Homology.SingleHomology

/-! Cohomology sheaves of the localization cofiber. For the actual arrow
`f_* F[0] ⟶ Rf_* F`, the cofiber has no cohomology sheaves in degrees `≤ 0`,
and in degrees `≥ 1` the second map of the triangle identifies the higher
direct images `R^q f_* F` with the cohomology sheaves of the cofiber. In
particular, stalk formulas for `R^q j_* F` apply to the cofiber itself. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section General

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]

omit [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] in
/-- A left exact functor preserves quasi-isomorphy in degree zero between
complexes concentrated in nonnegative degrees. -/
theorem quasiIsoAt_zero_map_of_leftExact {K L : CochainComplex A ℤ} (a : K ⟶ L)
    [K.IsStrictlyGE 0] [L.IsStrictlyGE 0] [QuasiIsoAt a 0] :
    QuasiIsoAt ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map a) 0 := by
  have hp : (ComplexShape.up ℤ).prev 0 < 0 := by rw [CochainComplex.prev]; lia
  have hK : (K.sc 0).f = 0 := (K.isZero_of_isStrictlyGE 0 _ hp).eq_of_src _ _
  have hL : (L.sc 0).f = 0 := (L.isZero_of_isStrictlyGE 0 _ hp).eq_of_src _ _
  have := Functor.preservesLeftHomology_of_zero_f G (K.sc 0) hK
  have := Functor.preservesLeftHomology_of_zero_f G (L.sc 0) hL
  have hφ : QuasiIsoAt a 0 := inferInstance
  rw [quasiIsoAt_iff] at hφ ⊢
  exact ShortComplex.quasiIso_map_of_preservesLeftHomology G
    ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) 0).map a)

omit [Abelian A] [HasDerivedCategory A] [EnoughInjectives A] [G.Additive]
  [PreservesFiniteLimits G] in
/-- Degree `n` cohomology of a map of bounded-below complexes, computed in the
derived category, detects quasi-isomorphy in degree `n`. -/
theorem plusQ_homology_isIso_iff {M N : CochainComplex.Plus B} (f : M ⟶ N) (n : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor B n).map
      (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map f))) ↔ QuasiIsoAt f.hom n := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso B)
    (DerivedCategory.homologyFunctor B n)) f).trans
      (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors B n) f.hom)

/-- Degree-zero cohomology of the right-derived unit at a complex in
nonnegative degrees is an isomorphism; this is left exactness. -/
theorem rightDerivedFunctorPlusUnit_homology_zero_isIso (K : CochainComplex.Plus A)
    [K.obj.IsStrictlyGE 0] :
    IsIso ((DerivedCategory.homologyFunctor B 0).map
      (DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app K))) := by
  obtain ⟨I, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  let L := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
  have : L.obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff I.obj (InjectiveObject.ι A) 0).mpr
      inferInstance
  have : IsIso (G.rightDerivedFunctorPlusUnit.app L) := by dsimp [L]; infer_instance
  have : QuasiIso a.hom := ha
  have : IsIso (DerivedCategory.Plus.Q.map a) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso A) a ha
  let H := DerivedCategory.homologyFunctor B 0
  have hGa : IsIso (H.map (DerivedCategory.Plus.ι.map
      (DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map a)))) :=
    (plusQ_homology_isIso_iff _ 0).mpr (quasiIsoAt_zero_map_of_leftExact G a.hom)
  have hnat := G.rightDerivedFunctorPlusUnit.naturality a
  have w : H.map (DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app K)) ≫
      H.map (DerivedCategory.Plus.ι.map
        (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a))) =
      H.map (DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map a))) ≫
        H.map (DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app L)) := by
    rw [← H.map_comp, ← H.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun φ => H.map (DerivedCategory.Plus.ι.map φ)) hnat.symm
  exact IsIso.of_isIso_fac_right w

omit [PreservesFiniteLimits G] in
/-- The right-derived functor of a complex in nonnegative degrees has no
cohomology in negative degrees. -/
theorem rightDerivedFunctorPlus_homology_isZero_of_neg (K : CochainComplex.Plus A)
    [K.obj.IsStrictlyGE 0] (q : ℤ) (hq : q < 0) :
    IsZero ((DerivedCategory.homologyFunctor B q).obj (DerivedCategory.Plus.ι.obj
      (G.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)))) := by
  obtain ⟨I, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  let L := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
  have hL : L.obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff I.obj (InjectiveObject.ι A) 0).mpr
      inferInstance
  have : IsIso (G.rightDerivedFunctorPlusUnit.app L) := by dsimp [L]; infer_instance
  have : IsIso (DerivedCategory.Plus.Q.map a) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso A) a ha
  let e : G.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
      DerivedCategory.Plus.Q.obj (G.mapCochainComplexPlus.obj L) :=
    G.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map a)) ≪≫
      (asIso (G.rightDerivedFunctorPlusUnit.app L)).symm
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor B q).mapIso
    (DerivedCategory.Plus.ι.mapIso e ≪≫ (DerivedCategory.Plus.QCompιIso B).app _) ≪≫
      (DerivedCategory.homologyFunctorFactors B q).app _)
  exact ShortComplex.isZero_homology_of_isZero_X₂
    (S := ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj).sc q)
    (G.map_isZero (L.obj.isZero_of_isStrictlyGE 0 q hq))

omit [Abelian A] [HasDerivedCategory A] [EnoughInjectives A] in
/-- Cohomology of a distinguished triangle whose first term is a sheaf in degree
zero, mapping isomorphically on degree-zero cohomology to a second term with no
negative cohomology: the cone has no cohomology in degrees `≤ 0`, and the second
map is an isomorphism on cohomology in degrees `≥ 1`. -/
theorem homology_cofiber_of_degreeZero {T : Triangle (DerivedCategory B)}
    (hT : T ∈ distTriang _)
    (h₁ : ∀ q : ℤ, q ≠ 0 → IsZero ((DerivedCategory.homologyFunctor B q).obj T.obj₁))
    (h₀ : IsIso ((DerivedCategory.homologyFunctor B 0).map T.mor₁))
    (h₂ : ∀ q : ℤ, q < 0 → IsZero ((DerivedCategory.homologyFunctor B q).obj T.obj₂)) :
    (∀ q : ℤ, q ≤ 0 → IsZero ((DerivedCategory.homologyFunctor B q).obj T.obj₃)) ∧
    (∀ q : ℤ, 1 ≤ q → IsIso ((DerivedCategory.homologyFunctor B q).map T.mor₂)) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have hex := DerivedCategory.HomologySequence.exact₃ T hT q (q + 1)
    have hg : DerivedCategory.HomologySequence.δ T q (q + 1) = 0 := by
      by_cases hq1 : q + 1 = 0
      · have hc := DerivedCategory.HomologySequence.δ_comp T hT q (q + 1)
        have : IsIso ((DerivedCategory.homologyFunctor B (q + 1)).map T.mor₁) := by
          rw [hq1]; exact h₀
        exact (cancel_mono ((DerivedCategory.homologyFunctor B (q + 1)).map T.mor₁)).mp
          (hc.trans zero_comp.symm)
      · exact (h₁ (q + 1) hq1).eq_of_tgt _ _
    have hf : (DerivedCategory.homologyFunctor B q).map T.mor₂ = 0 := by
      rcases lt_or_eq_of_le hq with hlt | rfl
      · exact (h₂ q hlt).eq_of_src _ _
      · have hc : (DerivedCategory.homologyFunctor B 0).map T.mor₁ ≫
            (DerivedCategory.homologyFunctor B 0).map T.mor₂ = 0 := by
          rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero]
        exact (cancel_epi ((DerivedCategory.homologyFunctor B 0).map T.mor₁)).mp
          (hc.trans comp_zero.symm)
    exact hex.isZero_X₂ hf hg
  · have hm : Mono ((DerivedCategory.homologyFunctor B q).map T.mor₂) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT q).mpr
        ((h₁ q (by lia)).eq_of_src _ _)
    have he : Epi ((DerivedCategory.homologyFunctor B q).map T.mor₂) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT q (q + 1)).mpr
        ((h₁ (q + 1) (by lia)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _

end General

local instance etaleCofiberCohomologyDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

/-- For the actual arrow `f_* F[0] ⟶ Rf_* F` and any distinguished triangle on
it, the cofiber has no cohomology sheaves in degrees `≤ 0`, and in degrees
`≥ 1` the actual second map identifies `R^q f_* F` with the cohomology sheaves
of the cofiber. -/
theorem etaleLocalizationCofiber_homology {X Y : Scheme.{u}} (f : X ⟶ Y) (F : EtaleAb X)
    {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow f F) g h ∈ distTriang _) :
    (∀ q : ℤ, q ≤ 0 → IsZero ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj
      (DerivedCategory.Plus.ι.obj B))) ∧
    (∀ q : ℤ, 1 ≤ q → IsIso ((DerivedCategory.homologyFunctor (EtaleAb Y) q).map
      (DerivedCategory.Plus.ι.map g))) := by
  let K := etaleSheafInDegreeZero X F
  have : K.obj.IsStrictlyGE 0 := by
    dsimp only [K]
    unfold etaleSheafInDegreeZero
    infer_instance
  let T := DerivedCategory.Plus.ι.mapTriangle.obj (Triangle.mk (etaleLocalizationArrow f F) g h)
  have hT' : T ∈ distTriang _ := DerivedCategory.Plus.ι.map_distinguished _ hT
  refine homology_cofiber_of_degreeZero hT' ?_ ?_ ?_
  · intro q hq
    refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ q).mapIso
      ((DerivedCategory.Plus.QCompιIso _).app _) ≪≫ (DerivedCategory.homologyFunctorFactors _ q).app _)
    exact HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ q hq
  · change IsIso ((DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Plus.ι.map
      (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso f F).inv ≫
        etaleDirectImageToDerived f F)))
    rw [Functor.map_comp, Functor.map_comp]
    have := rightDerivedFunctorPlusUnit_homology_zero_isIso (etaleDirectImage f AddCommGrpCat.{u}) K
    change IsIso (_ ≫ (DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Plus.ι.map
      ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K)))
    infer_instance
  · intro q hq
    exact rightDerivedFunctorPlus_homology_isZero_of_neg (etaleDirectImage f AddCommGrpCat.{u}) K q hq

/-- For an open immersion, the higher direct images `R^q j_* F`, `q ≥ 1`, vanish
on the open: they are the cohomology sheaves of the cofiber, which restricts to
zero there. -/
theorem etaleHigherDirectImage_zero_on_open {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (F : EtaleAb X) (q : ℤ) (hq : 1 ≤ q) :
    IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((DerivedCategory.homologyFunctor (EtaleAb Y) q).obj (DerivedCategory.Plus.ι.obj
        ((etaleDerivedDirectImage j).obj (DerivedCategory.Plus.Q.obj
          (etaleSheafInDegreeZero X F)))))) := by
  obtain ⟨B, g, h, hT⟩ := distinguished_cocone_triangle (etaleLocalizationArrow j F)
  have hi := (etaleLocalizationCofiber_homology j F g h hT).2 q hq
  exact (etaleOrdinaryRestriction_homology_isZero j
    (etaleLocalizationCofiber_zero_on_open j F g h hT) q).of_iso
      ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).mapIso
        (asIso ((DerivedCategory.homologyFunctor _ q).map (DerivedCategory.Plus.ι.map g))))

open NumberField in
/-- K16: the actual cofiber on `Spec 𝓞_K[1/2]` of `j_* F[0] ⟶ Rj_* F`, for
`j : Spec 𝓞_K[1/(2M)] ⟶ Spec 𝓞_K[1/2]`, has no cohomology sheaves in degrees
`≤ 0`, and its cohomology sheaves in degrees `≥ 1` are `R^q j_* F` via the
actual triangle map. -/
theorem katoLocalizationCofiber_homology (K : Type u) [Field K] (M : ℕ)
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    {B : DerivedCategory.Plus
      (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (katoFullLocalizationArrow K M F) g h ∈ distTriang _) :
    (∀ q : ℤ, q ≤ 0 → IsZero ((DerivedCategory.homologyFunctor _ q).obj
      (DerivedCategory.Plus.ι.obj B))) ∧
    (∀ q : ℤ, 1 ≤ q → IsIso ((DerivedCategory.homologyFunctor _ q).map
      (DerivedCategory.Plus.ι.map g))) :=
  etaleLocalizationCofiber_homology (katoFullOpen K M) F g h hT

end ZInQ.Manuscript.RC.KatoSupport
