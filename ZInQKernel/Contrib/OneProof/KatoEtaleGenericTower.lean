import ZInQKernel.Contrib.OneProof.KatoEtaleGenericGalois
import ZInQKernel.Contrib.OneProof.KatoEtaleCycTowerTrace
import ZInQKernel.Contrib.OneProof.KatoEtaleR1BaseChange
import ZInQKernel.Contrib.OneProof.KatoEtaleCycRoots

/-! # The generic-point square of the cyclotomic tower

For `Kn n = ℚ(ζ_{2^{n+2}})`, `U = Spec 𝓞_ℚ[1/(2M)]`, `U_n = Spec 𝓞_{Kn n}[1/(2M)]`,
`πU : U_n ⟶ U`, the generic points `ηQ : Spec ℚ ⟶ U`, `ηn : Spec (Kn n) ⟶ U_n` and
`ε n : Spec (Kn n) ⟶ Spec ℚ`:

* `katoGT_isPullback`: the square `ε n`, `ηn`, `ηQ`, `πU` is cartesian, i.e.
  `Spec (Kn n) = Spec ℚ ×_U U_n`. Ring level: `Kn n` is the localization of
  `𝓞_{Kn n}[1/(2M)]` at the nonzero elements of `𝓞_ℚ[1/(2M)]`.
* `katoGTBaseChange`: `πU^{-1} ηQ_* ≅ ηn_* (ε n)^{-1}` (étale base change).
* `katoGTCompIso`: `πU_* ηn_* ≅ ηQ_* (ε n)_*`.
* `katoGTAdjunction`: `(ε n)^{-1} ⊣ (ε n)_*`.
* Field-embedding data `Kn n ⟶ Ω = ℚ̄` so that `galoisSheaf ηn Ω` is defined.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NumberField
open scoped nonZeroDivisors

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois

section Rings

variable (K : Type) [Field K] [NumberField K] (M : ℕ) [NeZero M]

/-- The ring map `𝓞_K[1/(2M)] ⟶ K` underlying `k16GenericPoint`, as an algebra. -/
abbrev katoGTAlgebra : Algebra (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) K :=
  (IsLocalization.Away.lift ((2 : 𝓞 K) * (M : 𝓞 K))
    (k16_isUnit_twoM K M (NeZero.ne M))).toAlgebra

attribute [local instance] katoGTAlgebra

theorem katoGT_algebraMap_apply (x : 𝓞 K) :
    algebraMap (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) K
      (algebraMap (𝓞 K) (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) x) =
        algebraMap (𝓞 K) K x :=
  IsLocalization.lift_eq _ x

/-- `𝓞_K ⟶ 𝓞_K[1/(2M)] ⟶ K` is a scalar tower. -/
theorem katoGT_isScalarTower :
    IsScalarTower (𝓞 K) (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) K :=
  IsScalarTower.of_algebraMap_eq fun x => (katoGT_algebraMap_apply K M x).symm

/-- `K` is the fraction field of `𝓞_K[1/(2M)]`. -/
theorem katoGT_isFractionRing :
    IsFractionRing (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) K :=
  have := katoGT_isScalarTower K M
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers ((2 : 𝓞 K) * (M : 𝓞 K))) _ K

end Rings

section Square

variable (n M : ℕ) [NeZero M]

attribute [local instance] katoGTAlgebra

/-- The commutative square of rings `𝓞_ℚ[1/(2M)] ⟶ 𝓞_{Kn n}[1/(2M)] ⟶ Kn n`,
`𝓞_ℚ[1/(2M)] ⟶ ℚ ⟶ Kn n`. -/
theorem katoGT_ring_comm :
    (algebraMap ℚ (Kn n)).comp
        (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ) =
      (algebraMap (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) (Kn n)).comp
        (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
          (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
  ext x
  simp only [RingHom.comp_apply]
  rw [katoGT_algebraMap_apply, ← IsScalarTower.algebraMap_apply (𝓞 ℚ)
      (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))),
    IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 (Kn n))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))),
    katoGT_algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- `Kn n` is the localization of `𝓞_{Kn n}[1/(2M)]` at the nonzero elements of
`𝓞_ℚ[1/(2M)]`. -/
theorem katoGT_isLocalization :
    IsLocalization ((Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))⁰.map
        (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
          (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))))
      (Kn n) := by
  have hQ := katoGT_isFractionRing ℚ M
  have hT := katoGT_isScalarTower (Kn n) M
  have h1 : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 (Kn n)) ℤ⁰) (Kn n) :=
    IsIntegralClosure.isLocalization ℤ ℚ (Kn n) (𝓞 (Kn n))
  have hle : Submonoid.powers ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))) ≤
      Algebra.algebraMapSubmonoid (𝓞 (Kn n)) ℤ⁰ := by
    refine Submonoid.powers_le.mpr ⟨2 * (M : ℤ), mem_nonZeroDivisors_of_ne_zero
      (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))), ?_⟩
    simp
  have h2 := IsLocalization.isLocalization_of_submonoid_le
    (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) (Kn n)
    (Submonoid.powers ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))
    (Algebra.algebraMapSubmonoid (𝓞 (Kn n)) ℤ⁰) hle
  refine IsLocalization.of_le (M := (Algebra.algebraMapSubmonoid (𝓞 (Kn n)) ℤ⁰).map
    (algebraMap (𝓞 (Kn n)) (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))))
    (h₁ := ?_) (h₂ := ?_)
  · rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨algebraMap ℤ (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) m,
      mem_nonZeroDivisors_of_ne_zero ?_, ?_⟩
    · intro h
      have h' := congrArg (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ) h
      rw [eq_intCast, map_intCast, map_zero, Int.cast_eq_zero] at h'
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hm) h'
    · simp
  · rintro _ ⟨x, hx, rfl⟩
    rw [← RingHom.comp_apply, ← katoGT_ring_comm, RingHom.comp_apply, isUnit_iff_ne_zero,
      map_ne_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hx

/-- The ring-level pushout square. -/
theorem katoGT_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
        (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))))
      (CommRingCat.ofHom (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ))
      (CommRingCat.ofHom
        (algebraMap (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) (Kn n)))
      (CommRingCat.ofHom (algebraMap ℚ (Kn n))) := by
  have hQ := katoGT_isFractionRing ℚ M
  have := katoGT_isLocalization n M
  exact CommRingCat.isPushout_of_isLocalization _ _ (katoGT_ring_comm n M)
    (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))⁰

end Square

/-- `ε n : Spec (Kn n) ⟶ Spec ℚ`. -/
abbrev katoGTEps (n : ℕ) : Spec (CommRingCat.of (Kn n)) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Kn n)))

/-- The generic point `ηQ : Spec ℚ ⟶ U`. -/
abbrev katoGTEtaQ (M : ℕ) [NeZero M] : Spec (CommRingCat.of ℚ) ⟶ katoTowU M :=
  k16GenericPoint ℚ M (NeZero.ne M)

/-- The generic point `ηn : Spec (Kn n) ⟶ U_n`. -/
abbrev katoGTEtaN (n M : ℕ) [NeZero M] : Spec (CommRingCat.of (Kn n)) ⟶ katoTowUn n M :=
  k16GenericPoint (Kn n) M (NeZero.ne M)

/-- `ℚ ⟶ Kn n` is étale. -/
instance katoGT_algebraEtale (n : ℕ) : Algebra.Etale ℚ (Kn n) where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℚ (Kn n)
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- `ε n` is étale. -/
instance katoGTEps_etale (n : ℕ) : Etale (katoGTEps n) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- **(G1)** `Spec (Kn n) = Spec ℚ ×_U U_n`. -/
theorem katoGT_isPullback (n M : ℕ) [NeZero M] :
    IsPullback (katoGTEps n) (katoGTEtaN n M) (katoGTEtaQ M) (katoTowPiU n M) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (katoGT_isPushout n M)).flip

/-- **(G1)**, with the generic points written with an explicit `M ≠ 0`. -/
theorem katoGT_isPullback' (n M : ℕ) (hM : M ≠ 0) :
    IsPullback (katoGTEps n) (k16GenericPoint (Kn n) M hM) (k16GenericPoint ℚ M hM)
      (katoTowPiU n M) :=
  haveI : NeZero M := ⟨hM⟩
  katoGT_isPullback n M

/-- The square `ηn ≫ πU = ε n ≫ ηQ`. -/
theorem katoGT_comm (n M : ℕ) [NeZero M] :
    katoGTEtaN n M ≫ katoTowPiU n M = katoGTEps n ≫ katoGTEtaQ M :=
  (katoGT_isPullback n M).w.symm

/-- **(G2)** Base change at the generic points:
`πU^{-1} ηQ_* ≅ ηn_* (ε n)^{-1}`. -/
def katoGTBaseChange (n M : ℕ) [NeZero M] :
    etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ≅
      etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoGTEtaN n M) AddCommGrpCat.{0} :=
  etaleR1DirectImageBaseChange (katoGTEtaQ M) (katoTowPiU n M) (katoGTEps n) (katoGTEtaN n M)
    (katoGT_isPullback n M)

/-- Direct images along equal morphisms are isomorphic. -/
def katoGTDirectImageCongr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) :
    etaleDirectImage f AddCommGrpCat.{0} ≅ etaleDirectImage g AddCommGrpCat.{0} :=
  eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{0}) h)

/-- **(G3)** `πU_* ηn_* ≅ ηQ_* (ε n)_*`. -/
def katoGTCompIso (n M : ℕ) [NeZero M] :
    etaleDirectImage (katoGTEtaN n M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      etaleDirectImage (katoGTEps n) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0} :=
  etaleDirectImageComp _ _ _ ≪≫ katoGTDirectImageCongr (katoGT_comm n M) ≪≫
    (etaleDirectImageComp _ _ _).symm

/-- **(G4)** `(ε n)^{-1} ⊣ (ε n)_*`. -/
def katoGTAdjunction (n : ℕ) :
    etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat.{0} ⊣
      etaleDirectImage (katoGTEps n) AddCommGrpCat.{0} :=
  etaleOrdinaryRestrictionAdjunction (katoGTEps n) AddCommGrpCat.{0}

section Embedding

/-- `Ω = ℚ̄`. -/
abbrev katoGTOmega : Type := AlgebraicClosure ℚ

/-- A `ℚ`-embedding `Kn n ⟶ ℚ̄`: the compatible embedding `katoCREmb n`. -/
def katoGTEmb (n : ℕ) : Kn n →ₐ[ℚ] katoGTOmega :=
  katoCREmb n

/-- `Kn n ⟶ ℚ̄` as an algebra. -/
instance katoGTAlgebraOmega (n : ℕ) : Algebra (Kn n) katoGTOmega :=
  (katoGTEmb n).toRingHom.toAlgebra

instance katoGTScalarTowerOmega (n : ℕ) : IsScalarTower ℚ (Kn n) katoGTOmega :=
  IsScalarTower.of_algebraMap_eq fun x => ((katoGTEmb n).commutes x).symm

instance katoGTIsSepClosedOmega : IsSepClosed katoGTOmega := inferInstance

instance katoGTIsAlgebraicOmega (n : ℕ) : Algebra.IsAlgebraic (Kn n) katoGTOmega :=
  Algebra.IsAlgebraic.tower_top (K := ℚ) (L := Kn n) (A := katoGTOmega)

instance katoGTIsSeparableOmega (n : ℕ) : Algebra.IsSeparable (Kn n) katoGTOmega :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- **(G5)** The Galois sheaf along `ηn` is defined. -/
abbrev katoGTGaloisSheaf (n M : ℕ) [NeZero M] :
    DiscreteGMod (katoGTOmega ≃ₐ[Kn n] katoGTOmega) ⥤
      Sheaf (katoTowUn n M).smallEtaleTopology AddCommGrpCat.{0} :=
  galoisSheaf (katoGTEtaN n M) katoGTOmega

end Embedding

end ZInQ.Manuscript.RC.KatoSupport
