import ZInQKernel.Contrib.OneProof.RC.Even.KatoFullIwasawa
import Mathlib.RingTheory.Flat.Localization

/-! # Flatness over `fullIwasawaRing` of a `cycIwasawaRing`-algebra with `2` invertible

Write `Λ = fullIwasawaRing`, `δ = fullSign` and `π = fullProj : Λ →+* cycIwasawaRing`.

* `katoR1Sec`: the ring section `y ↦ katoFullEquiv (katoIncl (iwasawaEquiv.symm y))` of `π`
  (`katoR1_fullProj_sec`).
* `katoR1_mul_sec`: `(1 + δ) x = (1 + δ) s(π x)`; in particular `(1 + δ) · ker π = 0`.
* `katoR1_isLocalization`: `cycIwasawaRing[1/2]`, a `Λ`-algebra through `π`, is the localization of
  `Λ` away from `1 + δ` (`π (1 + δ) = 2`, `(1 + δ)^{k+1} = 2^k (1 + δ)`).
* `katoR1_flat_of_cyc`: a flat `cycIwasawaRing`-algebra `R` in which `2` is a unit is flat over `Λ`
  through `π`: it is flat over `cycIwasawaRing[1/2]`, which is a localization of both
  `cycIwasawaRing` and `Λ`.
* `katoR1_flat_atPrime`: the case `R = (cycIwasawaRing)_𝔭`. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open IwasawaLimit K16Shapiro PowerSeries

/-- The ring section `cycIwasawaRing →+* fullIwasawaRing` of `fullProj`, through `ℤ₂⟦T⟧ ⊆ ℤ₂[Δ]⟦T⟧`. -/
def katoR1Sec : cycIwasawaRing →+* fullIwasawaRing :=
  katoFullEquiv.toRingHom.comp (katoIncl.comp iwasawaEquiv.symm.toRingHom)

theorem katoR1Sec_apply (y : cycIwasawaRing) :
    katoR1Sec y = katoFullEquiv (katoIncl (iwasawaEquiv.symm y)) :=
  rfl

theorem katoR1_fullProj_sec (y : cycIwasawaRing) : fullProj (katoR1Sec y) = y := by
  rw [katoR1Sec_apply, fullProj_katoFullEquiv, katoAug_katoIncl, RingEquiv.apply_symm_apply]

theorem katoR1_fullSign_mul_self : fullSign * fullSign = 1 := by
  rw [← katoFullEquiv_C_deltaGen, ← map_mul, ← map_mul, MonoidAlgebra.single_mul_single,
    deltaGen_mul_self, mul_one, ← MonoidAlgebra.one_def, map_one, map_one]

/-- **`(1 + δ) x = (1 + δ) s(π x)`.** -/
theorem katoR1_mul_sec (x : fullIwasawaRing) :
    (1 + fullSign) * x = (1 + fullSign) * katoR1Sec (fullProj x) := by
  obtain ⟨f, rfl⟩ := katoFullEquiv.surjective x
  obtain ⟨a, b, rfl⟩ := katoLam_decomp f
  have hx : katoFullEquiv (katoIncl a + C (MonoidAlgebra.single deltaGen 1) * katoIncl b) =
      katoFullEquiv (katoIncl a) + fullSign * katoFullEquiv (katoIncl b) := by
    rw [map_add, map_mul, katoFullEquiv_C_deltaGen]
  have hp : fullProj (katoFullEquiv (katoIncl a) + fullSign * katoFullEquiv (katoIncl b)) =
      iwasawaEquiv a + iwasawaEquiv b := by
    rw [map_add, map_mul, fullProj_fullSign, one_mul, fullProj_katoFullEquiv,
      fullProj_katoFullEquiv, katoAug_katoIncl, katoAug_katoIncl]
  have ha : katoR1Sec (iwasawaEquiv a) = katoFullEquiv (katoIncl a) := by
    rw [katoR1Sec_apply, RingEquiv.symm_apply_apply]
  have hb : katoR1Sec (iwasawaEquiv b) = katoFullEquiv (katoIncl b) := by
    rw [katoR1Sec_apply, RingEquiv.symm_apply_apply]
  rw [hx, hp, map_add, ha, hb]
  linear_combination katoFullEquiv (katoIncl b) * katoR1_fullSign_mul_self

theorem katoR1_mul_eq_zero {x : fullIwasawaRing} (hx : fullProj x = 0) : (1 + fullSign) * x = 0 := by
  rw [katoR1_mul_sec, hx, map_zero, mul_zero]

theorem katoR1_fullProj_one_add : fullProj (1 + fullSign) = 2 := by
  rw [map_add, map_one, fullProj_fullSign, one_add_one_eq_two]

theorem katoR1_pow_succ (k : ℕ) : (1 + fullSign) ^ (k + 1) = 2 ^ k * (1 + fullSign) := by
  induction k with
  | zero => rw [zero_add, pow_one, pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    linear_combination (2 : fullIwasawaRing) ^ k * katoR1_fullSign_mul_self

/-- `cycIwasawaRing[1/2]`. -/
abbrev katoR1B : Type := Localization.Away (2 : cycIwasawaRing)

/-- `cycIwasawaRing[1/2]` as a `fullIwasawaRing`-algebra through `fullProj`. -/
abbrev katoR1AlgB : Algebra fullIwasawaRing katoR1B :=
  ((algebraMap cycIwasawaRing katoR1B).comp fullProj).toAlgebra

/-- **`cycIwasawaRing[1/2] = fullIwasawaRing[1/(1 + δ)]`.** -/
theorem katoR1_isLocalization :
    @IsLocalization fullIwasawaRing _ (Submonoid.powers (1 + fullSign)) katoR1B _ katoR1AlgB := by
  let := katoR1AlgB
  have hmap : ∀ x : fullIwasawaRing,
      algebraMap fullIwasawaRing katoR1B x = algebraMap cycIwasawaRing katoR1B (fullProj x) :=
    fun _ => rfl
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [hmap, map_pow, katoR1_fullProj_one_add, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (2 : cycIwasawaRing)).pow k
  · intro z
    obtain ⟨⟨y, ⟨_, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (2 : cycIwasawaRing)) z
    refine ⟨⟨katoR1Sec y, ⟨(1 + fullSign) ^ k, k, rfl⟩⟩, ?_⟩
    rw [hmap, hmap, katoR1_fullProj_sec, map_pow, katoR1_fullProj_one_add]
    exact hz
  · intro x y hxy
    rw [hmap, hmap] at hxy
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers (2 : cycIwasawaRing)) hxy
    refine ⟨⟨(1 + fullSign) ^ (k + 1), k + 1, rfl⟩, ?_⟩
    have h0 : (2 : cycIwasawaRing) ^ k * fullProj (x - y) = 0 := by
      rw [map_sub, mul_sub]
      exact sub_eq_zero.mpr hk
    have h2 : (2 : fullIwasawaRing) ^ k = katoR1Sec ((2 : cycIwasawaRing) ^ k) := by
      rw [map_pow, map_ofNat]
    have hz : (1 + fullSign) ^ (k + 1) * (x - y) = 0 := by
      rw [katoR1_pow_succ, mul_assoc, katoR1_mul_sec, ← mul_assoc, mul_comm (2 ^ k), mul_assoc, h2,
        ← map_mul, h0, map_zero, mul_zero]
    rw [mul_sub, sub_eq_zero] at hz
    exact hz

/-- **Flatness over `fullIwasawaRing`.** A flat `cycIwasawaRing`-algebra in which `2` is a unit is
flat over `fullIwasawaRing` through `fullProj`. -/
theorem katoR1_flat_of_cyc (R : Type) [CommRing R] [Algebra cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) [Module.Flat cycIwasawaRing R] :
    @Module.Flat fullIwasawaRing R _ _
      ((algebraMap cycIwasawaRing R).comp fullProj).toAlgebra.toModule := by
  have h2' : IsUnit (algebraMap cycIwasawaRing R 2) := by rwa [map_ofNat]
  let iB : Algebra katoR1B R := (IsLocalization.Away.lift (2 : cycIwasawaRing) h2').toAlgebra
  have hT : @IsScalarTower cycIwasawaRing katoR1B R Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun y => (IsLocalization.Away.lift_eq (2 : cycIwasawaRing) h2' y).symm
  have : IsScalarTower cycIwasawaRing katoR1B R := hT
  have : Module.Flat katoR1B R :=
    (Module.flat_iff_of_isLocalization katoR1B (Submonoid.powers (2 : cycIwasawaRing)) R).mpr
      inferInstance
  let : Algebra fullIwasawaRing katoR1B := katoR1AlgB
  let : Algebra fullIwasawaRing R := ((algebraMap cycIwasawaRing R).comp fullProj).toAlgebra
  have : IsLocalization (Submonoid.powers (1 + fullSign)) katoR1B := katoR1_isLocalization
  have : IsScalarTower fullIwasawaRing katoR1B R :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq (2 : cycIwasawaRing) h2' (fullProj x)).symm
  exact (Module.flat_iff_of_isLocalization katoR1B (Submonoid.powers (1 + fullSign)) R).mp
    inferInstance

/-- **The case `R = (cycIwasawaRing)_𝔭`.** -/
theorem katoR1_flat_atPrime (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime]
    (h2 : IsUnit (2 : Localization.AtPrime 𝔭)) :
    @Module.Flat fullIwasawaRing (Localization.AtPrime 𝔭) _ _
      ((algebraMap cycIwasawaRing (Localization.AtPrime 𝔭)).comp fullProj).toAlgebra.toModule :=
  have : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) :=
    IsLocalization.flat _ 𝔭.primeCompl
  katoR1_flat_of_cyc (Localization.AtPrime 𝔭) h2

end ZInQ.Manuscript.RC.Even
