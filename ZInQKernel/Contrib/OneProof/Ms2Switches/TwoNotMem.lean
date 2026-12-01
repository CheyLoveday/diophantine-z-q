import Mathlib

/-!
# The prime `2` in `ℤ_[2]⟦X⟧`

Let `Λ = PowerSeries ℤ_[2]`. We show that `2` is a prime element of `Λ`, that a height-one
prime of `Λ` different from `(2)` does not contain `2`, and hence that `2` is nonzero in the
residue field of the localization of `Λ` at such a prime.
-/

namespace ZInQ.Contrib.OneProof.Ms2Switches

open PowerSeries

/-- Reduction of coefficients modulo `2`. -/
noncomputable abbrev redTwo : PowerSeries ℤ_[2] →+* PowerSeries (ZMod 2) :=
  PowerSeries.map (PadicInt.toZMod (p := 2))

lemma coeff_dvd_of_toZMod_eq_zero {c : ℤ_[2]} (h : PadicInt.toZMod c = 0) : (2 : ℤ_[2]) ∣ c := by
  have hc : c ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hc
  exact_mod_cast hc

lemma two_dvd_iff_redTwo_eq_zero (f : PowerSeries ℤ_[2]) :
    (2 : PowerSeries ℤ_[2]) ∣ f ↔ redTwo f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul, map_ofNat]
    have : (2 : PowerSeries (ZMod 2)) = 0 := by
      rw [show (2 : PowerSeries (ZMod 2)) = PowerSeries.C (2 : ZMod 2) by
        rw [map_ofNat]]
      rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [this, zero_mul]
  · intro h
    have hc : ∀ n, (2 : ℤ_[2]) ∣ coeff n f := fun n => by
      apply coeff_dvd_of_toZMod_eq_zero
      have := congrArg (coeff n) h
      rwa [coeff_map, map_zero] at this
    refine ⟨PowerSeries.mk fun n => Classical.choose (hc n), PowerSeries.ext fun n => ?_⟩
    rw [show (2 : PowerSeries ℤ_[2]) = PowerSeries.C (2 : ℤ_[2]) by rw [map_ofNat],
      coeff_C_mul, coeff_mk]
    exact Classical.choose_spec (hc n)

lemma ker_redTwo : RingHom.ker redTwo = Ideal.span {(2 : PowerSeries ℤ_[2])} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, two_dvd_iff_redTwo_eq_zero]

lemma two_ne_zero_powerSeries : (2 : PowerSeries ℤ_[2]) ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := ℤ_[2])) h
  rw [map_ofNat, map_zero] at this
  exact two_ne_zero this

theorem prime_two_powerSeries : Prime (2 : PowerSeries ℤ_[2]) := by
  rw [← Ideal.span_singleton_prime two_ne_zero_powerSeries, ← ker_redTwo]
  exact RingHom.ker_isPrime _

theorem prime_C_two_powerSeries : Prime (PowerSeries.C (2 : ℤ_[2])) := by
  rw [map_ofNat]
  exact prime_two_powerSeries

instance isPrime_span_two : (Ideal.span {(2 : PowerSeries ℤ_[2])}).IsPrime :=
  (Ideal.span_singleton_prime two_ne_zero_powerSeries).2 prime_two_powerSeries

theorem two_not_mem_of_height_one (P : Ideal (PowerSeries ℤ_[2])) [P.IsPrime]
    (hP : P.height = 1) (hne : P ≠ Ideal.span {2}) : (2 : PowerSeries ℤ_[2]) ∉ P := by
  intro h2
  have hle : Ideal.span {(2 : PowerSeries ℤ_[2])} ≤ P := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact h2
  have hlt : Ideal.span {(2 : PowerSeries ℤ_[2])} < P := lt_of_le_of_ne hle (Ne.symm hne)
  have hbot : (⊥ : Ideal (PowerSeries ℤ_[2])) < Ideal.span {2} := by
    rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
    exact two_ne_zero_powerSeries
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h2' := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [Ideal.height_bot, zero_add] at h1
  rw [hP] at h2'
  have : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add h1 le_rfl) h2'
  exact absurd this (by decide)

theorem two_ne_zero_residue (P : Ideal (PowerSeries ℤ_[2])) [P.IsPrime]
    (hP : P.height = 1) (hne : P ≠ Ideal.span {2}) :
    (2 : IsLocalRing.ResidueField (Localization.AtPrime P)) ≠ 0 := by
  have h : (2 : IsLocalRing.ResidueField (Localization.AtPrime P)) =
      IsLocalRing.residue _ (algebraMap (PowerSeries ℤ_[2]) (Localization.AtPrime P) 2) := by
    rw [map_ofNat, map_ofNat]
  rw [h, Ne, IsLocalRing.residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P]
  exact two_not_mem_of_height_one P hP hne

theorem ringChar_residue_ne_two (P : Ideal (PowerSeries ℤ_[2])) [P.IsPrime]
    (hP : P.height = 1) (hne : P ≠ Ideal.span {2}) :
    ringChar (IsLocalRing.ResidueField (Localization.AtPrime P)) ≠ 2 := by
  intro h
  apply two_ne_zero_residue P hP hne
  have := ringChar.Nat.cast_ringChar (R := IsLocalRing.ResidueField (Localization.AtPrime P))
  rw [h] at this
  exact_mod_cast this

end ZInQ.Contrib.OneProof.Ms2Switches
