import Mathlib
import ZInQKernel.Contrib.OneProof.K16KatoModularLevel

/-!
# `E_ℓ` has multiplicative reduction at `3`, and `3 ∥ N(f)` (lane (d)'s P3a′ input)

PROVED:

* `isMinimal_of_valuation_c₄_eq_one`: an integral Weierstrass model over the fraction field of a
  DVR whose `c₄` is a unit is minimal (Mathlib's `IsMinimal`), since `c₄(C • W) = u⁻⁴ c₄(W)` forces
  `v(u⁻¹) ≤ 1` and `Δ(C • W) = u⁻¹² Δ(W)`;
* **`ecurve_hasMultiplicativeReduction_three`**: for `3 ∤ ℓ`, `E_ℓ ⊗ ℚ₃` has multiplicative
  reduction over `ℤ₃` (Mathlib's `HasMultiplicativeReduction`): the model `⟨0, 2ℓ, 0, −3ℓ², 0⟩` has
  `c₄ = 208 ℓ²` prime to `3` and `Δ = 2304 ℓ⁶ = 2⁸ 3² ℓ⁶`;
* `not_three_dvd_of_adm`, `ecurve_hasMultiplicativeReduction_three_of_adm`: every admissible
  `ℓ` (`ℓ ≡ 11 (mod 12)`) has `3 ∤ ℓ`, so every `E_ℓ` of the theorem's domain qualifies;
* **`three_exact_katoLevel_and_mult`**: `(3 ∣ W.N ∧ ¬ 3² ∣ W.N) ∧ E_ℓ` has multiplicative reduction
  at `3`, from the leaf `KatoLevelMult W`; `katoLevel_not_isSquare`: `W.N` is not a perfect square.

The leaf `KatoLevelMult` (stated, not proved) reads BCDT's level as the conductor, with exponent
`1` at a prime of multiplicative reduction.

Local instances: `fact3`, `E3_isIntegral`.
-/

noncomputable section

namespace ZInQ.Contrib.EcurveMultThree

open WeierstrassCurve IsDedekindDomain

section Minimal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (R K) in
/-- The valuation of `K` at the maximal ideal of `R`. -/
abbrev vK : Valuation K (WithZero (Multiplicative ℤ)) :=
  HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)

/-- An integral curve has integral `c₄` (PROVED). -/
theorem valuation_c₄_le_one (W : WeierstrassCurve K) [h : W.IsIntegral R] : vK R K W.c₄ ≤ 1 := by
  obtain ⟨W₀, rfl⟩ := h.integral
  rw [WeierstrassCurve.baseChange, map_c₄]
  exact HeightOneSpectrum.valuation_le_one _ _

/-- **An integral model whose `c₄` is a unit is minimal** (PROVED). -/
theorem isMinimal_of_valuation_c₄_eq_one (W : WeierstrassCurve K) [hW : W.IsIntegral R]
    (hc : vK R K W.c₄ = 1) : W.IsMinimal R := by
  rw [isMinimal_iff]
  refine ⟨show (1 : VariableChange K) • W |>.IsIntegral R by rw [one_smul]; exact hW,
    fun C hC _ => ?_⟩
  have hu : vK R K (C.u⁻¹ : Kˣ) ≤ 1 := by
    have h4 := @valuation_c₄_le_one R _ _ _ K _ _ _ (C • W) hC
    rw [variableChange_c₄, map_mul, hc, mul_one, map_pow] at h4
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).mp h4
  change valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W)
  rw [one_smul]
  unfold valuation_Δ_aux
  rw [dite_eq_left_of_eq_true (eq_true hC), dite_eq_left_of_eq_true (eq_true hW)]
  change vK R K (C • W).Δ ≤ vK R K W.Δ
  rw [variableChange_Δ, map_mul, map_pow]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)

end Minimal

section Three

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16KatoTwist

/-- The `3`-adic valuation of `ℚ₃` (at the maximal ideal of `ℤ₃`). -/
abbrev v3 : Valuation ℚ_[3] (WithZero (Multiplicative ℤ)) := vK ℤ_[3] ℚ_[3]

local instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem v3_int (n : ℤ) :
    v3 (n : ℚ_[3]) = (IsDiscreteValuationRing.maximalIdeal ℤ_[3]).intValuation n := by
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ_[3])
    (IsDiscreteValuationRing.maximalIdeal ℤ_[3]) (n : ℤ_[3])
  simpa using h

theorem v3_int_eq_one_iff (n : ℤ) : v3 (n : ℚ_[3]) = 1 ↔ ¬ (3 : ℤ) ∣ n := by
  rw [v3_int, HeightOneSpectrum.intValuation_eq_one_iff]
  change (n : ℤ_[3]) ∉ IsLocalRing.maximalIdeal ℤ_[3] ↔ _
  rw [IsLocalRing.notMem_maximalIdeal, PadicInt.isUnit_iff]
  have h1 := PadicInt.norm_int_lt_one_iff_dvd (p := 3) n
  have := PadicInt.norm_le_one (n : ℤ_[3])
  push_cast at h1
  constructor
  · intro h hd; have := h1.mpr hd; rw [h] at this; exact lt_irrefl 1 this
  · intro h; exact le_antisymm this (not_lt.mp fun hlt => h (h1.mp hlt))

/-- `E_ℓ ⊗ ℚ₃`. -/
abbrev E3 (ℓ : ℕ) : WeierstrassCurve ℚ_[3] := (Ecurve ℓ).baseChange ℚ_[3]

theorem E3_eq (ℓ : ℕ) : E3 ℓ = ((katoEcurveZ ℓ).map (Int.castRingHom ℤ_[3])).baseChange ℚ_[3] := by
  rw [E3, ← katoEcurveZ_map, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg _ (RingHom.ext_int _ _)

local instance E3_isIntegral (ℓ : ℕ) : (E3 ℓ).IsIntegral ℤ_[3] := ⟨⟨_, E3_eq ℓ⟩⟩

theorem E3_c₄ (ℓ : ℕ) : (E3 ℓ).c₄ = ((208 * (ℓ : ℤ) ^ 2 : ℤ) : ℚ_[3]) := by
  rw [E3_eq, WeierstrassCurve.baseChange, map_c₄, map_c₄]
  simp only [katoEcurveZ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    map_add, map_sub, map_mul, map_pow, map_neg, map_natCast, map_ofNat, map_zero,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
  ring

theorem E3_Δ (ℓ : ℕ) : (E3 ℓ).Δ = ((2304 * (ℓ : ℤ) ^ 6 : ℤ) : ℚ_[3]) := by
  rw [E3_eq, WeierstrassCurve.baseChange, map_Δ, map_Δ, katoEcurveZ_Δ]
  simp only [map_mul, map_pow, map_natCast, map_ofNat, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Int.cast_ofNat]

/-- **`E_ℓ` has multiplicative reduction at `3`** when `3 ∤ ℓ` (PROVED: the integral model
`⟨0, 2ℓ, 0, −3ℓ², 0⟩` has `c₄ = 208 ℓ²` prime to `3`, so it is minimal, and `3 ∣ Δ = 2304 ℓ⁶`). -/
theorem ecurve_hasMultiplicativeReduction_three (ℓ : ℕ) (h3 : ¬ 3 ∣ ℓ) :
    (E3 ℓ).HasMultiplicativeReduction ℤ_[3] := by
  have hc : v3 (E3 ℓ).c₄ = 1 := by
    rw [E3_c₄, v3_int_eq_one_iff]
    intro hd
    have h' : (3 : ℤ) ∣ (ℓ : ℤ) ^ 2 := by
      have h208 : IsCoprime (3 : ℤ) 208 := by
        rw [Int.isCoprime_iff_gcd_eq_one]; rfl
      exact h208.dvd_of_dvd_mul_left hd
    exact h3 (Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' Nat.prime_three h'))
  have hmin := isMinimal_of_valuation_c₄_eq_one (R := ℤ_[3]) (E3 ℓ) hc
  rw [hasMultiplicativeReduction_iff]
  refine ⟨hmin, ?_, hc⟩
  rw [E3_Δ, v3_int]
  refine lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one _ _) ?_
  rw [Ne, HeightOneSpectrum.intValuation_eq_one_iff, not_not]
  change ((2304 * (ℓ : ℤ) ^ 6 : ℤ) : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3]
  rw [← not_not (a := _ ∈ _), IsLocalRing.notMem_maximalIdeal, PadicInt.isUnit_iff,
    ← ne_eq, ne_iff_lt_iff_le.mpr (PadicInt.norm_le_one _), PadicInt.norm_int_lt_one_iff_dvd]
  exact dvd_mul_of_dvd_left (by norm_num) _

/-- Under the admissibility `ℓ ≡ 11 (mod 12)`, `3 ∤ ℓ` (PROVED). -/
theorem not_three_dvd_of_adm {ℓ : ℕ} (hA : Adm ℓ) : ¬ 3 ∣ ℓ := by
  intro h
  have := hA.2.2
  omega

/-- **Every admissible `E_ℓ` has multiplicative reduction at `3`** (PROVED). -/
theorem ecurve_hasMultiplicativeReduction_three_of_adm {ℓ : ℕ} (hA : Adm ℓ) :
    (E3 ℓ).HasMultiplicativeReduction ℤ_[3] :=
  ecurve_hasMultiplicativeReduction_three ℓ (not_three_dvd_of_adm hA)

end Three

section Level

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16KatoModular

/-- **The level of the newform at a prime of multiplicative reduction** (PRINTED leaf; reading):
`p ∥ N(f)` whenever `E'` has multiplicative reduction at `p`. This is BCDT's identification of the
level of the newform with the conductor of `E'` (the same transcription as `KatoLevelBCDT`),
together with the conductor exponent `f_p = 1` at a prime of multiplicative reduction (printed
definition of the conductor; a page locator is still to be supplied by the citation lane). -/
def KatoLevelMult {E' : WeierstrassCurve ℚ} (W : KatoNewformRep E') : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (E'.baseChange ℚ_[p]).HasMultiplicativeReduction ℤ_[p] →
    p ∣ W.N ∧ ¬ p ^ 2 ∣ W.N

/-- **`3 ∥ W.N` and `E_ℓ` has multiplicative reduction at `3`**, for every admissible `ℓ` (PROVED
from the leaf `KatoLevelMult` and `ecurve_hasMultiplicativeReduction_three_of_adm`). In particular
`W.N` is not a perfect square. -/
theorem three_exact_katoLevel_and_mult {ℓ : ℕ} (hA : Adm ℓ) (W : KatoNewformRep (Ecurve ℓ))
    (hW : KatoLevelMult W) :
    (3 ∣ W.N ∧ ¬ 3 ^ 2 ∣ W.N) ∧ (E3 ℓ).HasMultiplicativeReduction ℤ_[3] :=
  ⟨hW 3 (ecurve_hasMultiplicativeReduction_three_of_adm hA),
    ecurve_hasMultiplicativeReduction_three_of_adm hA⟩

/-- `W.N` is not a perfect square, for every admissible `ℓ` (PROVED from the leaf). -/
theorem katoLevel_not_isSquare {ℓ : ℕ} (hA : Adm ℓ) (W : KatoNewformRep (Ecurve ℓ))
    (hW : KatoLevelMult W) : ¬ IsSquare W.N := by
  rintro ⟨r, hr⟩
  obtain ⟨⟨h3, h9⟩, -⟩ := three_exact_katoLevel_and_mult hA W hW
  rw [hr] at h3 h9
  have h3r : 3 ∣ r := (Nat.Prime.dvd_mul Nat.prime_three).mp h3 |>.elim id id
  exact h9 (by rw [pow_two]; exact Nat.mul_dvd_mul h3r h3r)

end Level

end ZInQ.Contrib.EcurveMultThree
