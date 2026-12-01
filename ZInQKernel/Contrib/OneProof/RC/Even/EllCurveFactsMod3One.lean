import ZInQKernel.Contrib.OneProof.RC.Even.EllCurveFactsMod6

/-!
# `E_l` at `3` when `l ≡ 1 (mod 3)`: non-split multiplicative reduction, `a₃ = −1`

For `E_l : y² = x³ + 2l x² − 3l² x` with `3 ∤ l`, the reduction at `3` is multiplicative
(HRankV1's `curve_hasMultiplicativeReduction_three`). For `l ≡ 2 (mod 3)` it is split
(HRankV1's `curve_hasSplitMultiplicativeReduction_three`); this file treats `l ≡ 1 (mod 3)`.
There Mathlib's split polynomial `c₄ T² + a₁ c₄ T − (54 b₆ − 3 b₂ b₄ + a₂ c₄)` of the integral model
reduces to `c (T² + 1)` with `c ≠ 0` over the residue field, which has `3` elements, and `−1` is not
a square there; so the reduction is non-split, the local factor at `3` is `1 + T`, and
`a₃(E_l) = −1`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.CurveMod3One

open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.CurveMod6
open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

/-- In a field with `3` elements, `−1` is not a square. -/
theorem sq_ne_neg_one_of_card_three {k : Type*} [Field k] (hk : Nat.card k = 3) (r : k) :
    r ^ 2 ≠ -1 := by
  classical
  intro hr
  have hfin : Finite k := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype k := Fintype.ofFinite k
  have h3 : (3 : k) = 0 := by
    have hch : ringChar k ∣ Fintype.card k := by
      obtain ⟨n, hp, hn⟩ := FiniteField.card k (ringChar k)
      rw [hn]
      exact dvd_pow_self _ (PNat.ne_zero n)
    rw [← Nat.card_eq_fintype_card, hk] at hch
    have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
    have hc : ringChar k = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hch
    have := ringChar.spec k 3
    exact_mod_cast this.mpr (by rw [hc])
  have h10 : (1 : k) ≠ -1 := by
    intro h
    have h2 : (2 : k) = 0 := by linear_combination h
    have : (1 : k) = 0 := by linear_combination h3 - h2
    exact one_ne_zero this
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hr1 : r ≠ 1 := by
    rintro rfl
    exact h10 (by simpa using hr)
  have hrm1 : r ≠ -1 := by
    rintro rfl
    exact h10 (by simpa using hr)
  have hcard : ({0, 1, -1, r} : Finset k).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hrm1.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h10, hr1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨zero_ne_one, (neg_ne_zero.mpr one_ne_zero).symm, hr0.symm⟩
  have hle := Finset.card_le_univ ({0, 1, -1, r} : Finset k)
  rw [hcard, ← Nat.card_eq_fintype_card, hk] at hle
  omega

/-- `3 ∣ 560 l³ + 208 l²` when `l % 3 = 1`. -/
theorem three_dvd_nonsplitConst {l : ℕ} (hl3 : l % 3 = 1) :
    (3 : ℤ) ∣ 560 * (l : ℤ) ^ 3 + 208 * (l : ℤ) ^ 2 := by
  have hl : (l : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod, hl3]
    rfl
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (560 * (l : ℤ) ^ 3 + 208 * (l : ℤ) ^ 2) 3).mp
  push_cast at h
  apply h
  rw [hl]
  decide

section LocalGeneral

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℚ K]

open Polynomial in
/-- Non-split reduction at a discrete valuation ring lying over `3` with residue field of `3`
elements, for `l ≡ 1 (mod 3)`. -/
theorem curve_not_split_of_intLiesOver_three {l : ℕ} (hR : IntLiesOver R 3)
    (hcard : Nat.card (IsLocalRing.ResidueField R) = 3) (hl3 : l % 3 = 1) :
    ¬ ((curve (l : ℚ)).baseChange K).HasSplitMultiplicativeReduction R := by
  intro hs
  have hsp := hs.splitMultiplicativeReduction
  rw [integralModel_curve (R := R) (K := K) l] at hsp
  set I := (curveZ l).map (Int.castRingHom R) with hI
  have h1 : I.a₁ * I.c₄ = 0 := by
    rw [hI, map_a₁]
    simp [curveZ]
  have h2 : 54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄ = ((560 * (l : ℤ) ^ 3 : ℤ) : R) := by
    rw [← curveZ_splitConst, hI, map_b₆, map_b₂, map_b₄, map_a₂, map_c₄]
    simp only [eq_intCast]
    push_cast
    ring
  have h3 : I.c₄ = ((208 * (l : ℤ) ^ 2 : ℤ) : R) := by
    rw [hI, map_c₄, curveZ_c₄, eq_intCast]
  rw [h1, h2, h3] at hsp
  set a := algebraMap R (IsLocalRing.ResidueField R) ((208 * (l : ℤ) ^ 2 : ℤ) : R) with ha
  have hres : algebraMap R (IsLocalRing.ResidueField R) ((560 * (l : ℤ) ^ 3 : ℤ) : R) = -a := by
    rw [ha, eq_neg_iff_add_eq_zero, ← map_add, ← Int.cast_add,
      IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
    have h := (hR (560 * (l : ℤ) ^ 3 + 208 * (l : ℤ) ^ 2) 1).mpr
    rw [pow_one, pow_one] at h
    exact h (by exact_mod_cast three_dvd_nonsplitConst hl3)
  have ha0 : a ≠ 0 := by
    rw [ha, IsLocalRing.ResidueField.algebraMap_eq, ne_eq, IsLocalRing.residue_eq_zero_iff]
    intro hm
    have h := (hR (208 * (l : ℤ) ^ 2) 1).mp (by rw [pow_one]; exact hm)
    rw [pow_one] at h
    have h' : (3 : ℤ) ∣ (l : ℤ) ^ 2 := by
      have h208 : (208 * (l : ℤ) ^ 2) = 3 * (69 * (l : ℤ) ^ 2) + (l : ℤ) ^ 2 := by ring
      rw [h208] at h
      exact (dvd_add_right (dvd_mul_right 3 _)).mp h
    have h3l : (3 : ℤ) ∣ (l : ℤ) := Int.Prime.dvd_pow' (by norm_num) h'
    omega
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, _root_.map_zero, zero_mul, add_zero, hres] at hsp
  rw [← ha] at hsp
  have hdeg : (C a * X ^ 2 - C (-a) : (IsLocalRing.ResidueField R)[X]).degree ≠ 0 := by
    rw [Polynomial.degree_sub_C (by rw [Polynomial.degree_C_mul_X_pow 2 ha0]; norm_num),
      Polynomial.degree_C_mul_X_pow 2 ha0]
    norm_num
  obtain ⟨r, hr⟩ := hsp.exists_eval_eq_zero hdeg
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hr
  have hr' : a * (r ^ 2 + 1) = 0 := by linear_combination hr
  have hsq : r ^ 2 = -1 := by
    have := (mul_eq_zero.mp hr').resolve_left ha0
    linear_combination this
  exact sq_ne_neg_one_of_card_three hcard r hsq

end LocalGeneral

open Polynomial in
/-- The local polynomial of a minimal model with non-split multiplicative reduction is `1 + T`. -/
theorem localPolynomial_of_nonsplit {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsMinimal R] (hΔ : W.Δ ≠ 0)
    (hm : W.HasMultiplicativeReduction R) (hns : ¬ W.HasSplitMultiplicativeReduction R) :
    W.localPolynomial R = 1 + X := by
  have hm' : (W.minimal R).HasMultiplicativeReduction R :=
    (hasMultiplicativeReduction_minimal_iff W hΔ).mpr hm
  have hs' : ¬ (W.minimal R).HasSplitMultiplicativeReduction R :=
    fun h => hns ((hasSplitMultiplicativeReduction_minimal_iff W hΔ).mp h)
  rw [localPolynomial, ite_eq_right hm'.not_hasGoodReduction, ite_eq_right hs', ite_eq_left hm']

/-- `E_l` has non-split reduction at `3` (over `ℤ_[3]`) when `l ≡ 1 (mod 3)`. -/
theorem curve_not_split_three {l : ℕ} (hl3 : l % 3 = 1) :
    ∀ _ : Fact (Nat.Prime 3),
      ¬ ((curve (l : ℚ)).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3] := by
  intro _
  refine curve_not_split_of_intLiesOver_three (padicInt_intLiesOver 3) ?_ hl3
  rw [Nat.card_congr (PadicInt.residueField (p := 3)).toEquiv, Nat.card_zmod]

/-- `a₃(E_l) = −1` when `l ≡ 1 (mod 3)`, `l` odd and squarefree. -/
theorem curve_LFunction_three_of_mod3_one {l : ℕ} (hl : 0 < l) (hsf : Squarefree l)
    (h2 : ¬ 2 ∣ l) (hl3 : l % 3 = 1) : (curve (l : ℚ)).LFunction 3 = -1 := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hR : IntLiesOver ((placeOf 3 hp3).adicCompletionIntegers ℚ) 3 := by
    have h := adicCompletionIntegers_intLiesOver (placeOf 3 hp3)
    rwa [placePrime_placeOf] at h
  have hmin : ((curve (l : ℚ)).baseChange ((placeOf 3 hp3).adicCompletion ℚ)).IsMinimal
      ((placeOf 3 hp3).adicCompletionIntegers ℚ) :=
    curve_isMinimal_of_intLiesOver hR hp3 hsf h2 (by omega)
  have hm := curve_hasMultiplicativeReduction_of_intLiesOver_three
    (K := (placeOf 3 hp3).adicCompletion ℚ) hR (l := l) (by omega)
  have hns := curve_not_split_of_intLiesOver_three (K := (placeOf 3 hp3).adicCompletion ℚ) hR
    (by rw [card_residueField_adicCompletionIntegers, placePrime_placeOf]) hl3
  have h := LFunction_apply_prime_pow (curve (l : ℚ)) hp3 1
  rw [pow_one] at h
  rw [h, coeff_one_localPowerSeries, localPolynomial_of_nonsplit _
    (curve_baseChange_Δ_ne_zero hl) hm hns]
  simp [Polynomial.coeff_one]

/-- The facts on `E_l` for `l > 0` squarefree, odd, with `l ≡ 1 (mod 3)`: those of
`curve_facts_of_mod6` with non-split reduction at `3` and `a₃ = −1` in place of split reduction and
`a₃ = 1`. -/
theorem curve_facts_of_mod3_one (l : ℕ) (hl : 0 < l) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (hl3 : l % 3 = 1) :
    (curve (l : ℚ)).Δ = 2 ^ 8 * 3 ^ 2 * (l : ℚ) ^ 6 ∧
    (curve (l : ℚ)).c₄ = 2 ^ 4 * 13 * (l : ℚ) ^ 2 ∧
    IsUnit (curve (l : ℚ)).Δ ∧
    ∀ [(curve (l : ℚ)).IsElliptic],
      (curve (l : ℚ)).j = 2 ^ 4 * 13 ^ 3 / 3 ^ 2 ∧
      (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, (curve (l : ℚ)).a₁ = a₁ ∧ (curve (l : ℚ)).a₂ = a₂ ∧
        (curve (l : ℚ)).a₃ = a₃ ∧ (curve (l : ℚ)).a₄ = a₄ ∧ (curve (l : ℚ)).a₆ = a₆) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), ((curve (l : ℚ)).baseChange ℚ_[q]).IsMinimal ℤ_[q]) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), ¬ q ∣ 6 * l →
        ((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      (∀ _ : Fact (Nat.Prime 3),
        ((curve (l : ℚ)).baseChange ℚ_[3]).HasMultiplicativeReduction ℤ_[3]) ∧
      (∀ _ : Fact (Nat.Prime 3),
        ¬ ((curve (l : ℚ)).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3]) ∧
      (curve (l : ℚ)).LFunction 3 = -1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), (q = 2 ∨ q ∣ l) →
        ¬ (((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] ∨
          ((curve (l : ℚ)).baseChange ℚ_[q]).HasMultiplicativeReduction ℤ_[q])) ∧
      (∀ q : ℕ, q.Prime → (q = 2 ∨ q ∣ l) → (curve (l : ℚ)).LFunction q = 0) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), q ≠ 3 → 0 ≤ padicValRat q (curve (l : ℚ)).j) := by
  have h3 : ¬ 3 ∣ l := by omega
  refine ⟨curve_Δ_eq l, curve_c₄_eq l, curve_isUnit_Δ hl, ?_⟩
  intro _
  exact ⟨curve_j_eq l, curve_integral l, curve_isMinimal hsf h2 h3, curve_hasGoodReduction l,
    curve_hasMultiplicativeReduction_three h3, curve_not_split_three hl3,
    curve_LFunction_three_of_mod3_one hl hsf h2 hl3, curve_not_semistable l,
    curve_LFunction_eq_zero_of_odd hl hsf h2 h3, curve_padicValRat_j_nonneg l⟩

end ZInQ.Manuscript.RC.Even.CurveMod3One
