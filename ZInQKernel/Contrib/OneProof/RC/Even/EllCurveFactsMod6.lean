import ZInQKernel.Contrib.OneProof.HRankV1.Curve

/-!
# Facts on `E_l` under the conditions their proofs use

The facts of HRankV1's `curve_facts` on `E_l : y² = x³ + 2l x² − 3l² x` are stated there for
`l > 0` squarefree with `l ≡ 11 (mod 12)`; their proofs use only `l > 0`, `l` squarefree, `l` odd
and `l ≡ 2 (mod 3)` (the last only for split multiplicative reduction at `3`). This file restates
the two coefficient lemmas and the bundle under those conditions, with the same proofs.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.CurveMod6

open ZInQ.Manuscript.PoleS12.HRankV1

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

/-- `a₃(E_l) = 1` for `l` odd, squarefree, `l ≡ 2 (mod 3)`: the proof of `curve_LFunction_three`,
which uses only these conditions. -/
theorem curve_LFunction_three_of_mod3 {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (hl3 : l % 3 = 2) : (curve (l : ℚ)).LFunction 3 = 1 := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hR : IntLiesOver ((placeOf 3 hp3).adicCompletionIntegers ℚ) 3 := by
    have h := adicCompletionIntegers_intLiesOver (placeOf 3 hp3)
    rwa [placePrime_placeOf] at h
  have hmin : ((curve (l : ℚ)).baseChange ((placeOf 3 hp3).adicCompletion ℚ)).IsMinimal
      ((placeOf 3 hp3).adicCompletionIntegers ℚ) :=
    curve_isMinimal_of_intLiesOver hR hp3 hsf h2 (by omega)
  have hsplit := curve_hasSplitMultiplicativeReduction_of_intLiesOver_three
    (K := (placeOf 3 hp3).adicCompletion ℚ) hR hl3
  have h := LFunction_apply_prime_pow (curve (l : ℚ)) hp3 1
  rw [pow_one] at h
  rw [h, coeff_one_localPowerSeries, localPolynomial_of_hasSplitMultiplicativeReduction _
    (curve_baseChange_Δ_ne_zero hl) hsplit]
  simp [Polynomial.coeff_one]

/-- `a_q(E_l) = 0` at `q = 2` and at every prime `q ∣ l`, for `l` odd, squarefree and prime to
`3`: the proof of `curve_LFunction_eq_zero`, which uses only these conditions. -/
theorem curve_LFunction_eq_zero_of_odd {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (h3 : ¬ 3 ∣ l) :
    ∀ q : ℕ, q.Prime → (q = 2 ∨ q ∣ l) → (curve (l : ℚ)).LFunction q = 0 := by
  intro q hq hql
  have hR : IntLiesOver ((placeOf q hq).adicCompletionIntegers ℚ) q := by
    have h := adicCompletionIntegers_intLiesOver (placeOf q hq)
    rwa [placePrime_placeOf] at h
  have hmin : ((curve (l : ℚ)).baseChange ((placeOf q hq).adicCompletion ℚ)).IsMinimal
      ((placeOf q hq).adicCompletionIntegers ℚ) :=
    curve_isMinimal_of_intLiesOver hR hq hsf h2 h3
  have h2l : q ∣ 2 * l := by
    rcases hql with rfl | h
    · exact dvd_mul_right 2 l
    · exact dvd_mul_of_dvd_right h 2
  have hns := curve_not_semistable_of_intLiesOver (K := (placeOf q hq).adicCompletion ℚ) hR h2l
  have h := LFunction_apply_prime_pow (curve (l : ℚ)) hq 1
  rw [pow_one] at h
  rw [h, coeff_one_localPowerSeries, localPolynomial_of_additive _
    (curve_baseChange_Δ_ne_zero hl) (fun hg => hns (Or.inl hg)) (fun hm => hns (Or.inr hm))]
  simp [Polynomial.coeff_one]

/-- The facts of `CurveLFacts` for `l > 0` squarefree, odd, with `l ≡ 2 (mod 3)`: the proof of
`curve_facts`, which uses only these conditions. -/
theorem curve_facts_of_mod6 (l : ℕ) (hl : 0 < l) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (hl3 : l % 3 = 2) :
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
        ((curve (l : ℚ)).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3]) ∧
      (curve (l : ℚ)).LFunction 3 = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), (q = 2 ∨ q ∣ l) →
        ¬ (((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] ∨
          ((curve (l : ℚ)).baseChange ℚ_[q]).HasMultiplicativeReduction ℤ_[q])) ∧
      (∀ q : ℕ, q.Prime → (q = 2 ∨ q ∣ l) → (curve (l : ℚ)).LFunction q = 0) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), q ≠ 3 → 0 ≤ padicValRat q (curve (l : ℚ)).j) := by
  have h3 : ¬ 3 ∣ l := by omega
  refine ⟨curve_Δ_eq l, curve_c₄_eq l, curve_isUnit_Δ hl, ?_⟩
  intro _
  exact ⟨curve_j_eq l, curve_integral l, curve_isMinimal hsf h2 h3, curve_hasGoodReduction l,
    curve_hasMultiplicativeReduction_three h3, curve_hasSplitMultiplicativeReduction_three hl3,
    curve_LFunction_three_of_mod3 hl hsf h2 hl3, curve_not_semistable l,
    curve_LFunction_eq_zero_of_odd hl hsf h2 h3, curve_padicValRat_j_nonneg l⟩

end ZInQ.Manuscript.RC.Even.CurveMod6
