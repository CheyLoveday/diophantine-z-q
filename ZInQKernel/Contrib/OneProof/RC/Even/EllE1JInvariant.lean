import ZInQKernel.Contrib.OneProof.RC.Even.K16TateConj

/-! # The `j`-invariant of `E₁ : y² = x(x − 1)(x + 3)`

`E₁ = W_1 : y² = x³ + 2x² − 3x = x(x − 1)(x + 3)` (`ellWa 1`). PROVED:

* `ellWa_one_c₄`: `c₄(E₁) = 208 = 2⁴·13`; `ellWa_one_Δ`: `Δ(E₁) = 2304 = 2⁸·3²`;
* **`ellWa_one_j`**: `j(E₁) = c₄³/Δ = 35152/9 = 2⁴·13³/3²` (Mathlib's `WeierstrassCurve.j`);
* **`padicValRat_three_ellWa_one_j`**: `v₃(j(E₁)) = −2`, so `j(E₁)` is not `3`-integral;
* `ellWa_one_j_not_int`: `j(E₁)` is not an integer (`¬ ∃ n : ℤ, j(E₁) = n`).

Local instances: none.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

theorem ellWa_one_c₄ : (ellWa 1).c₄ = 208 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ellWa]
  norm_num

theorem ellWa_one_Δ : (ellWa 1).Δ = 2304 := by
  rw [ellWa_Δ]
  norm_num

/-- **`j(E₁) = 35152/9`** (PROVED). -/
theorem ellWa_one_j :
    @WeierstrassCurve.j ℚ _ (ellWa 1) (ellWa_isElliptic one_ne_zero) = 35152 / 9 := by
  have : (ellWa 1).IsElliptic := ellWa_isElliptic one_ne_zero
  rw [WeierstrassCurve.j, ellWa_one_c₄, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    ellWa_one_Δ]
  norm_num

/-- **`v₃(j(E₁)) = −2`** (PROVED): `j(E₁) = 2⁴·13³/3²` is not `3`-integral. -/
theorem padicValRat_three_ellWa_one_j :
    padicValRat 3 (@WeierstrassCurve.j ℚ _ (ellWa 1) (ellWa_isElliptic one_ne_zero)) = -2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [ellWa_one_j, padicValRat.div (by norm_num) (by norm_num)]
  have h1 : padicValRat 3 (35152 : ℚ) = 0 := by
    rw [show (35152 : ℚ) = ((35152 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
    norm_num
  have h2 : padicValRat 3 (9 : ℚ) = 2 := by
    rw [show (9 : ℚ) = ((3 : ℕ) : ℚ) ^ 2 by norm_num, padicValRat.pow,
      padicValRat.self (by norm_num)]
    norm_num
  rw [h1, h2]
  norm_num

/-- `j(E₁)` is not an integer (PROVED). -/
theorem ellWa_one_j_not_int :
    ¬ ∃ n : ℤ, @WeierstrassCurve.j ℚ _ (ellWa 1) (ellWa_isElliptic one_ne_zero) = n := by
  rintro ⟨n, hn⟩
  have h := padicValRat_three_ellWa_one_j
  rw [hn, padicValRat.of_int] at h
  have : (0 : ℤ) ≤ (padicValInt 3 n : ℤ) := Int.natCast_nonneg _
  omega

end ZInQ.Manuscript.RC.Even
