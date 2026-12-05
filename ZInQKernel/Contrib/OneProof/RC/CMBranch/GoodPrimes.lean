import ZInQKernel.Contrib.OneProof.RC.CMBranch.Separation

/-! Supply of auxiliary primes: the exceptional condition of the separation lemma holds for every
prime larger than `2N|A|`. -/

noncomputable section

namespace ZInQ.Manuscript.RC.CMBranch

/-- Solutions of the norm equation `X² + BXT + ACT² = N²` for a negative discriminant have
`T² ≤ 4N²`. -/
theorem norm_sol_T_sq_le {A B C X T : ℤ} (N : ℤ) (hd : B ^ 2 - 4 * A * C < 0)
    (h : X ^ 2 + B * X * T + A * C * T ^ 2 = N ^ 2) : T ^ 2 ≤ 4 * N ^ 2 := by
  nlinarith [sq_nonneg (2 * X + B * T), sq_nonneg T]

/-- Every prime larger than `2N|A|` avoids the prime divisors of `T·A` over the norm-`N²`
solutions with `T ≠ 0`. -/
theorem not_dvd_of_large {A B C : ℤ} {N ℓ : ℕ} (hd : B ^ 2 - 4 * A * C < 0)
    (hℓ : 2 * N * A.natAbs < ℓ) :
    ∀ X T : ℤ, X ^ 2 + B * X * T + A * C * T ^ 2 = (N : ℤ) ^ 2 → T ≠ 0 →
      ¬ (ℓ : ℤ) ∣ T * A := by
  intro X T h hT hdvd
  have hA : A ≠ 0 := by
    rintro rfl
    simp at hd
    nlinarith [sq_nonneg B]
  have hTA : T * A ≠ 0 := mul_ne_zero hT hA
  have hle := Int.le_of_dvd (abs_pos.mpr hTA) ((dvd_abs _ _).mpr hdvd)
  have hT2 := norm_sol_T_sq_le (N : ℤ) hd h
  have hTabs : |T| ≤ 2 * N := by
    have h0 : (0 : ℤ) ≤ 2 * N := by positivity
    nlinarith [sq_abs T, abs_nonneg T]
  have hlt : (2 * N * A.natAbs : ℤ) < ℓ := by exact_mod_cast hℓ
  rw [abs_mul] at hle
  have : |T| * |A| ≤ 2 * N * |A| := mul_le_mul_of_nonneg_right hTabs (abs_nonneg A)
  rw [Int.natCast_natAbs] at hlt
  linarith

end ZInQ.Manuscript.RC.CMBranch
