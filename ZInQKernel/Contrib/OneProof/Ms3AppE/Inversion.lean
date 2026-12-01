import ZInQKernel.Contrib.OneProof.RC.Even.Membership

/-!
# Group-basis coefficients from character components

Manuscript App. E, proof of Proposition `ex:app-even-scalar` (tex 7593–7597): since `|G|` is a
power of two, the character idempotents lie in `A[G]`, so an element of `A[G]` is determined by its
character components. For `G = 𝔽₂^b` and components `U_x`, the element with group-basis
coefficients `u_g = 2^{−b} Σ_x x(g) U_x` has character evaluations `U_x` (`charEval_ofComponents`).

Kinds: a definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open ZInQ.Manuscript.RC.Even

/-- The sign character is symmetric. PROVED. -/
theorem chi_comm {b : ℕ} (x g : Fin b → ZMod 2) : chi x g = chi g x := by
  unfold chi; rw [dotProduct_comm]

/-- **The element of `A[G]` with character components `U`**: `u_g = 2^{−b} Σ_x x(g) U_x`. -/
def ofComponents {b : ℕ} (U : (Fin b → ZMod 2) → PowerSeries ℚ_[2]) :
    (Fin b → ZMod 2) → PowerSeries ℚ_[2] :=
  fun g => ((2 : ℚ_[2])⁻¹) ^ b • ∑ x, ((chi x g : ℤ) : ℚ_[2]) • U x

/-- **Character evaluation inverts `ofComponents`.** PROVED. -/
theorem charEval_ofComponents {b : ℕ} (U : (Fin b → ZMod 2) → PowerSeries ℚ_[2])
    (y : Fin b → ZMod 2) : charEval (ofComponents U) y = U y := by
  have horth : ∀ x, ∑ g, ((chi y g : ℤ) : ℚ_[2]) * ((chi x g : ℤ) : ℚ_[2]) =
      if x = y then (2 : ℚ_[2]) ^ b else 0 := by
    intro x
    have H : ∑ g, chi y g * chi x g = if x = y then (2 : ℤ) ^ b else 0 := by
      have e : ∀ g, chi y g * chi x g = chi g (y - x) := by
        intro g
        rw [chi_comm y g, chi_comm x g, chi_sub]
      rw [Finset.sum_congr rfl fun g _ => e g, sum_chi]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : y - x ≠ 0 := fun h => hxy (sub_eq_zero.1 h).symm
        simp [hxy, this]
    have := congrArg (fun z : ℤ => (z : ℚ_[2])) H
    push_cast at this
    rw [this]
  unfold charEval ofComponents
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have : ∀ x, ∑ g, (((chi y g : ℤ) : ℚ_[2]) * (2⁻¹ ^ b * ((chi x g : ℤ) : ℚ_[2]))) • U x =
      (if x = y then (1 : ℚ_[2]) else 0) • U x := by
    intro x
    rw [← Finset.sum_smul]
    congr 1
    simp_rw [mul_left_comm _ ((2 : ℚ_[2])⁻¹ ^ b)]
    rw [← Finset.mul_sum, horth x]
    split_ifs
    · rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun x _ => this x]
  simp

end ZInQ.Contrib.OneProof.Ms3AppE
