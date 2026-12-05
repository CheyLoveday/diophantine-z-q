import ZInQKernel.Contrib.OneProof.RC.CMBranch.HeegnerClauses
import ZInQKernel.Contrib.OneProof.RC.X0Model.Expansion

/-! Dilations of CM points: `ℓ · cmPoint A B d = cmPoint A (ℓB) (ℓ²d)`, and iterated dilations. -/

noncomputable section

open ZInQ.Contrib.CloudB3RC53.CST

namespace ZInQ.Manuscript.RC.CMBranch

theorem dilate_dilate (N ℓ : ℕ) [NeZero N] [NeZero ℓ] [NeZero (N * ℓ)] (τ : UpperHalfPlane) :
    X0Model.dilate (N * ℓ) τ = X0Model.dilate N (X0Model.dilate ℓ τ) := by
  apply UpperHalfPlane.coe_injective
  change ((N * ℓ : ℕ) : ℂ) * (τ : ℂ) = (N : ℂ) * ((ℓ : ℂ) * (τ : ℂ))
  push_cast
  ring

/-- Dilating a CM point by `ℓ`. -/
theorem dilate_cmPoint_scale (ℓ : ℕ) [NeZero ℓ] {A B d : ℤ} (hA : 0 < A) (hd : d < 0) :
    X0Model.dilate ℓ (cmPoint A B d) = cmPoint A (ℓ * B) (ℓ ^ 2 * d) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hd' : (ℓ : ℤ) ^ 2 * d < 0 :=
    mul_neg_of_pos_of_neg (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)) 2) hd
  apply UpperHalfPlane.coe_injective
  change (ℓ : ℂ) * (cmPoint A B d : ℂ) = (cmPoint A (ℓ * B) (ℓ ^ 2 * d) : ℂ)
  rw [CMField2.coe_cmPoint_of_neg hA hd, CMField2.coe_cmPoint_of_neg hA hd']
  have hs : Real.sqrt (-(((ℓ : ℤ) ^ 2 * d : ℤ) : ℝ)) = (ℓ : ℝ) * Real.sqrt (-(d : ℝ)) := by
    rw [show (-(((ℓ : ℤ) ^ 2 * d : ℤ) : ℝ)) = (ℓ : ℝ) ^ 2 * (-(d : ℝ)) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hℓ.le]
  rw [hs]
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  push_cast
  field_simp

end ZInQ.Manuscript.RC.CMBranch
