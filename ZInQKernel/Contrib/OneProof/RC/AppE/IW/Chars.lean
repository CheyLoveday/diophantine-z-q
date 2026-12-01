import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Unary

/-!
# Characters: `χ₋₄`, products, and coefficientwise conjugation

* `chiM4 (-1) = -1`, `chiM4² = 1`, and `chiM4` is fixed by every ring endomorphism of `ℂ`.
* `ringHomComp` commutes with raising the level.
* `charProd_eq_one`: at level `4N²`,
  `ψ · (ψ⁻¹ χ₋₄) · χ₋₄ = 1` for a character `ψ` modulo `N` with `4 ∣ N` (all raised to level `4N²`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open DirichletCharacter ZInQ.Contrib.OneProof.Ms3HalfWeight

theorem chiM4_neg_one : chiM4 (-1) = -1 := by
  have h : ZMod.χ₄ (-1) = -1 := by decide
  simp [chiM4, MulChar.ringHomComp_apply, h]

theorem chiM4_mul_self : chiM4 * chiM4 = 1 := by
  have h : chiM4.IsQuadratic := ZMod.isQuadratic_χ₄.comp _
  simpa [sq] using h.sq_eq_one

theorem chiM4_ringHomComp (σ : ℂ →+* ℂ) : chiM4.ringHomComp σ = chiM4 := by
  ext u
  simp [chiM4, MulChar.ringHomComp_apply]

theorem ringHomComp_changeLevel {n m : ℕ} (h : n ∣ m) (χ : DirichletCharacter ℂ n)
    (σ : ℂ →+* ℂ) :
    (changeLevel h χ).ringHomComp σ = changeLevel h (χ.ringHomComp σ) := by
  ext u
  simp only [MulChar.ringHomComp_apply, changeLevel_eq_cast_of_dvd]

theorem charProd_eq_one {N : ℕ} (h4 : 4 ∣ N) (ψ : DirichletCharacter ℂ N) :
    changeLevel (dvd_four_mul_sq N) ψ *
      (changeLevel (dvd_four_mul_sq N) (ψ⁻¹ * changeLevel h4 chiM4) *
        changeLevel (four_dvd_four_mul (N ^ 2)) chiM4) = 1 := by
  have htr : changeLevel (dvd_four_mul_sq N) (changeLevel h4 chiM4) =
      changeLevel (four_dvd_four_mul (N ^ 2)) chiM4 :=
    (changeLevel_trans chiM4 h4 (dvd_four_mul_sq N)).symm
  set C := changeLevel (four_dvd_four_mul (N ^ 2)) chiM4
  have hC : C * C = 1 := by
    rw [← map_mul, chiM4_mul_self, map_one]
  calc changeLevel (dvd_four_mul_sq N) ψ *
        (changeLevel (dvd_four_mul_sq N) (ψ⁻¹ * changeLevel h4 chiM4) * C)
      = changeLevel (dvd_four_mul_sq N) ψ * ((changeLevel (dvd_four_mul_sq N) ψ)⁻¹ * C * C) := by
        rw [map_mul, map_inv, htr]
    _ = (changeLevel (dvd_four_mul_sq N) ψ * (changeLevel (dvd_four_mul_sq N) ψ)⁻¹) * (C * C) := by
        simp only [mul_assoc]
    _ = 1 := by rw [mul_inv_cancel, one_mul, hC]

/-- The conjugate of `ψ⁻¹ χ₋₄` is `(ψ^σ)⁻¹ χ₋₄`. -/
theorem ringHomComp_lambda {N : ℕ} (h4 : 4 ∣ N) (ψ : DirichletCharacter ℂ N) (σ : ℂ →+* ℂ) :
    (ψ⁻¹ * changeLevel h4 chiM4).ringHomComp σ = (ψ.ringHomComp σ)⁻¹ * changeLevel h4 chiM4 := by
  rw [MulChar.ringHomComp_mul, MulChar.ringHomComp_inv, ringHomComp_changeLevel,
    chiM4_ringHomComp]

end ZInQ.Manuscript.RC.AppE.IW
