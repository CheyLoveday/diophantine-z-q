import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Waldspurger
import ZInQKernel.Contrib.OneProof.RC.HalfIntegral.ThetaNonvanishing
import ZInQKernel.Contrib.OneProof.Ms7Mx.R2.ThetaCusp
import ZInQKernel.Contrib.OneProof.Ms7Mx.R2.ThetaMultiplier
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Unary

/-!
# The theta multiplier `j(γ, z) = θ(γz)/θ(z)`: basic laws

`θ(z) = jacobiTheta (2z)` has no zeros on `ℍ`, so `j(γ, z) = θ(γz)/θ(z)` (lane RC8's
`thetaMultiplier`) is defined for every `γ ∈ SL₂(ℤ)` and satisfies:
* the cocycle law `j(γδ, z) = j(γ, δz) j(δ, z)` and `j(-γ, z) = j(γ, z)`;
* `j(γ, z)⁴ = (cz + d)²` for `γ ∈ Γ₀(4)` (from the fourth-power law of `θ`);
* `j(γ, z) = ε_d⁻¹ (c/d) (cz + d)^{1/2}` for `γ ∈ Γ₀(4)` with `d > 0` (the theta multiplier law).

`Wt32.transform_thetaMultiplier` restates the transformation law of a weight-`3/2` form of the
`Wt32` class with `j(γ, z)` and for every `γ ∈ Γ₀(4N)`, not only those with `d > 0`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open UpperHalfPlane CongruenceSubgroup
open ZInQ.Manuscript.RC.PrintsAnalytic (thetaFun thetaMultiplier)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (thetaH autDen jTheta Wt32 ThetaMultiplierLaw)
open scoped MatrixGroups

theorem thetaFun_eq_thetaH : thetaFun = thetaH := rfl

theorem thetaFun_ne_zero (z : ℍ) : thetaFun z ≠ 0 := by
  apply ZInQ.Manuscript.RC.HalfIntegral.jacobiTheta_ne_zero_of_im_pos
  have : (2 * (z : ℂ)).im = 2 * z.im := by simp
  rw [this]
  exact mul_pos two_pos z.im_pos

theorem thetaLaw : ThetaMultiplierLaw := ZInQ.Contrib.OneProof.Ms7Mx.R2.thetaMultiplierLaw_proof

/-- `θ(γz) = j(γ, z) θ(z)` for every `γ ∈ SL₂(ℤ)` (the definition of `j`). -/
theorem thetaFun_smul (γ : SL(2, ℤ)) (z : ℍ) :
    thetaFun (γ • z) = thetaMultiplier γ z * thetaFun z := by
  rw [thetaMultiplier, div_mul_cancel₀ _ (thetaFun_ne_zero z)]

theorem thetaMultiplier_ne_zero (γ : SL(2, ℤ)) (z : ℍ) : thetaMultiplier γ z ≠ 0 :=
  div_ne_zero (thetaFun_ne_zero _) (thetaFun_ne_zero z)

theorem thetaMultiplier_mul (γ δ : SL(2, ℤ)) (z : ℍ) :
    thetaMultiplier (γ * δ) z = thetaMultiplier γ (δ • z) * thetaMultiplier δ z := by
  unfold thetaMultiplier
  rw [mul_smul, div_mul_div_cancel₀ (thetaFun_ne_zero _)]

theorem thetaMultiplier_neg (γ : SL(2, ℤ)) (z : ℍ) :
    thetaMultiplier (-γ) z = thetaMultiplier γ z := by
  unfold thetaMultiplier
  rw [ModularGroup.SL_neg_smul]

/-- `j(γ, z)⁴ = (cz + d)²` on `Γ₀(4)`. -/
theorem thetaMultiplier_pow_four {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    thetaMultiplier γ z ^ 4 = (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 2 := by
  have h := ZInQ.Contrib.OneProof.Ms7Mx.R2.Cusp.thetaH_pow_four thetaLaw γ hγ z
  have h4 : thetaFun z ^ 4 ≠ 0 := pow_ne_zero 4 (thetaFun_ne_zero z)
  unfold thetaMultiplier
  rw [div_pow, div_eq_iff h4]
  exact h

/-- `j(γ, z)` is the printed multiplier `ε_d⁻¹ (c/d) (cz + d)^{1/2}` when `d > 0`. -/
theorem thetaMultiplier_eq_jTheta {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (hd : 0 < γ 1 1) (z : ℍ) :
    thetaMultiplier γ z = jTheta γ z := by
  unfold thetaMultiplier
  rw [div_eq_iff (thetaFun_ne_zero z)]
  exact thetaLaw γ hγ hd z

/-- Membership in `Γ₀(4)` from membership in `Γ₀(4M)`. -/
theorem mem_Gamma0_four {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * M)) : γ ∈ Gamma0 4 := by
  rw [Gamma0_mem] at hγ ⊢
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_trans ⟨(M : ℤ), by push_cast; ring⟩ h)

/-- `-γ ∈ Γ₀(N)` for `γ ∈ Γ₀(N)`. -/
theorem neg_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : -γ ∈ Gamma0 N := by
  rw [Gamma0_mem] at hγ ⊢
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, hγ, neg_zero]

/-- An element of `Γ₀(4N)` has `d ≠ 0`. -/
theorem lower_right_ne_zero {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * M)) : γ 1 1 ≠ 0 := by
  intro hd
  have hdet := γ.2
  rw [Matrix.det_fin_two, hd, mul_zero, zero_sub] at hdet
  have hc : ((γ 1 0 : ℤ) : ZMod 4) = 0 := Gamma0_mem.mp (mem_Gamma0_four hγ)
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have h' : -(γ 0 1 * γ 1 0) = 1 := hdet
  rw [ht] at h'
  push_cast at h'
  have : (4 : ℤ) ∣ 1 := ⟨-(γ 0 1) * t, by linear_combination -h'⟩
  omega

/-- **The `Wt32` transformation law with `j(γ, z)`, for every `γ ∈ Γ₀(4N)`.** -/
theorem Wt32.transform_thetaMultiplier {M : ℕ} {χ : DirichletCharacter ℂ (4 * M)}
    (f : Wt32 M χ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * M)) (z : ℍ) :
    f.toFun (γ • z) = χ ((γ 1 1 : ℤ) : ZMod (4 * M)) * thetaMultiplier γ z ^ 3 * f.toFun z := by
  have hγ4 : γ ∈ Gamma0 4 := mem_Gamma0_four hγ
  rcases lt_or_gt_of_ne (lower_right_ne_zero hγ) with hneg | hpos
  · have hγ' : -γ ∈ Gamma0 (4 * M) := neg_mem_Gamma0 hγ
    have hγ'4 : -γ ∈ Gamma0 4 := neg_mem_Gamma0 hγ4
    have hd' : 0 < (-γ) 1 1 := by
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      omega
    have h := f.transform (-γ) hγ' hd' z
    rw [ModularGroup.SL_neg_smul, ← thetaMultiplier_eq_jTheta hγ'4 hd', thetaMultiplier_neg] at h
    rw [h]
    congr 2
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    have hev : χ (-1) = 1 := f.even
    rw [neg_eq_neg_one_mul, map_mul, hev, one_mul]
  · rw [f.transform γ hγ hpos z, thetaMultiplier_eq_jTheta hγ4 hpos z]

end ZInQ.Manuscript.RC.AppE.IW
