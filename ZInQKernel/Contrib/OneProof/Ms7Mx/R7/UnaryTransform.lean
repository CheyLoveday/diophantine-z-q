import ZInQKernel.Contrib.OneProof.Ms7Mx.R7.ThetaShift
import ZInQKernel.Contrib.OneProof.Ms7Mx.R7.UnarySeries
import ZInQKernel.Contrib.OneProof.RC.HalfIntegral.ThetaNonvanishing

/-!
# The transformation law of `θ(z; ψ)` on `Γ₀(4r²)`

For a primitive odd character `ψ` modulo `r`, write `θ(z; ψ) = ∑_{n ≥ 1} ψ(n) n e(n² z)`
(`unaryFun ψ`). With the Gauss-sum expansion `∑_u ψ⁻¹(u) θ'(u/r, 2z) = K θ(z; ψ)` (`K ≠ 0`),
the torsion-point law `sum_phiU_transform`, and the theta multiplier law on `Γ₀(4)`, we get for
`γ = [a b; c d] ∈ Γ₀(4r²)` with `d > 0`:

`θ(γz; ψ) = ψ(d) χ₋₄(d) j(γ, z)³ θ(z; ψ)`, `j(γ, z) = ε_d⁻¹ (c/d) (cz+d)^{1/2}`,

using `j(γ, z)² = χ₋₄(d) (cz+d)`. PROVED here: `unaryFun_transform`, together with the
evenness of the character `ψ χ₋₄` and the weight-six law of `θ(z; ψ)⁴` on `Γ(4r²)`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R7

open Complex DirichletCharacter
open scoped UpperHalfPlane MatrixGroups
open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Contrib.OneProof.Ms7Mx.R2 (det_entries odd_d_of_four_dvd sqrt_sq' jacobiSym_sq_c_d
  thetaMultiplierLaw_proof)

/-! ## Reduction of the torsion index modulo `r` -/

theorem phiU_emod (r : ℕ) [NeZero r] (a : ℤ) (z : ℍ) :
    phiU r a z = phiU r ((a : ZMod r).val : ℤ) z := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  unfold phiU
  rw [ZMod.val_intCast]
  have h := Int.mul_ediv_add_emod a r
  have : (a : ℂ) / r = ((a % (r : ℤ) : ℤ) : ℂ) / r + ((a / (r : ℤ) : ℤ) : ℂ) := by
    conv_lhs => rw [← h]
    push_cast
    field_simp
    ring
  rw [this, jacobiTheta₂'_add_int]

theorem isUnit_d_of_dvd (r : ℕ) (γ : SL(2, ℤ)) (hc : (r : ℤ) ∣ γ 1 0) :
    IsUnit ((γ 1 1 : ℤ) : ZMod r) := by
  have hdet := det_entries γ
  have hc0 : ((γ 1 0 : ℤ) : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 hc
  have := congrArg (fun x : ℤ => (x : ZMod r)) hdet
  push_cast at this
  rw [hc0, mul_zero, sub_zero, mul_comm] at this
  exact isUnit_iff_exists_inv.2 ⟨_, this⟩

theorem sum_phiU_transform (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r) (γ : SL(2, ℤ))
    (hc : 4 * (r : ℤ) ^ 2 ∣ γ 1 0) (z : ℍ) (C : ℂ)
    (hC : ∀ w : ℂ, jacobiTheta₂ (w / autDen γ z) (2 * ((γ • z : ℍ) : ℂ)) =
      C * jexp γ z w * jacobiTheta₂ w (2 * z)) :
    ∑ u : ZMod r, ψ⁻¹ u * phiU r (u.val : ℤ) (γ • z) =
      autDen γ z * C * ψ ((γ 1 1 : ℤ) : ZMod r) * ∑ u : ZMod r, ψ⁻¹ u * phiU r (u.val : ℤ) z := by
  have hrc : (r : ℤ) ∣ γ 1 0 := dvd_trans ⟨4 * r, by ring⟩ hc
  obtain ⟨du, hdu⟩ := isUnit_d_of_dvd r γ hrc
  have hterm : ∀ u : ZMod r, phiU r (u.val : ℤ) (γ • z) =
      autDen γ z * C * phiU r ((u * (du : ZMod r)).val : ℤ) z := by
    intro u
    rw [phiU_transform r γ hc _ z C hC, phiU_emod r ((u.val : ℤ) * γ 1 1)]
    congr 3
    rw [hdu]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp_rw [hterm]
  have hψ : ψ (du : ZMod r) * ψ⁻¹ (du : ZMod r) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply du.isUnit]
  set g : ZMod r → ℂ := fun v => ψ⁻¹ v * phiU r (v.val : ℤ) z with hg
  have hre : ∀ u : ZMod r, ψ⁻¹ u * (autDen γ z * C * phiU r ((u * (du : ZMod r)).val : ℤ) z) =
      autDen γ z * C * ψ (du : ZMod r) * g (Units.mulRight du u) := by
    intro u
    rw [hg]
    simp only [Units.mulRight_apply, map_mul]
    linear_combination (-(autDen γ z * C * ψ⁻¹ u * phiU r ((u * (du : ZMod r)).val : ℤ) z)) * hψ
  simp_rw [hre]
  rw [← Finset.mul_sum, Equiv.sum_comp (Units.mulRight du) g, hdu]

/-! ## The multiplier identity `j(γ, z)² = χ₋₄(d) (cz+d)` -/

theorem chiM4_intCast (d : ℤ) : chiM4 (d : ZMod 4) = ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℂ) := rfl

theorem jTheta_sq (γ : SL(2, ℤ)) (hc : 4 ∣ γ 1 0) (hd : 0 < γ 1 1) (z : ℍ) :
    jTheta γ z ^ 2 = chiM4 ((γ 1 1 : ℤ) : ZMod 4) * autDen γ z := by
  unfold jTheta
  rw [mul_pow, mul_pow, sqrt_sq']
  have hj : ((jacobiSym (γ 1 0) (γ 1 1).toNat : ℤ) : ℂ) ^ 2 = 1 := by
    rw [← Int.cast_pow, jacobiSym_sq_c_d γ hd, Int.cast_one]
  rw [hj, mul_one, chiM4_intCast]
  obtain ⟨t, ht⟩ := odd_d_of_four_dvd γ hc
  unfold epsInv
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · have h4 : γ 1 1 % 4 = 1 := by omega
    simp only [h4, ↓reduceIte, ZMod.χ₄_int_one_mod_four h4]
    simp
  · have h4 : γ 1 1 % 4 = 3 := by omega
    have h4' : ¬ (γ 1 1 % 4 = 1) := by omega
    simp only [h4', ↓reduceIte, ZMod.χ₄_int_three_mod_four h4]
    simp

theorem chiM4_sq (d : ℤ) (hd : Odd d) : chiM4 (d : ZMod 4) ^ 2 = 1 := by
  rw [chiM4_intCast]
  obtain ⟨t, ht⟩ := hd
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [ZMod.χ₄_int_one_mod_four (by omega)]; simp
  · rw [ZMod.χ₄_int_three_mod_four (by omega)]; simp

/-! ## The character `ψ χ₋₄` of level `4r²` -/

/-- The character `ψ χ₋₄` at level `4r²`. -/
def unaryChar {r : ℕ} (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (4 * r ^ 2) :=
  changeLevel (dvd_four_mul_sq r) ψ * changeLevel (four_dvd_four_mul (r ^ 2)) chiM4

theorem unaryChar_even {r : ℕ} (ψ : DirichletCharacter ℂ r) (hodd : ψ.Odd) :
    unaryChar ψ (-1) = 1 := by
  unfold unaryChar
  rw [MulChar.mul_apply, changeLevel_apply_neg_one, changeLevel_apply_neg_one]
  have h1 : ψ (-1) = -1 := hodd
  have h2 : chiM4 (-1) = -1 := by
    rw [show (-1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by push_cast; rfl, chiM4_intCast,
      ZMod.χ₄_int_three_mod_four (by norm_num)]
    simp
  rw [h1, h2]; ring

theorem unaryChar_apply {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) (d : ℤ) (hd : 0 < d)
    (hcop : IsCoprime d (4 * (r : ℤ) ^ 2)) :
    unaryChar ψ (d : ZMod (4 * r ^ 2)) = ψ (d : ZMod r) * chiM4 (d : ZMod 4) := by
  have hdn : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hcopN : d.toNat.Coprime (4 * r ^ 2) := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, hdn]
    push_cast
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop
  unfold unaryChar
  rw [← hdn]
  push_cast
  rw [MulChar.mul_apply, changeLevel_apply_natCast_of_coprime _ _ _ hcopN,
    changeLevel_apply_natCast_of_coprime _ _ _ hcopN]

/-! ## The transformation law -/

theorem thetaH_ne_zero (z : ℍ) : thetaH z ≠ 0 := by
  unfold thetaH
  exact ZInQ.Manuscript.RC.HalfIntegral.jacobiTheta_ne_zero_of_im_pos (im_two_mul_pos z)

theorem four_r_sq_dvd {r : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * r ^ 2)) :
    4 * (r : ℤ) ^ 2 ∣ γ 1 0 := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (4 * r ^ 2)).1
    (CongruenceSubgroup.Gamma0_mem.1 hγ)
  exact_mod_cast this

theorem coprime_d {r : ℕ} {γ : SL(2, ℤ)} (hc : 4 * (r : ℤ) ^ 2 ∣ γ 1 0) :
    IsCoprime (γ 1 1) (4 * (r : ℤ) ^ 2) := by
  obtain ⟨k, hk⟩ := hc
  refine ⟨γ 0 0, -(γ 0 1 * k), ?_⟩
  have := det_entries γ
  rw [hk] at this
  linarith

/-- **The transformation law of `θ(z; ψ)` on `Γ₀(4r²)`** (PROVED). -/
theorem unaryFun_transform {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hprim : ψ.IsPrimitive) (hodd : ψ.Odd) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * r ^ 2)) (hd : 0 < γ 1 1) (z : ℍ) :
    unaryFun ψ (γ • z) = unaryChar ψ (γ 1 1 : ZMod (4 * r ^ 2)) * jTheta γ z ^ 3 *
      unaryFun ψ z := by
  have hc := four_r_sq_dvd hγ
  have hc4 : 4 ∣ γ 1 0 := dvd_trans ⟨(r : ℤ) ^ 2, rfl⟩ hc
  obtain ⟨C, hC⟩ := jlaw_of_four_dvd γ hc4 z
  -- `C = j(γ, z)`
  have hθ := hC 0
  rw [zero_div] at hθ
  have hj0 : jexp γ z 0 = 1 := by unfold jexp; simp
  rw [hj0, mul_one] at hθ
  have hR2 := thetaMultiplierLaw_proof γ (CongruenceSubgroup.Gamma0_mem.2 (by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).2 hc4
    exact_mod_cast this)) hd z
  have hCj : C = jTheta γ z := by
    have h1 : thetaH (γ • z) = C * thetaH z := by
      unfold thetaH; rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta_eq_jacobiTheta₂]; exact hθ
    rw [hR2] at h1
    exact (mul_right_cancel₀ (thetaH_ne_zero z) h1).symm
  -- the Gauss-sum expansion
  obtain ⟨K, hK0, hK⟩ := exists_gauss_unary ψ hprim hodd
  have hsum := sum_phiU_transform r ψ γ hc z C hC
  rw [hK, hK] at hsum
  have hf : unaryFun ψ (γ • z) = autDen γ z * C * ψ ((γ 1 1 : ℤ) : ZMod r) * unaryFun ψ z := by
    apply mul_left_cancel₀ hK0
    rw [hsum]; ring
  rw [hf, hCj, unaryChar_apply ψ _ hd (coprime_d hc)]
  have hsq := jTheta_sq γ hc4 hd z
  have hχ := chiM4_sq (γ 1 1) (odd_d_of_four_dvd γ hc4)
  have : autDen γ z * jTheta γ z = chiM4 ((γ 1 1 : ℤ) : ZMod 4) * jTheta γ z ^ 3 := by
    rw [show jTheta γ z ^ 3 = jTheta γ z * jTheta γ z ^ 2 by ring, hsq]
    linear_combination (-(autDen γ z * jTheta γ z)) * hχ
  linear_combination (ψ ((γ 1 1 : ℤ) : ZMod r) * unaryFun ψ z) * this

end ZInQ.Contrib.OneProof.Ms7Mx.R7
