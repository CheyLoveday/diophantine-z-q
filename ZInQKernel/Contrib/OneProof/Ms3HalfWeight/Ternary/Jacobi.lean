import Mathlib
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Multiplier
import ZInQKernel.Contrib.OneProof.Ms7Mx.R2.ThetaMultiplier
import ZInQKernel.Contrib.OneProof.RC.HalfIntegral.ThetaNonvanishing

/-!
# The Jacobi theta function with elliptic variable on `Γ₀(4)`

Let `ϑ(z, τ) = ∑_{n ∈ ℤ} e(n² τ + 2 n z)` (`thJ z τ = jacobiTheta₂ (2z) (2τ)`), so that
`ϑ(0, τ) = θ(τ)`. For `γ = [a b; c d] ∈ Γ₀(4)` with `d > 0`,

  `ϑ(z / (cτ + d), γτ) = ε_d⁻¹ (c/d) (cτ + d)^{1/2} e(c z² / (cτ + d)) ϑ(z, τ)`

(`thJ_transform`). The proof uses no new descent. The law is first written in the ratio form

  `ϑ(z / (cτ + d), γτ) θ(τ) = e(c z² / (cτ + d)) ϑ(z, τ) θ(γτ)`  (`LawJ γ`),

which is stable under products in `SL₂(ℤ)` because `θ` does not vanish on `ℍ` (`LawJ.mul`,
with the nonvanishing of `θ` proved in the project). It
holds for the translations `T^n`, for `-1`, and for `U^m = [1 0; 4m 1]`, where both sides of the
Fricke inversion carry the same square-root factor (`thJ_Umat`). The descent on `d` of the theta
multiplier law, written for an arbitrary predicate (`of_mem_Gamma0_four`), shows that these
matrices generate `Γ₀(4)`. The multiplier law for `θ` itself then gives the stated form.
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Contrib.OneProof.Ms7Mx.R2

/-- `e(x) = exp(2π i x)`. -/
def eC (x : ℂ) : ℂ := cexp (2 * Real.pi * I * x)

theorem eC_add (x y : ℂ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; ring_nf

theorem eC_zero : eC 0 = 1 := by simp [eC]

theorem eC_int (n : ℤ) : eC n = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * I * n = n * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- The Jacobi theta function `ϑ(z, τ) = ∑ e(n² τ + 2 n z)`. -/
def thJ (z τ : ℂ) : ℂ := jacobiTheta₂ (2 * z) (2 * τ)

theorem thJ_zero (τ : ℍ) : thJ 0 τ = thetaH τ := by
  simp [thJ, thetaH, jacobiTheta_eq_jacobiTheta₂]

theorem thJ_neg (z τ : ℂ) : thJ (-z) τ = thJ z τ := by
  unfold thJ; rw [mul_neg, jacobiTheta₂_neg_left]

theorem thJ_add_int_right (z τ : ℂ) (n : ℤ) : thJ z (τ + n) = thJ z τ := by
  unfold thJ
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (τ + ((k : ℤ) + 1 : ℤ)) = 2 * (τ + ((k : ℤ) : ℂ)) + 2 by push_cast; ring,
      jacobiTheta₂_add_right, ih]
  | pred k ih =>
    rw [← ih, show 2 * (τ + ((-(k : ℤ) : ℤ) : ℂ)) = 2 * (τ + ((-(k : ℤ) - 1 : ℤ) : ℂ)) + 2 by
      push_cast; ring, jacobiTheta₂_add_right]

theorem thJ_add_int_left (z τ : ℂ) (n : ℤ) : thJ (z + n) τ = thJ z τ := by
  unfold thJ
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (z + ((k : ℤ) + 1 : ℤ)) = 2 * (z + ((k : ℤ) : ℂ)) + 1 + 1 by push_cast; ring,
      jacobiTheta₂_add_left, jacobiTheta₂_add_left, ih]
  | pred k ih =>
    rw [← ih, show 2 * (z + ((-(k : ℤ) : ℤ) : ℂ)) = 2 * (z + ((-(k : ℤ) - 1 : ℤ) : ℂ)) + 1 + 1
      by push_cast; ring, jacobiTheta₂_add_left, jacobiTheta₂_add_left]

theorem sqrtC_ne_zero {w : ℂ} (hw : w ≠ 0) : w ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [cpow_def_of_ne_zero hw]; exact Complex.exp_ne_zero _

/-- **The Fricke inversion with elliptic variable**:
`ϑ(z, -1/(4u)) = (-2iu)^{1/2} e(4u z²) ϑ(2uz, u)`. -/
theorem thJ_fricke (z : ℂ) {u : ℂ} (hu : 0 < u.im) :
    thJ z (-1 / (4 * u)) = (-I * (2 * u)) ^ (1 / 2 : ℂ) * eC (4 * u * z ^ 2) *
      thJ (2 * u * z) u := by
  have hu0 : u ≠ 0 := by intro h0; rw [h0] at hu; simp at hu
  have hs : (-I * (2 * u)) ^ (1 / 2 : ℂ) ≠ 0 :=
    sqrtC_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (mul_ne_zero two_ne_zero hu0))
  have h := jacobiTheta₂_functional_equation (2 * (2 * u * z)) (2 * u)
  unfold thJ
  have e1 : 2 * (2 * u * z) / (2 * u) = 2 * z := by field_simp
  have e2 : -1 / (2 * u) = 2 * (-1 / (4 * u)) := by field_simp; ring
  rw [e1, e2] at h
  rw [h]
  unfold eC
  have hE : cexp (-↑Real.pi * I * (2 * (2 * u * z)) ^ 2 / (2 * u)) *
      cexp (2 * ↑Real.pi * I * (4 * u * z ^ 2)) = 1 := by
    rw [← Complex.exp_add]
    have : -↑Real.pi * I * (2 * (2 * u * z)) ^ 2 / (2 * u) +
        2 * ↑Real.pi * I * (4 * u * z ^ 2) = 0 := by field_simp; ring
    rw [this, Complex.exp_zero]
  rw [show ∀ s F E J : ℂ, s * F * (1 / s * E * J) = (s * (1 / s)) * (E * F) * J by
    intros; ring, hE, mul_one_div_cancel hs]
  ring

/-- The common square-root factor of the `U^m` law. -/
def sU (m : ℤ) (τ : ℍ) : ℂ :=
  (-I * (2 * (-1 / (4 * (τ : ℂ)) - m))) ^ (1 / 2 : ℂ) * (-I * (2 * (τ : ℂ))) ^ (1 / 2 : ℂ)

/-- **The `U^m` law with elliptic variable**, with the factor `sU m τ`. -/
theorem thJ_Umat (m : ℤ) (z : ℂ) (τ : ℍ) :
    thJ (z / (4 * m * τ + 1)) ((Umat m • τ : ℍ) : ℂ) =
      sU m τ * eC (4 * m * z ^ 2 / (4 * m * τ + 1)) * thJ z τ := by
  have hz : 0 < (τ : ℂ).im := τ.im_pos
  have hz0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hD := four_mul_add_one_ne_zero m τ
  set w : ℂ := -1 / (4 * (τ : ℂ)) - m with hw
  have hw0 : 0 < w.im := by
    rw [hw, sub_im]; simp; exact im_neg_one_div_four_mul_pos hz
  have hpt : (τ : ℂ) / (4 * (m : ℂ) * τ + 1) = -1 / (4 * w) := by
    have h4w : 4 * w = -(4 * (m : ℂ) * τ + 1) / τ := by
      rw [hw]; field_simp; ring
    rw [h4w, div_div_eq_mul_div, div_neg]
    ring
  rw [coe_Umat_smul, hpt, thJ_fricke _ hw0]
  have hw' : w = -(4 * (m : ℂ) * τ + 1) / (4 * τ) := by rw [hw]; field_simp; ring
  have h2 : 2 * w * (z / (4 * m * τ + 1)) = -(z / (2 * τ)) := by
    rw [hw']; field_simp; ring
  have hper : thJ (2 * w * (z / (4 * m * τ + 1))) w =
      thJ (z / (2 * τ)) (-1 / (4 * (τ : ℂ))) := by
    rw [h2, thJ_neg, hw, sub_eq_add_neg, show -(m : ℂ) = ((-m : ℤ) : ℂ) by push_cast; ring,
      thJ_add_int_right]
  rw [hper, thJ_fricke _ hz]
  have h3 : 2 * (τ : ℂ) * (z / (2 * τ)) = z := by field_simp
  rw [h3]
  unfold sU
  rw [← hw]
  have hexp : eC (4 * w * (z / (4 * ↑m * ↑τ + 1)) ^ 2) *
      eC (4 * ↑τ * (z / (2 * ↑τ)) ^ 2) = eC (4 * ↑m * z ^ 2 / (4 * ↑m * ↑τ + 1)) := by
    rw [← eC_add]; congr 1; rw [hw']; field_simp; ring
  rw [← hexp]; ring

theorem thetaH_Umat' (m : ℤ) (τ : ℍ) : thetaH (Umat m • τ) = sU m τ * thetaH τ := by
  have h := thJ_Umat m 0 τ
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    eC_zero, mul_one] at h
  rw [← thJ_zero, ← thJ_zero, h]

/-! ## The ratio form of the law and its stability under products -/

theorem thetaH_ne_zero (τ : ℍ) : thetaH τ ≠ 0 :=
  ZInQ.Manuscript.RC.HalfIntegral.jacobiTheta_ne_zero_of_im_pos (by
    have : (2 * (τ : ℂ)).im = 2 * τ.im := by simp
    rw [this]; exact mul_pos two_pos τ.im_pos)

theorem autDen_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : autDen γ τ ≠ 0 := by
  unfold autDen
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  rcases him with h1 | h1
  · rw [h1] at hre
    simp at hre
    have := det_entries γ
    rw [h1, hre] at this
    simp at this
  · exact τ.im_pos.ne' h1

theorem coe_smul_SL (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / autDen γ τ := by
  rw [UpperHalfPlane.specialLinearGroup_apply]; simp [autDen]

theorem mul_10 (γ δ : SL(2, ℤ)) : (γ * δ) 1 0 = γ 1 0 * δ 0 0 + γ 1 1 * δ 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_11 (γ δ : SL(2, ℤ)) : (γ * δ) 1 1 = γ 1 0 * δ 0 1 + γ 1 1 * δ 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem autDen_mul (γ δ : SL(2, ℤ)) (τ : ℍ) :
    autDen (γ * δ) τ = autDen γ (δ • τ) * autDen δ τ := by
  have hδ := autDen_ne_zero δ τ
  rw [show autDen γ (δ • τ) = (γ 1 0 : ℂ) * ((δ • τ : ℍ) : ℂ) + (γ 1 1 : ℂ) from rfl,
    coe_smul_SL]
  set Y := autDen δ τ with hY
  have hY' : Y = (δ 1 0 : ℂ) * τ + δ 1 1 := rfl
  rw [show autDen (γ * δ) τ = (((γ * δ) 1 0 : ℤ) : ℂ) * τ + (((γ * δ) 1 1 : ℤ) : ℂ) from rfl,
    mul_10, mul_11]
  field_simp
  rw [hY']
  push_cast
  ring

/-- The ratio form of the Jacobi theta law for one matrix. -/
def LawJ (γ : SL(2, ℤ)) : Prop :=
  ∀ (z : ℂ) (τ : ℍ), thJ (z / autDen γ τ) ((γ • τ : ℍ) : ℂ) * thetaH τ =
    eC ((γ 1 0 : ℂ) * z ^ 2 / autDen γ τ) * thJ z τ * thetaH (γ • τ)

theorem LawJ.mul {γ δ : SL(2, ℤ)} (hγ : LawJ γ) (hδ : LawJ δ) :
    LawJ (γ * δ) := by
  intro z τ
  set τ₁ := δ • τ with hτ₁
  have hDδ := autDen_ne_zero δ τ
  have hDγ := autDen_ne_zero γ τ₁
  have h1 := hγ (z / autDen δ τ) τ₁
  have h2 := hδ z τ
  rw [autDen_mul, mul_smul, ← hτ₁]
  have hz : z / (autDen γ τ₁ * autDen δ τ) = z / autDen δ τ / autDen γ τ₁ := by
    field_simp
  rw [hz]
  apply mul_right_cancel₀ (thetaH_ne_zero τ₁)
  have hexp : eC ((γ 1 0 : ℂ) * (z / autDen δ τ) ^ 2 / autDen γ τ₁) *
      eC ((δ 1 0 : ℂ) * z ^ 2 / autDen δ τ) =
      eC (((γ * δ) 1 0 : ℤ) * z ^ 2 / (autDen γ τ₁ * autDen δ τ)) := by
    rw [← eC_add]
    congr 1
    have hdetC : ((δ 0 0 : ℤ) : ℂ) * (δ 1 1 : ℂ) - (δ 0 1 : ℂ) * (δ 1 0 : ℂ) = 1 := by
      exact_mod_cast det_entries δ
    have hγτ : autDen γ τ₁ * autDen δ τ =
        (γ 1 0 : ℂ) * ((δ 0 0 : ℂ) * τ + δ 0 1) + (γ 1 1 : ℂ) * autDen δ τ := by
      rw [← autDen_mul]; unfold autDen; rw [mul_10, mul_11]; push_cast; ring
    set X := autDen γ τ₁ with hX
    set Y := autDen δ τ with hY
    have hY' : Y = (δ 1 0 : ℂ) * τ + δ 1 1 := rfl
    rw [show (γ 1 0 : ℂ) * (z / Y) ^ 2 / X + (δ 1 0 : ℂ) * z ^ 2 / Y =
        ((γ 1 0 : ℂ) + (δ 1 0 : ℂ) * (X * Y)) * z ^ 2 / (X * Y * Y) by field_simp,
      mul_10, hγτ]
    have hXY : X * Y ≠ 0 := mul_ne_zero hDγ hDδ
    rw [hγτ] at hXY
    rw [div_eq_div_iff (mul_ne_zero hXY hDδ) hXY]
    rw [hY']
    push_cast
    linear_combination (-(γ 1 0 : ℂ) * z ^ 2 *
      ((γ 1 0 : ℂ) * ((δ 0 0 : ℂ) * τ + δ 0 1) + (γ 1 1 : ℂ) * ((δ 1 0 : ℂ) * τ + δ 1 1))) * hdetC
  calc thJ (z / autDen δ τ / autDen γ τ₁) ((γ • τ₁ : ℍ) : ℂ) * thetaH τ * thetaH τ₁
      = (thJ (z / autDen δ τ / autDen γ τ₁) ((γ • τ₁ : ℍ) : ℂ) * thetaH τ₁) * thetaH τ := by ring
    _ = eC ((γ 1 0 : ℂ) * (z / autDen δ τ) ^ 2 / autDen γ τ₁) *
          (thJ (z / autDen δ τ) τ₁ * thetaH τ) * thetaH (γ • τ₁) := by rw [h1]; ring
    _ = _ := by rw [h2, ← hexp]; ring

theorem lawJ_T_zpow (n : ℤ) : LawJ (ModularGroup.T ^ n) := by
  intro z τ
  have h10 : (ModularGroup.T ^ n) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
  have h11 : (ModularGroup.T ^ n) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
  have hD : autDen (ModularGroup.T ^ n) τ = 1 := by unfold autDen; rw [h10, h11]; simp
  rw [hD, h10, div_one, thetaH_T_zpow, coe_T_zpow_smul, add_comm, thJ_add_int_right]
  simp [eC_zero]

theorem lawJ_Umat (m : ℤ) : LawJ (Umat m) := by
  intro z τ
  have h10 : (Umat m) 1 0 = 4 * m := by simp [Umat]
  have h11 : (Umat m) 1 1 = 1 := by simp [Umat]
  have hD : autDen (Umat m) τ = 4 * m * τ + 1 := by unfold autDen; rw [h10, h11]; push_cast; ring
  rw [hD, h10, thJ_Umat, thetaH_Umat']
  push_cast
  ring

theorem lawJ_neg_one : LawJ (-1) := by
  intro z τ
  have h10 : (-1 : SL(2, ℤ)) 1 0 = 0 := by simp
  have h11 : (-1 : SL(2, ℤ)) 1 1 = -1 := by simp
  have hD : autDen (-1) τ = -1 := by unfold autDen; rw [h10, h11]; simp
  have hs : (-1 : SL(2, ℤ)) • τ = τ := by rw [ModularGroup.SL_neg_smul, one_smul]
  rw [hD, h10, hs, div_neg, div_one, thJ_neg]
  simp [eC_zero]

/-! ## The generation of `Γ₀(4)`: the descent on `d`, for an arbitrary predicate -/

section Descent

variable (P : SL(2, ℤ) → Prop)
  (hT : ∀ (γ : SL(2, ℤ)) (n : ℤ), P (γ * ModularGroup.T ^ n) → P γ)
  (hU : ∀ (γ : SL(2, ℤ)) (m : ℤ), P (γ * Umat m) → P γ)
  (hneg : ∀ γ : SL(2, ℤ), P (-γ) → P γ)
  (hbase : ∀ n : ℤ, P (ModularGroup.T ^ n))
include hT hU hneg hbase

omit hT hU hneg in
theorem of_c_zero (γ : SL(2, ℤ)) (hc : γ 1 0 = 0) (hd : 0 < γ 1 1) : P γ := by
  have h := det_entries γ
  rw [hc, mul_zero, sub_zero] at h
  have hd1 : γ 1 1 = 1 := Int.eq_one_of_mul_eq_one_left (by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega) h
  have ha1 : γ 0 0 = 1 := by rw [hd1, mul_one] at h; exact h
  have hγ : γ = ModularGroup.T ^ (γ 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hc, hd1, ha1]
  rw [hγ]; exact hbase _

theorem of_mem_pos (d : ℕ) : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 4 →
    γ 1 1 = d → 0 < d → P γ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro γ hγ hdd hd0
  have hc4 : 4 ∣ γ 1 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).1
      (CongruenceSubgroup.Gamma0_mem.1 hγ)
    exact_mod_cast this
  have hD : 0 < γ 1 1 := by rw [hdd]; exact_mod_cast hd0
  obtain ⟨D, hDdef⟩ : ∃ D, D = γ 1 1 := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = γ 1 0 := ⟨_, rfl⟩
  rw [← hDdef] at hD hdd
  rw [← hcdef] at hc4
  obtain ⟨q, hq⟩ : ∃ q, q = (c + 2 * D) / (4 * D) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (c + 2 * D) % (4 * D) := ⟨_, rfl⟩
  have hq1 := Int.mul_ediv_add_emod (c + 2 * D) (4 * D)
  have hq2 := Int.emod_nonneg (c + 2 * D) (show 4 * D ≠ 0 by omega)
  have hq3 := Int.emod_lt_of_pos (c + 2 * D) (show 0 < 4 * D by omega)
  rw [← hq, ← hr] at hq1
  rw [← hr] at hq2 hq3
  set γ₁ := γ * Umat (-q) with hγ₁
  have h10 : γ₁ 1 0 = c - 4 * D * q := by rw [hγ₁, mulU_10, ← hcdef, ← hDdef]; ring
  have h11 : γ₁ 1 1 = D := by rw [hγ₁, mulU_11, hDdef]
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁, c₁ = γ₁ 1 0 := ⟨_, rfl⟩
  have hc₁4 : 4 ∣ c₁ := by
    rw [hc₁def, h10]; exact dvd_sub hc4 ⟨D * q, by ring⟩
  have hc₁v : c₁ = r - 2 * D := by rw [hc₁def, h10]; linarith
  apply hU γ (-q)
  change P γ₁
  by_cases hc₁0 : c₁ = 0
  · exact of_c_zero P hbase γ₁ (by rw [← hc₁def]; exact hc₁0) (by rw [h11]; exact hD)
  obtain ⟨j, hj⟩ := hc₁4
  obtain ⟨e, he⟩ : ∃ e, e = |c₁| := ⟨_, rfl⟩
  have he1 : e = c₁ ∨ e = -c₁ := by rw [he]; exact abs_choice c₁
  have hepos : 0 < e := by rw [he]; exact abs_pos.2 hc₁0
  obtain ⟨hh, hhh⟩ : ∃ hh, hh = e / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (D + hh) / c₁ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (D + hh) % c₁ := ⟨_, rfl⟩
  have hr1 := Int.mul_ediv_add_emod (D + hh) c₁
  have hr2 := Int.emod_nonneg (D + hh) hc₁0
  have hr3 := Int.emod_lt (D + hh) hc₁0
  rw [← hQ, ← hs] at hr1
  rw [← hs] at hr2 hr3
  rw [Int.natCast_natAbs, ← he] at hr3
  set n := -Q with hn
  have hd₂v : γ₁ 1 0 * n + γ₁ 1 1 = s - hh := by
    rw [h11, ← hc₁def, hn]
    linarith
  obtain ⟨d₂, hd₂⟩ : ∃ d₂, d₂ = γ₁ 1 0 * n + γ₁ 1 1 := ⟨_, rfl⟩
  have hodd₂ : Odd d₂ := by
    have := odd_d_of_four_dvd (γ₁ * ModularGroup.T ^ n) (by
      rw [mulT_10, ← hc₁def]; exact ⟨j, hj⟩)
    rw [mulT_11] at this
    rw [hd₂]; exact this
  rw [hd₂v] at hd₂
  obtain ⟨t, ht⟩ := hodd₂
  have hbound : -D < d₂ ∧ d₂ < D := by
    constructor <;> rcases he1 with h1 | h1 <;> omega
  have hd₂ne : d₂ ≠ 0 := by omega
  apply hT γ₁ n
  rcases lt_or_gt_of_ne hd₂ne with hneg' | hpos
  · apply hneg
    apply ih (-d₂).toNat (by omega)
    · rw [CongruenceSubgroup.Gamma0_mem, neg_10, mulT_10, ← hc₁def, hj]
      push_cast
      rw [show (4 : ZMod 4) = 0 from rfl]
      ring
    · rw [neg_11, mulT_11]; omega
    · omega
  · apply ih d₂.toNat (by omega)
    · rw [CongruenceSubgroup.Gamma0_mem, mulT_10, ← hc₁def, hj]
      push_cast
      rw [show (4 : ZMod 4) = 0 from rfl]
      ring
    · rw [mulT_11]; omega
    · omega

/-- **Generation of `Γ₀(4)`**: a predicate stable under `γ ↦ γ T^n`, `γ ↦ γ U^m`, `γ ↦ -γ` (in
the direction from the new matrix to the old one) and true on the translations holds on
`Γ₀(4)`. -/
theorem of_mem_Gamma0_four (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) : P γ := by
  have hodd := odd_d_of_four_dvd γ (by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).1
      (CongruenceSubgroup.Gamma0_mem.1 hγ)
    exact_mod_cast this)
  rcases lt_or_gt_of_ne (show γ 1 1 ≠ 0 by rintro h; rw [h] at hodd; simp at hodd) with h | h
  · apply hneg
    apply of_mem_pos P hT hU hneg hbase (-γ 1 1).toNat
    · rw [CongruenceSubgroup.Gamma0_mem, neg_10]
      rw [CongruenceSubgroup.Gamma0_mem] at hγ
      push_cast; rw [hγ]; simp
    · rw [neg_11]; omega
    · omega
  · exact of_mem_pos P hT hU hneg hbase (γ 1 1).toNat γ hγ (by omega) (by omega)

end Descent

/-! ## The law on `Γ₀(4)` -/

theorem lawJ_of_mem (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) : LawJ γ := by
  refine of_mem_Gamma0_four LawJ ?_ ?_ ?_ lawJ_T_zpow γ hγ
  · intro γ n h
    have := LawJ.mul h (lawJ_T_zpow (-n))
    rwa [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at this
  · intro γ m h
    have := LawJ.mul h (lawJ_Umat (-m))
    rwa [mul_assoc, Umat_mul_neg, mul_one] at this
  · intro γ h
    have := LawJ.mul h lawJ_neg_one
    rwa [neg_mul, mul_neg, mul_one, neg_neg] at this

/-- **The Jacobi theta law on `Γ₀(4)`**: for `γ = [a b; c d] ∈ Γ₀(4)` with `d > 0`,
`ϑ(z/(cτ+d), γτ) = ε_d⁻¹ (c/d) (cτ+d)^{1/2} e(c z²/(cτ+d)) ϑ(z, τ)`. -/
theorem thJ_transform (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (hd : 0 < γ 1 1) (z : ℂ) (τ : ℍ) :
    thJ (z / autDen γ τ) ((γ • τ : ℍ) : ℂ) =
      jTheta γ τ * eC ((γ 1 0 : ℂ) * z ^ 2 / autDen γ τ) * thJ z τ := by
  have h := lawJ_of_mem γ hγ z τ
  rw [thetaMultiplierLaw_proof γ hγ hd τ] at h
  apply mul_right_cancel₀ (thetaH_ne_zero τ)
  rw [h]; ring

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
