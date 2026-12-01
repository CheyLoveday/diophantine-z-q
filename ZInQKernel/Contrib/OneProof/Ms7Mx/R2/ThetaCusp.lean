import Mathlib
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Multiplier

/-!
# Growth of the theta series at the cusps

For `θ(z) = ∑_{n ∈ ℤ} e(n² z)` and `γ = [a b; c d] ∈ Γ₀(4)` we deduce from the theta
transformation law:

* `θ(γz)⁴ = (cz+d)² θ(z)⁴` for every `γ ∈ Γ₀(4)` (no sign condition on `d`);
* `|θ(γz)| = |cz+d|^{1/2} |θ(z)|`;
* for every `A ∈ SL₂(ℤ)` there are constants with `|θ(Az)| ≤ C |cz+d|^{1/2}` for `Im z` large,
  via the coset representatives `1`, `[0 -1; 1 k]` and `[1 0; 2 1]` of `Γ₀(4)` in `SL₂(ℤ)`;
* `θ` is holomorphic on `ℍ`, and a continuous function killed by a power of `θ` vanishes;
* for `f` of weight `3/2` with multiplier `j(γ, z)³`, the product `θ f` transforms with
  `(cz+d)²`, and `(cz+d)^{-2} θ(Az) f(Az)` is bounded at `i∞` for every `A ∈ SL₂(ℤ)`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R2.Cusp

open UpperHalfPlane CongruenceSubgroup Complex Filter Topology
open ZInQ.Contrib.OneProof.Ms3HalfWeight
open scoped MatrixGroups Manifold

/-! ## Elementary facts about `SL₂(ℤ)` -/

lemma det_entries_sl2 (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  exact h

lemma isCoprime_row (γ : SL(2, ℤ)) : IsCoprime (γ 1 0) (γ 1 1) :=
  ⟨-γ 0 1, γ 0 0, by linear_combination det_entries_sl2 γ⟩

lemma autDen_ne_zero (γ : SL(2, ℤ)) (z : ℍ) : autDen γ z ≠ 0 := by
  have h := denom_ne_zero
    (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) z
  rw [ModularGroup.denom_apply] at h
  exact h

lemma coe_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / autDen γ z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [autDen]

/-- The cocycle relation `j(γR, z) = j(γ, Rz) j(R, z)` for `cz + d`. -/
lemma autDen_mul (γ R : SL(2, ℤ)) (z : ℍ) :
    autDen (γ * R) z = autDen γ (R • z) * autDen R z := by
  have hR := autDen_ne_zero R z
  unfold autDen
  rw [coe_smul_eq]
  unfold autDen at *
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  field_simp
  ring

lemma continuous_smul_SL (γ : SL(2, ℤ)) : Continuous (fun z : ℍ => γ • z) :=
  continuous_const_smul
    (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ))

/-! ## The fourth power of the theta multiplier -/

lemma epsInv_pow_four (d : ℤ) : epsInv d ^ 4 = 1 := by
  unfold epsInv
  split_ifs
  · simp
  · rw [show (-Complex.I : ℂ) ^ 4 = ((-Complex.I) ^ 2) ^ 2 by ring]
    simp

lemma jacobiSym_pow_four (γ : SL(2, ℤ)) (hd : 0 < γ 1 1) :
    ((jacobiSym (γ 1 0) (γ 1 1).toNat : ℤ) : ℂ) ^ 4 = 1 := by
  have hg : Int.gcd (γ 1 0) ((γ 1 1).toNat : ℤ) = 1 := by
    rw [Int.toNat_of_nonneg hd.le]
    exact Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_row γ)
  rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> rw [h] <;> norm_num

lemma cpow_half_pow_four (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 4 = w ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, one_div, Complex.cpow_ofNat_inv_pow]

lemma jTheta_pow_four (γ : SL(2, ℤ)) (hd : 0 < γ 1 1) (z : ℍ) :
    jTheta γ z ^ 4 = autDen γ z ^ 2 := by
  unfold jTheta
  rw [mul_pow, mul_pow, epsInv_pow_four, jacobiSym_pow_four γ hd, cpow_half_pow_four]
  ring

/-- `θ(γz)⁴ = (cz+d)² θ(z)⁴` for every `γ ∈ Γ₀(4)`. -/
theorem thetaH_pow_four (hθ : ThetaMultiplierLaw) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    thetaH (γ • z) ^ 4 = autDen γ z ^ 2 * thetaH z ^ 4 := by
  rcases lt_trichotomy (γ 1 1) 0 with hd | hd | hd
  · have hγ' : -γ ∈ Gamma0 4 := by
      rw [Gamma0_mem] at hγ ⊢
      simp [Matrix.SpecialLinearGroup.coe_neg, hγ]
    have hd' : 0 < (-γ) 1 1 := by
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      omega
    rw [← ModularGroup.SL_neg_smul, hθ _ hγ' hd' z, mul_pow, jTheta_pow_four _ hd']
    unfold autDen
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    push_cast
    ring
  · exfalso
    have h := congrArg (fun x : ℤ => (x : ZMod 4)) (det_entries_sl2 γ)
    rw [Gamma0_mem] at hγ
    simp only [Int.cast_sub, Int.cast_mul, hd, hγ, Int.cast_zero, Int.cast_one, mul_zero,
      sub_zero] at h
    exact absurd h (by decide)
  · rw [hθ γ hγ hd z, mul_pow, jTheta_pow_four _ hd]

/-- `|θ(γz)| = |cz+d|^{1/2} |θ(z)|` for every `γ ∈ Γ₀(4)`. -/
theorem norm_thetaH_smul (hθ : ThetaMultiplierLaw) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    ‖thetaH (γ • z)‖ = ‖autDen γ z‖ ^ (1 / 2 : ℝ) * ‖thetaH z‖ := by
  have h := congrArg (‖·‖) (thetaH_pow_four hθ γ hγ z)
  simp only [norm_pow, norm_mul] at h
  have hnn : 0 ≤ ‖autDen γ z‖ ^ (1 / 2 : ℝ) * ‖thetaH z‖ := by positivity
  refine (pow_left_inj₀ (norm_nonneg _) hnn (n := 4) (by norm_num)).1 ?_
  rw [h, mul_pow, ← Real.rpow_natCast (‖autDen γ z‖ ^ (1 / 2 : ℝ)) 4,
    ← Real.rpow_mul (norm_nonneg _),
    show (1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-! ## Bounds for theta functions high in the upper half-plane -/

lemma exp_neg_pi_mul_lt_one {t : ℝ} (ht : 0 < t) : Real.exp (-Real.pi * t) < 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

/-- `jacobiTheta` is bounded on `Im τ ≥ t₀ > 0`. -/
lemma norm_jacobiTheta_le {τ : ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hτ : t₀ ≤ τ.im) :
    ‖jacobiTheta τ‖ ≤ 1 + 2 / (1 - Real.exp (-Real.pi * t₀)) := by
  have hτ0 : 0 < τ.im := lt_of_lt_of_le ht₀ hτ
  have h1 := norm_jacobiTheta_sub_one_le hτ0
  have he : Real.exp (-Real.pi * τ.im) ≤ Real.exp (-Real.pi * t₀) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have he1 := exp_neg_pi_mul_lt_one ht₀
  have hpos : 0 < Real.exp (-Real.pi * τ.im) := Real.exp_pos _
  have hA : 2 / (1 - Real.exp (-Real.pi * τ.im)) ≤ 2 / (1 - Real.exp (-Real.pi * t₀)) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hB : Real.exp (-Real.pi * τ.im) ≤ 1 := by linarith
  have hC : 0 ≤ 2 / (1 - Real.exp (-Real.pi * t₀)) := div_nonneg (by norm_num) (by linarith)
  have hD := mul_le_mul hA hB hpos.le hC
  calc ‖jacobiTheta τ‖ = ‖(jacobiTheta τ - 1) + 1‖ := by ring_nf
    _ ≤ ‖jacobiTheta τ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + 2 / (1 - Real.exp (-Real.pi * t₀)) := by rw [norm_one]; linarith

/-- `θ(2i) ≠ 0`, so `θ` does not vanish identically. -/
lemma jacobiTheta_two_mul_I_ne_zero : jacobiTheta (2 * Complex.I) ≠ 0 := by
  intro h0
  have him : (2 * Complex.I).im = 2 := by simp
  have h1 := norm_jacobiTheta_sub_one_le (τ := 2 * Complex.I) (by rw [him]; norm_num)
  rw [h0, him, zero_sub, norm_neg, norm_one] at h1
  set E := Real.exp (Real.pi * 2) with hE
  have h3 : 3 < E := by linarith [Real.add_one_le_exp (Real.pi * 2), Real.pi_gt_three]
  have hEpos : 0 < E := Real.exp_pos _
  rw [neg_mul, Real.exp_neg, ← hE] at h1
  set x := E⁻¹ with hx
  have hxpos : 0 < x := inv_pos.2 hEpos
  have hxE : x * E = 1 := inv_mul_cancel₀ hEpos.ne'
  have hx3 : 3 * x < 1 := by nlinarith
  have hden : 0 < 1 - x := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden] at h1
  linarith

/-- The term `exp(πi n² τ + 2πi n w)` at `w = -τ/2` is dominated, for `Im τ ≥ 1`, by
`exp(-π (n² - |n|))`. -/
lemma norm_jacobiTheta₂_term_half_le (n : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) :
    ‖jacobiTheta₂_term n (-τ / 2) τ‖ ≤
      Real.exp (-Real.pi * (1 * (n : ℝ) ^ 2 - 2 * (1 / 2) * |(n : ℝ)|)) := by
  rw [norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.2
  have him : (-τ / 2).im = -τ.im / 2 := by simp
  rw [him]
  have habs : (|(n : ℝ)|) ≤ (n : ℝ) ^ 2 := by
    rcases eq_or_ne n 0 with hn | hn
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      have h2 : |(n : ℝ)| * |(n : ℝ)| = (n : ℝ) ^ 2 := by rw [abs_mul_abs_self, sq]
      nlinarith
  have hle : (n : ℝ) ≤ |(n : ℝ)| := le_abs_self _
  have h1 : τ.im * ((n : ℝ) - (n : ℝ) ^ 2) ≤ |(n : ℝ)| - (n : ℝ) ^ 2 := by
    nlinarith
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

/-- `jacobiTheta₂ (-τ/2) τ` is bounded on `Im τ ≥ 1`. -/
lemma norm_jacobiTheta₂_half_le {τ : ℂ} (hτ : 1 ≤ τ.im) :
    ‖jacobiTheta₂ (-τ / 2) τ‖ ≤
      ∑' n : ℤ, Real.exp (-Real.pi * (1 * (n : ℝ) ^ 2 - 2 * (1 / 2) * |(n : ℝ)|)) := by
  have hs : Summable fun n : ℤ =>
      Real.exp (-Real.pi * (1 * (n : ℝ) ^ 2 - 2 * (1 / 2) * |(n : ℝ)|)) := by
    have := summable_pow_mul_jacobiTheta₂_term_bound (1 / 2) (T := 1) one_pos 0
    simpa using this
  exact tsum_of_norm_bounded hs.hasSum fun n => norm_jacobiTheta₂_term_half_le n hτ

/-- `θ(1 + w) = θ₂(1/2, w)`: shifting by `1` multiplies the `n`-th term by `(-1)^n`. -/
lemma jacobiTheta_one_add (w : ℂ) : jacobiTheta (1 + w) = jacobiTheta₂ (1 / 2) w := by
  rw [jacobiTheta_eq_jacobiTheta₂]
  unfold jacobiTheta₂
  congr 1
  funext n
  unfold jacobiTheta₂_term
  rw [Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  refine ⟨m, ?_⟩
  have hm' : ((n : ℂ)) * ((n : ℂ) - 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  linear_combination (Real.pi : ℂ) * Complex.I * hm'

/-! ## Growth of `θ(Az)` -/

/-- `θ(Az) = O(|cz+d|^{1/2})` as `Im z → ∞`. -/
def ThetaGrowth (A : SL(2, ℤ)) : Prop :=
  ∃ C A₀ : ℝ, ∀ z : ℍ, A₀ ≤ z.im → ‖thetaH (A • z)‖ ≤ C * ‖autDen A z‖ ^ (1 / 2 : ℝ)

lemma thetaGrowth_mul (hθ : ThetaMultiplierLaw) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4)
    {R : SL(2, ℤ)} (hR : ThetaGrowth R) : ThetaGrowth (γ * R) := by
  obtain ⟨C, A₀, h⟩ := hR
  refine ⟨C, A₀, fun z hz => ?_⟩
  rw [mul_smul, norm_thetaH_smul hθ γ hγ, autDen_mul, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  calc _ ≤ ‖autDen γ (R • z)‖ ^ (1 / 2 : ℝ) * (C * ‖autDen R z‖ ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h z hz) (by positivity)
    _ = _ := by ring

lemma thetaGrowth_one : ThetaGrowth 1 := by
  refine ⟨1 + 2 / (1 - Real.exp (-Real.pi * 2)), 1, fun z hz => ?_⟩
  have h1 : autDen 1 z = 1 := by simp [autDen]
  rw [one_smul, h1, norm_one, Real.one_rpow, mul_one]
  exact norm_jacobiTheta_le (by norm_num) (by simp; linarith)

/-- The coset representative `[0 -1; 1 k]`. -/
def repS (k : ℤ) : SL(2, ℤ) := ⟨!![0, -1; 1, k], by simp [Matrix.det_fin_two]⟩

lemma thetaGrowth_repS (k : ℤ) : ThetaGrowth (repS k) := by
  refine ⟨1 + 2 / (1 - Real.exp (-Real.pi * (1 / 2))), 1, fun z hz => ?_⟩
  set τ : ℍ := affH 2 k z with hτdef
  have hτ : (τ : ℂ) = ((z : ℂ) + k) / 2 := by simp [hτdef, affH]
  have hden : autDen (repS k) z = (z : ℂ) + k := by simp [autDen, repS]
  have hzk : (z : ℂ) + k ≠ 0 := hden ▸ autDen_ne_zero (repS k) z
  have hθS := jacobiTheta_S_smul τ
  rw [modular_S_smul] at hθS
  have hsm : (2 : ℂ) * ((repS k • z : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := by
    rw [coe_smul_eq, hden, hτ]
    simp only [repS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    push_cast
    ring
  have hval : thetaH (repS k • z) = (-Complex.I * τ) ^ (1 / 2 : ℂ) * jacobiTheta τ := by
    unfold thetaH
    rw [hsm]
    exact hθS
  rw [hval, hden, norm_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  have hnτ : ‖-Complex.I * (τ : ℂ)‖ = ‖(z : ℂ) + k‖ / 2 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hτ, norm_div]
    simp
  rw [hnτ]
  have hb : ‖jacobiTheta (τ : ℂ)‖ ≤ 1 + 2 / (1 - Real.exp (-Real.pi * (1 / 2))) := by
    refine norm_jacobiTheta_le (by norm_num) ?_
    rw [hτ]
    simp
    linarith
  have hr : (‖(z : ℂ) + k‖ / 2) ^ (1 / 2 : ℝ) ≤ ‖(z : ℂ) + k‖ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith [norm_nonneg ((z : ℂ) + k)]) (by norm_num)
  calc _ ≤ ‖(z : ℂ) + k‖ ^ (1 / 2 : ℝ) * (1 + 2 / (1 - Real.exp (-Real.pi * (1 / 2)))) :=
        mul_le_mul hr hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The coset representative `[1 0; 2 1]`. -/
def repT : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

/-- The inverse `[k 1; -1 0]` of `[0 -1; 1 k]`. -/
def repSinv (k : ℤ) : SL(2, ℤ) := ⟨!![k, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- The inverse `[1 0; -2 1]` of `[1 0; 2 1]`. -/
def repTinv : SL(2, ℤ) := ⟨!![1, 0; -2, 1], by simp [Matrix.det_fin_two]⟩

lemma repSinv_mul_repS (k : ℤ) : repSinv k * repS k = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [repSinv, repS]

lemma repTinv_mul_repT : repTinv * repT = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [repTinv, repT]

lemma thetaGrowth_repT : ThetaGrowth repT := by
  set M := ∑' n : ℤ, Real.exp (-Real.pi * (1 * (n : ℝ) ^ 2 - 2 * (1 / 2) * |(n : ℝ)|))
  refine ⟨M, 1, fun z hz => ?_⟩
  set τ : ℂ := 2 * (z : ℂ) + 1 with hτdef
  have hden : autDen repT z = τ := by simp [autDen, repT, hτdef]
  have hτ0 : τ ≠ 0 := hden ▸ autDen_ne_zero repT z
  have hτim : τ.im = 2 * z.im := by simp [hτdef]
  have hz' : (z : ℂ) = (τ - 1) / 2 := by rw [hτdef]; ring
  have hsm : (2 : ℂ) * ((repT • z : ℍ) : ℂ) = 1 + (-1 / τ) := by
    rw [coe_smul_eq, hden]
    simp only [repT, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hz']
    field_simp
    push_cast
    ring
  have hfe := jacobiTheta₂_functional_equation (1 / 2) (-1 / τ)
  have e1 : (1 / 2 : ℂ) / (-1 / τ) = -τ / 2 := by field_simp
  have e2 : (-1 : ℂ) / (-1 / τ) = τ := by field_simp
  have e3 : -(Real.pi : ℂ) * Complex.I * (1 / 2) ^ 2 / (-1 / τ) =
      (Real.pi : ℂ) * Complex.I * τ / 4 := by field_simp; ring
  rw [e1, e2, e3] at hfe
  have hval : thetaH (repT • z) = 1 / (-Complex.I * (-1 / τ)) ^ (1 / 2 : ℂ) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * τ / 4) * jacobiTheta₂ (-τ / 2) τ := by
    unfold thetaH
    rw [hsm, jacobiTheta_one_add, hfe]
  have hn1 : ‖1 / (-Complex.I * (-1 / τ)) ^ (1 / 2 : ℂ)‖ = ‖τ‖ ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_div,
      Complex.norm_cpow_real, norm_one]
    have : ‖-Complex.I * (-1 / τ)‖ = ‖τ‖⁻¹ := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_neg, norm_one, one_div]
    rw [this, Real.inv_rpow (norm_nonneg _), one_div, inv_inv]
  have hn2 : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * τ / 4)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.2
    have : ((Real.pi : ℂ) * Complex.I * τ / 4).re = -(Real.pi * τ.im) / 4 := by
      simp [Complex.mul_re]
    rw [this, hτim]
    have := z.im_pos
    nlinarith [Real.pi_pos]
  have hn3 : ‖jacobiTheta₂ (-τ / 2) τ‖ ≤ M := norm_jacobiTheta₂_half_le (by rw [hτim]; linarith)
  rw [hval, hden, norm_mul, norm_mul, hn1]
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hn3
  calc _ ≤ ‖τ‖ ^ (1 / 2 : ℝ) * 1 * M := by
        gcongr
    _ = _ := by ring

/-- Every `A ∈ SL₂(ℤ)` lies in `Γ₀(4) · R` for `R = 1`, `[0 -1; 1 k]` or `[1 0; 2 1]`; hence
`θ(Az) = O(|cz+d|^{1/2})` as `Im z → ∞`. -/
theorem thetaGrowth (hθ : ThetaMultiplierLaw) (A : SL(2, ℤ)) : ThetaGrowth A := by
  have key : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      c = 0 ∨ c * (d * c) - d = 0 ∨ c - 2 * d = 0 := by decide
  have hdet : ((A 0 0 : ℤ) : ZMod 4) * (A 1 1 : ZMod 4) - (A 0 1 : ZMod 4) * (A 1 0 : ZMod 4)
      = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod 4)) (det_entries_sl2 A)
    push_cast at h
    exact h
  rcases key _ _ _ _ hdet with h | h | h
  · have hA : A ∈ Gamma0 4 := Gamma0_mem.2 h
    simpa using thetaGrowth_mul hθ hA thetaGrowth_one
  · set k := A 1 1 * A 1 0 with hk
    have hγ : A * repSinv k ∈ Gamma0 4 := by
      rw [Gamma0_mem]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [repSinv, hk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination h
    have hAeq : A = (A * repSinv k) * repS k := by rw [mul_assoc, repSinv_mul_repS, mul_one]
    rw [hAeq]
    exact thetaGrowth_mul hθ hγ (thetaGrowth_repS k)
  · have hγ : A * repTinv ∈ Gamma0 4 := by
      rw [Gamma0_mem]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [repTinv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination h
    have hAeq : A = (A * repTinv) * repT := by rw [mul_assoc, repTinv_mul_repT, mul_one]
    rw [hAeq]
    exact thetaGrowth_mul hθ hγ thetaGrowth_repT

/-! ## Holomorphy and non-vanishing of `θ` -/

lemma differentiableOn_theta : DifferentiableOn ℂ (fun w : ℂ => jacobiTheta (2 * w))
    {w : ℂ | 0 < w.im} := by
  intro w hw
  have h2 : 0 < (2 * w).im := by simpa using hw
  exact ((differentiableAt_jacobiTheta h2).comp w
    (differentiableAt_id.const_mul (2 : ℂ))).differentiableWithinAt

/-- `θ` is holomorphic on `ℍ`. -/
theorem mdifferentiable_thetaH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) thetaH := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact differentiableOn_theta.congr fun w hw => comp_ofComplex_of_im_pos thetaH w hw

/-- A continuous function `g` on `ℍ` with `g θⁿ = 0` vanishes: the zeros of the holomorphic,
not identically zero function `θ` are isolated in the connected set `ℍ`. -/
theorem eq_zero_of_mul_thetaH_pow {g : ℍ → ℂ} (hg : Continuous g) (n : ℕ)
    (h : ∀ z, g z * thetaH z ^ n = 0) (z₀ : ℍ) : g z₀ = 0 := by
  set U : Set ℂ := {w : ℂ | 0 < w.im} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have han : AnalyticOnNhd ℂ (fun w : ℂ => jacobiTheta (2 * w)) U :=
    differentiableOn_theta.analyticOnNhd hU
  have hz₀ : (z₀ : ℂ) ∈ U := z₀.im_pos
  have hne : ∀ᶠ w in 𝓝[≠] (z₀ : ℂ), jacobiTheta (2 * w) ≠ 0 := by
    rcases (han _ hz₀).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exfalso
      have hI : Complex.I ∈ U := by simp [hUdef]
      have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_halfSpace_im_gt 0).isPreconnected hz₀ h0 hI
      exact jacobiTheta_two_mul_I_ne_zero this
    · exact h0
  have hcont : ContinuousAt (g ∘ ofComplex) (z₀ : ℂ) :=
    hg.continuousAt.comp (mdifferentiableAt_ofComplex z₀.im_pos).continuousAt
  have hev : ∀ᶠ w in 𝓝[≠] (z₀ : ℂ), (g ∘ ofComplex) w = 0 := by
    filter_upwards [hne, nhdsWithin_le_nhds (hU.mem_nhds hz₀)] with w hw hwU
    rw [comp_ofComplex_of_im_pos g w hwU]
    have hmul := h ⟨w, hwU⟩
    exact (mul_eq_zero.1 hmul).resolve_right (pow_ne_zero _ hw)
  have ht : Tendsto (g ∘ ofComplex) (𝓝[≠] (z₀ : ℂ)) (𝓝 ((g ∘ ofComplex) z₀)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun w hw => hw.symm))
  rwa [comp_ofComplex] at hlim

/-! ## The product of `θ` with a form of weight `3/2` -/

/-- If `f(γz) θ(z)³ = χ θ(γz)³ f(z)` for some `γ ∈ Γ₀(4)`, then
`θ(γz) f(γz) = χ (cz+d)² θ(z) f(z)`. -/
theorem thetaH_mul_transform (hθ : ThetaMultiplierLaw) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (χ : ℂ)
    (h : ∀ z, f (γ • z) * thetaH z ^ 3 = χ * thetaH (γ • z) ^ 3 * f z) (z : ℍ) :
    thetaH (γ • z) * f (γ • z) = χ * autDen γ z ^ 2 * (thetaH z * f z) := by
  have hF : Continuous fun z => thetaH z * f z :=
    mdifferentiable_thetaH.continuous.mul hf.continuous
  have hFγ : Continuous fun z => thetaH (γ • z) * f (γ • z) :=
    hF.comp (continuous_smul_SL γ)
  have hden : Continuous fun z : ℍ => autDen γ z := by
    unfold autDen
    fun_prop
  have hg : Continuous fun z =>
      thetaH (γ • z) * f (γ • z) - χ * autDen γ z ^ 2 * (thetaH z * f z) := by
    fun_prop
  refine sub_eq_zero.1 (eq_zero_of_mul_thetaH_pow hg 3 (fun w => ?_) z)
  have h4 := thetaH_pow_four hθ γ hγ w
  have hw := h w
  linear_combination thetaH (γ • w) * hw + χ * f w * h4

/-- If `|f(Az)| ≤ c |cz+d|^{3/2}` for `Im z` large, for every `A ∈ SL₂(ℤ)`, then
`(cz+d)^{-2} θ(Az) f(Az)` is bounded at `i∞` for every `A ∈ SL₂(ℤ)`. -/
theorem isBoundedAtImInfty_thetaH_mul (hθ : ThetaMultiplierLaw) {f : ℍ → ℂ}
    (hf : ∀ A : SL(2, ℤ), ∃ c A₀ : ℝ, ∀ z : ℍ, A₀ ≤ z.im →
      ‖f (A • z)‖ ≤ c * ‖autDen A z‖ ^ ((3 : ℝ) / 2))
    (A : SL(2, ℤ)) :
    IsBoundedAtImInfty (fun z => thetaH (A • z) * f (A • z) * autDen A z ^ (-2 : ℤ)) := by
  obtain ⟨C, A₀, hC⟩ := thetaGrowth hθ A
  obtain ⟨c, A₁, hc⟩ := hf A
  rw [isBoundedAtImInfty_iff]
  refine ⟨C * c, max A₀ A₁, fun z hz => ?_⟩
  have h0 := hC z (le_of_max_le_left hz)
  have h1 := hc z (le_of_max_le_right hz)
  have hn : 0 < ‖autDen A z‖ := norm_pos_iff.2 (autDen_ne_zero A z)
  rw [norm_mul, norm_mul, norm_zpow]
  have hprod : ‖thetaH (A • z)‖ * ‖f (A • z)‖ ≤
      (C * ‖autDen A z‖ ^ (1 / 2 : ℝ)) * (c * ‖autDen A z‖ ^ ((3 : ℝ) / 2)) :=
    mul_le_mul h0 h1 (norm_nonneg _) (le_trans (norm_nonneg _) h0)
  have hpow : ‖autDen A z‖ ^ (1 / 2 : ℝ) * ‖autDen A z‖ ^ ((3 : ℝ) / 2) = ‖autDen A z‖ ^ 2 := by
    rw [← Real.rpow_add hn, show (1 / 2 : ℝ) + 3 / 2 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  calc ‖thetaH (A • z)‖ * ‖f (A • z)‖ * ‖autDen A z‖ ^ (-2 : ℤ)
      ≤ (C * ‖autDen A z‖ ^ (1 / 2 : ℝ)) * (c * ‖autDen A z‖ ^ ((3 : ℝ) / 2)) *
          ‖autDen A z‖ ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = C * c * (‖autDen A z‖ ^ 2 * ‖autDen A z‖ ^ (-2 : ℤ)) := by rw [← hpow]; ring
    _ = C * c := by
        rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero _ hn.ne'), mul_one]

end ZInQ.Contrib.OneProof.Ms7Mx.R2.Cusp
