import ZInQKernel.Contrib.EisensteinWt2.Combination

/-!
# Combinations at `i∞`

For `N ≠ 0` and `v ∈ ℤ²` not divisible by `N`, the function `wpTorsion N v` tends at `i∞` to the
constant term `wpConst N v` of its `q`-expansion: each term of the expansion tends to its value at
`q_N = 0`, and for `Im τ ≥ 1` the terms are dominated by a summable sequence independent of `τ`.
By linearity, a combination `wpComb N W` with `W 0 = 0` tends to `Σ_w W(w) wpConst N (lift w)`.

## Main results

* `tendsto_qN_atImInfty`: `q_N = exp(2πiτ/N) → 0` at `i∞`.
* `tendsto_wpTorsion_atImInfty`: the limit of `wpTorsion N v` at `i∞`.
* `tendsto_wpComb_atImInfty`: the limit of a combination at `i∞`.
-/

noncomputable section

open UpperHalfPlane Filter Topology

namespace ZInQ.Contrib.EisensteinWt2

/-- `‖q_N‖ = exp(-2π Im τ / N)`. -/
theorem norm_qN_eq (N : ℕ) (τ : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ / N)‖ = Real.exp (-(2 * Real.pi * τ.im / N)) := by
  have hre : (2 * Real.pi * Complex.I * τ / N).re = -(2 * Real.pi * τ.im / N) := by
    rw [Complex.div_natCast_re]
    simp
    ring
  rw [Complex.norm_exp, hre]

/-- `q_N = exp(2πiτ/N) → 0` at `i∞`. -/
theorem tendsto_qN_atImInfty {N : ℕ} (hN : N ≠ 0) :
    Tendsto (fun τ : ℍ => Complex.exp (2 * Real.pi * Complex.I * τ / N)) atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_qN_eq]
  have hc : 0 < 2 * Real.pi / N :=
    div_pos (mul_pos two_pos Real.pi_pos) (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have h1 : Tendsto (fun τ : ℍ => 2 * Real.pi / N * τ.im) atImInfty atTop :=
    (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop hc
  have h2 : Tendsto (fun τ : ℍ => -(2 * Real.pi * τ.im / N)) atImInfty atBot := by
    refine tendsto_neg_atTop_atBot.comp (h1.congr fun τ => ?_)
    ring
  exact Real.tendsto_exp_atBot.comp h2

/-- **The value of `wpTorsion N v` at `i∞`** is the constant term of its `q`-expansion. -/
theorem tendsto_wpTorsion_atImInfty {N : ℕ} (hN : N ≠ 0) (v : Fin 2 → ℤ)
    (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1)) :
    Tendsto (wpTorsion N v) atImInfty (𝓝 (wpConst N v)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set ρ : ℝ := Real.exp (-(2 * Real.pi / N)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ‖ρ‖ < 1 := by
    rw [Real.norm_of_nonneg hρ0, hρ, ← Real.exp_zero, Real.exp_lt_exp]
    have : 0 < 2 * Real.pi / N := div_pos (mul_pos two_pos Real.pi_pos) hNr
    linarith
  -- a summable majorant of the terms of the expansion, valid for `Im τ ≥ 1`
  have hsum : Summable (fun r : ℕ =>
      (‖wpConst N v‖ + 16 * Real.pi ^ 2 * (r : ℝ) ^ 2) * ρ ^ r) := by
    have h1 := (summable_geometric_of_lt_one hρ0
      (by rwa [Real.norm_of_nonneg hρ0] at hρ1)).mul_left ‖wpConst N v‖
    have h2 := (summable_pow_mul_geometric_of_norm_lt_one 2 hρ1).mul_left (16 * Real.pi ^ 2)
    refine (h1.add h2).congr (fun r => ?_)
    ring
  have hev : ∀ᶠ τ : ℍ in atImInfty, 1 ≤ τ.im :=
    (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).eventually_ge_atTop 1
  have hbound : ∀ᶠ τ : ℍ in atImInfty, ∀ r : ℕ,
      ‖(if r = 0 then wpConst N v else wpCoeff N v r) *
          Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r‖ ≤
        (‖wpConst N v‖ + 16 * Real.pi ^ 2 * (r : ℝ) ^ 2) * ρ ^ r := by
    filter_upwards [hev] with τ hτ r
    have hq : ‖Complex.exp (2 * Real.pi * Complex.I * τ / N)‖ ≤ ρ := by
      rw [norm_qN_eq, hρ, Real.exp_le_exp, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hNr.le
    have hc : ‖(if r = 0 then wpConst N v else wpCoeff N v r)‖ ≤
        ‖wpConst N v‖ + 16 * Real.pi ^ 2 * (r : ℝ) ^ 2 := by
      split_ifs
      · have : 0 ≤ 16 * Real.pi ^ 2 * (r : ℝ) ^ 2 := by positivity
        linarith
      · have := norm_wpCoeff_le N v r
        have := norm_nonneg (wpConst N v)
        linarith
    rw [norm_mul, norm_pow]
    exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hq r) (by positivity) (by positivity)
  -- termwise limits: `q_N ^ r → 0 ^ r`
  have hlim : ∀ r : ℕ, Tendsto (fun τ : ℍ => (if r = 0 then wpConst N v else wpCoeff N v r) *
      Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r) atImInfty
      (𝓝 ((if r = 0 then wpConst N v else wpCoeff N v r) * 0 ^ r)) :=
    fun r => ((tendsto_qN_atImInfty hN).pow r).const_mul _
  have hT : Tendsto (fun τ : ℍ => ∑' r : ℕ, (if r = 0 then wpConst N v else wpCoeff N v r) *
      Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r) atImInfty
      (𝓝 (∑' r : ℕ, (if r = 0 then wpConst N v else wpCoeff N v r) * 0 ^ r)) :=
    tendsto_tsum_of_dominated_convergence hsum hlim hbound
  have h0 : HasSum (fun r : ℕ => (if r = 0 then wpConst N v else wpCoeff N v r) * (0 : ℂ) ^ r)
      (wpConst N v) := by
    convert hasSum_single (f := fun r : ℕ => (if r = 0 then wpConst N v else wpCoeff N v r) *
      (0 : ℂ) ^ r) 0 (fun r hr => by simp [hr]) using 1
    simp
  rw [h0.tsum_eq] at hT
  exact hT.congr fun τ => (hasSum_wpTorsion_qExpansion hN v hv τ).tsum_eq

/-- **The value of a combination at `i∞`**: for `W 0 = 0`, the combination `Σ_w W(w) ℘_w` tends
at `i∞` to the constant term `Σ_w W(w) wpConst N (lift w)` of its `q`-expansion. -/
theorem tendsto_wpComb_atImInfty {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (hW0 : W 0 = 0) :
    Filter.Tendsto (wpComb N W) UpperHalfPlane.atImInfty
      (nhds (∑ w, W w * wpConst N (liftVec w))) := by
  have h : ∀ w ∈ (Finset.univ : Finset (Fin 2 → ZMod N)),
      Tendsto (fun τ : ℍ => W w * wpTorsion N (liftVec w) τ) atImInfty
        (𝓝 (W w * wpConst N (liftVec w))) := by
    intro w _
    by_cases hw : w = 0
    · subst hw
      simp only [hW0, zero_mul]
      exact tendsto_const_nhds
    · exact (tendsto_wpTorsion_atImInfty (NeZero.ne N) (liftVec w)
        (liftVec_not_dvd hw)).const_mul (W w)
  exact tendsto_finsetSum Finset.univ h

end ZInQ.Contrib.EisensteinWt2
