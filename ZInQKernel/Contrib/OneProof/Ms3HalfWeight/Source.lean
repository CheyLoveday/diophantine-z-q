import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Operators
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.QSeries

/-!
# From the quotient form of the theta law to the explicit multiplier; `q`-expansions

A form given with the multiplier `θ(γz)/θ(z)` (a quotient, as in Shimura's definition
`j(γ, z) = θ(γz)/θ(z)`) satisfies the explicit law `f(γz) = ψ(d) j(γ,z)³ f(z)` of `Wt32`, given
the printed theta law: the two agree where `θ(z) ≠ 0`, the zeros of `θ` are isolated (`θ` is
analytic on `ℍ` and tends to `1` at `i∞`), and both sides are continuous (`cz + d` avoids the
branch cut of the principal square root). The same density argument gives `ψ(-1) = 1` for a
nonzero form. A holomorphic `1`-periodic function bounded at `i∞` has the absolutely convergent
`q`-expansion with Mathlib's `qExpansion` coefficients.

PROVED here.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups Manifold

/-- The function `w ↦ θ(w) = jacobiTheta (2w)` on `ℂ`. -/
def thetaC (w : ℂ) : ℂ := jacobiTheta (2 * w)

theorem thetaC_differentiableOn : DifferentiableOn ℂ thetaC {w : ℂ | 0 < w.im} := by
  intro w hw
  have hw' : 0 < w.im := hw
  have h2 : 0 < (2 * w).im := by
    have : (2 * w).im = 2 * w.im := by simp [Complex.mul_im]
    rw [this]
    linarith
  have hd : DifferentiableAt ℂ (fun y : ℂ => 2 * y) w := (differentiableAt_id.const_mul 2)
  exact ((differentiableAt_jacobiTheta h2).comp w hd).differentiableWithinAt

theorem thetaC_exists_ne_zero : ∃ w : ℂ, 0 < w.im ∧ thetaC w ≠ 0 := by
  have hc : Tendsto Complex.im (comap Complex.im atTop) atTop := tendsto_comap
  have hexp : Tendsto (fun τ : ℂ => Real.exp (-Real.pi * τ.im)) (comap Complex.im atTop)
      (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hc.const_mul_atTop Real.pi_pos)
    refine this.congr fun τ => ?_
    simp [neg_mul]
  have h1 : Tendsto (fun τ => jacobiTheta τ - 1) (comap Complex.im atTop) (𝓝 0) :=
    isBigO_at_im_infty_jacobiTheta_sub_one.trans_tendsto hexp
  have h2 : ∀ᶠ τ in comap Complex.im atTop, 0 < τ.im ∧ jacobiTheta τ ≠ 0 := by
    have hA := hc.eventually (eventually_gt_atTop (0 : ℝ))
    have hB := h1.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
    filter_upwards [hA, hB] with τ hτ hτ'
    refine ⟨hτ, fun h0 => ?_⟩
    simp [h0] at hτ'
  rw [eventually_comap, eventually_atTop] at h2
  obtain ⟨A, hA⟩ := h2
  let τ : ℂ := ⟨0, max A 1⟩
  obtain ⟨h3, h4⟩ := hA (max A 1) (le_max_left _ _) τ rfl
  refine ⟨τ / 2, ?_, ?_⟩
  · have : (τ / 2).im = τ.im / 2 := by simp
    rw [this]
    linarith
  · show jacobiTheta (2 * (τ / 2)) ≠ 0
    rw [mul_div_cancel₀ τ two_ne_zero]
    exact h4

/-- The zeros of `θ` on `ℍ` are nowhere dense: near every point `θ` is frequently nonzero. -/
theorem thetaH_frequently_ne_zero (z : ℍ) : ∃ᶠ w in 𝓝 z, thetaH w ≠ 0 := by
  obtain ⟨w0, hw0, hne⟩ := thetaC_exists_ne_zero
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have han : AnalyticOnNhd ℂ thetaC {w : ℂ | 0 < w.im} :=
    thetaC_differentiableOn.analyticOnNhd hU
  have hfreq : ∃ᶠ w in 𝓝 (z : ℂ), thetaC w ≠ 0 := by
    by_contra hc
    rw [not_frequently] at hc
    simp only [ne_eq, not_not] at hc
    have h2 : ∃ᶠ w in 𝓝[≠] (z : ℂ), thetaC w = 0 :=
      (hc.filter_mono nhdsWithin_le_nhds).frequently
    exact hne (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos h2 hw0)
  rw [← isOpenEmbedding_coe.map_nhds_eq, frequently_map] at hfreq
  exact hfreq

theorem jTheta_continuous (γ : SL(2, ℤ)) (hd : 0 < γ 1 1) : Continuous (jTheta γ) := by
  have hden : Continuous (autDen γ) := by
    unfold autDen
    exact (continuous_const.mul continuous_coe).add continuous_const
  have hslit : ∀ z, autDen γ z ∈ Complex.slitPlane := by
    intro z
    rw [Complex.mem_slitPlane_iff]
    by_cases hc : γ 1 0 = 0
    · left
      simp [autDen, hc]
      exact_mod_cast hd
    · right
      have : (autDen γ z).im = (γ 1 0 : ℝ) * z.im := by simp [autDen]
      rw [this]
      exact mul_ne_zero (by exact_mod_cast hc) z.im_pos.ne'
  unfold jTheta
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun z => ?_)
  exact (continuousAt_cpow_const (hslit z)).comp hden.continuousAt

theorem continuous_comp_smul {g : ℍ → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (γ : SL(2, ℤ)) :
    Continuous (fun z : ℍ => g (γ • z)) := by
  have hdet : 0 < ((γ : GL (Fin 2) ℝ)).det.val := by simp
  have hc := (UpperHalfPlane.mdifferentiable_smul hdet).continuous
  exact hg.continuous.comp hc

/-- **The quotient law gives the explicit law** (for `d > 0`). -/
theorem transform_of_div (hθ : ThetaMultiplierLaw) {N : ℕ} {ψ : DirichletCharacter ℂ (4 * N)}
    {g : ℍ → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (h : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (4 * N) → ∀ z : ℍ,
      g (γ • z) = ψ (γ 1 1 : ZMod (4 * N)) * (thetaH (γ • z) / thetaH z) ^ 3 * g z) :
    ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (4 * N) → 0 < γ 1 1 → ∀ z : ℍ,
      g (γ • z) = ψ (γ 1 1 : ZMod (4 * N)) * jTheta γ z ^ 3 * g z := by
  intro γ hγ hd z
  have hγ4 : γ ∈ Gamma0 4 := by
    rw [Gamma0_mem] at hγ ⊢
    have h1 := (CharP.intCast_eq_zero_iff (ZMod (4 * N)) (4 * N) _).1 hγ
    exact (CharP.intCast_eq_zero_iff (ZMod 4) 4 _).2
      (dvd_trans ⟨(N : ℤ), by push_cast; ring⟩ h1)
  have hS : IsClosed {w : ℍ | g (γ • w) = ψ (γ 1 1 : ZMod (4 * N)) * jTheta γ w ^ 3 * g w} :=
    isClosed_eq (continuous_comp_smul hg γ)
      ((continuous_const.mul ((jTheta_continuous γ hd).pow 3)).mul hg.continuous)
  refine hS.mem_of_frequently_of_tendsto ?_ tendsto_id
  refine (thetaH_frequently_ne_zero z).mono fun w hw => ?_
  show g (γ • w) = ψ (γ 1 1 : ZMod (4 * N)) * jTheta γ w ^ 3 * g w
  rw [h γ hγ w, hθ γ hγ4 hd w, mul_div_cancel_right₀ _ hw]

/-- **The character of a nonzero form is even.** -/
theorem even_of_div {N : ℕ} {ψ : DirichletCharacter ℂ (4 * N)} {g : ℍ → ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (h : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (4 * N) → ∀ z : ℍ,
      g (γ • z) = ψ (γ 1 1 : ZMod (4 * N)) * (thetaH (γ • z) / thetaH z) ^ 3 * g z)
    (hne : ∃ z, g z ≠ 0) : ψ (-1) = 1 := by
  obtain ⟨z0, hz0⟩ := hne
  have hopen : ∀ᶠ w in 𝓝 z0, g w ≠ 0 := hg.continuous.continuousAt.eventually_ne hz0
  obtain ⟨w, hθw, hgw⟩ := ((thetaH_frequently_ne_zero z0).and_eventually hopen).exists
  have hmem : (-1 : SL(2, ℤ)) ∈ Gamma0 (4 * N) := by
    rw [Gamma0_mem]
    simp
  have hw := h (-1) hmem w
  have hs : (-1 : SL(2, ℤ)) • w = w := by simp
  have h11 : (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod (4 * N)) = -1 := by simp
  rw [hs, div_self hθw, one_pow, mul_one, h11] at hw
  exact mul_right_cancel₀ hgw (hw.symm.trans (one_mul _).symm)

theorem autDen_ne_zero_src (γ : SL(2, ℤ)) (z : ℍ) : autDen γ z ≠ 0 := by
  intro h0
  have him : (autDen γ z).im = (γ 1 0 : ℝ) * z.im := by simp [autDen]
  have hc : (γ 1 0 : ℝ) = 0 := by
    have : (γ 1 0 : ℝ) * z.im = 0 := by rw [← him, h0]; simp
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h z.im_pos.ne'
  have hc' : γ 1 0 = 0 := by exact_mod_cast hc
  have hd : γ 1 1 = 0 := by
    have : autDen γ z = (γ 1 1 : ℂ) := by simp [autDen, hc']
    rw [this] at h0
    exact_mod_cast h0
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two, hc', hd] at hdet
  simp at hdet

/-- Vanishing at every cusp in the `Tendsto` form gives the bound of `Wt32.cusp`. -/
theorem cusp_of_tendsto {g : ℍ → ℂ}
    (h : ∀ α : SL(2, ℤ), Tendsto (fun z => ‖g (α • z)‖ * ‖autDen α z‖ ^ (-(3 : ℝ) / 2))
      atImInfty (𝓝 0)) :
    ∀ α : SL(2, ℤ), ∃ c A : ℝ, ∀ z : ℍ, A ≤ z.im →
      ‖g (α • z)‖ ≤ c * ‖autDen α z‖ ^ ((3 : ℝ) / 2) := by
  intro α
  have hev := (h α).eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hev
  refine ⟨1, A, fun z hz => ?_⟩
  have h1 : ‖g (α • z)‖ * ‖autDen α z‖ ^ (-(3 : ℝ) / 2) ≤ 1 := hA z hz
  have hpos : 0 < ‖autDen α z‖ := norm_pos_iff.2 (autDen_ne_zero_src α z)
  have hY : 0 < ‖autDen α z‖ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
  rw [neg_div, Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_le_one hY] at h1
  linarith

/-- **`q`-expansion of a holomorphic `1`-periodic function bounded at `i∞`**, with the
coefficients of Mathlib's `qExpansion 1`. -/
theorem hasQSeries_qExpansion {g : ℍ → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hper : ∀ z : ℍ, g ((1 : ℝ) +ᵥ z) = g z) (hbd : IsBoundedAtImInfty g) :
    HasQSeries g (fun n => PowerSeries.coeff n (qExpansion 1 g)) := by
  have hper' := UpperHalfPlane.periodic_comp_ofComplex hper
  intro z
  have hs := UpperHalfPlane.hasSum_qExpansion (h := 1) one_pos hper' hg hbd z
  refine ⟨?_, by simpa [smul_eq_mul] using hs⟩
  let : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, Function.injective_id⟩
  have hr := UpperHalfPlane.qExpansionFormalMultilinearSeries_radius (h := 1) g one_pos hper'
    hg hbd
  have hq : ‖qH z‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have hq' : ((‖qH z‖₊ : NNReal) : ENNReal) < 1 := by
    rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    exact hq
  have hsum := (qExpansionFormalMultilinearSeries 1 g).summable_norm_mul_pow
    (lt_of_lt_of_le hq' hr)
  refine hsum.congr fun n => ?_
  rw [qExpansionFormalMultilinearSeries_apply_norm, norm_mul, norm_pow, coe_nnnorm]
  rfl

end ZInQ.Contrib.OneProof.Ms3HalfWeight
