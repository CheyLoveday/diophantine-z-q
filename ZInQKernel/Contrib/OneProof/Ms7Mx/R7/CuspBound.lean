import Mathlib
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Multiplier

/-!
# Cusp bounds from a transformation law for the fourth power

If `f` is holomorphic on the upper half-plane, `f⁴` transforms like a modular form of weight `6`
for the principal congruence subgroup `Γ(N)`, and `f` has at most polynomial growth in `1 / Im z`,
then `f` satisfies the weight-`3/2` cusp bound at every cusp.

The proof: for fixed `γ`, the function `g = f⁴ ∣[6] γ` is holomorphic and periodic of period `N`,
of polynomial growth in `Im z` on `Im z ≥ 1`. In the coordinate `q = e^{2πiz/N}` it is holomorphic
on the punctured unit disc and `o(1/|q|)` at `0`, hence extends holomorphically across `0` by
Riemann's removable singularity theorem; so `g` is bounded for large `Im z`, and taking fourth
roots gives the bound.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R7

open UpperHalfPlane CongruenceSubgroup
open ZInQ.Contrib.OneProof.Ms3HalfWeight (autDen)
open scoped MatrixGroups Manifold

/-- The standard automorphy factor `denom` agrees with `autDen`. -/
lemma denom_eq_autDen (γ : SL(2, ℤ)) (z : ℍ) :
    denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ))
      z = autDen γ z :=
  ModularGroup.denom_apply γ z

lemma autDen_ne_zero_cusp (γ : SL(2, ℤ)) (z : ℍ) : autDen γ z ≠ 0 := by
  rw [← denom_eq_autDen]
  exact denom_ne_zero _ z

/-- The weight-`6` slash action of `SL(2, ℤ)` written with `autDen`. -/
lemma slash_apply_six (F : ℍ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    SlashAction.map (6 : ℤ) γ F z = F (γ • z) * autDen γ z ^ (-6 : ℤ) := by
  rw [ModularForm.SL_slash_apply, denom_eq_autDen]

/-- A weight-`6` transformation law is invariance under the slash action. -/
lemma slash_inv (N : ℕ) (F : ℍ → ℂ)
    (hF : ∀ δ : SL(2, ℤ), δ ∈ Gamma N → ∀ w : ℍ, F (δ • w) = autDen δ w ^ 6 * F w)
    (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma N) : SlashAction.map (6 : ℤ) δ F = F := by
  funext w
  rw [slash_apply_six, hF δ hδ w, zpow_neg]
  have := autDen_ne_zero_cusp δ w
  have h6 : autDen δ w ^ (6 : ℤ) = autDen δ w ^ (6 : ℕ) := zpow_natCast _ 6
  rw [h6]
  field_simp

/-- The translate `F ∣[6] γ` of a `Γ(N)`-invariant function is periodic of period `N n`. -/
lemma slash_periodic (N : ℕ) (F : ℍ → ℂ)
    (hinv : ∀ δ : SL(2, ℤ), δ ∈ Gamma N → SlashAction.map (6 : ℤ) δ F = F)
    (γ : SL(2, ℤ)) (n : ℤ) (z : ℍ) :
    SlashAction.map (6 : ℤ) γ F (ModularGroup.T ^ ((N : ℤ) * n) • z) =
      SlashAction.map (6 : ℤ) γ F z := by
  have hT : ModularGroup.T ^ ((N : ℤ) * n) ∈ Gamma N := by
    have := ModularGroup_T_pow_mem_Gamma (N : ℤ) ((N : ℤ) * n) (dvd_mul_right _ _)
    simpa using this
  have hδ : γ * ModularGroup.T ^ ((N : ℤ) * n) * γ⁻¹ ∈ Gamma N :=
    (Gamma_normal N).conj_mem _ hT γ
  have hmul : γ * ModularGroup.T ^ ((N : ℤ) * n) =
      (γ * ModularGroup.T ^ ((N : ℤ) * n) * γ⁻¹) * γ := (inv_mul_cancel_right _ _).symm
  have key : SlashAction.map (6 : ℤ) (ModularGroup.T ^ ((N : ℤ) * n))
      (SlashAction.map (6 : ℤ) γ F) = SlashAction.map (6 : ℤ) γ F := by
    rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul, hinv _ hδ]
  have h1 := congrFun key z
  rw [slash_apply_six (SlashAction.map (6 : ℤ) γ F) (ModularGroup.T ^ ((N : ℤ) * n)) z] at h1
  have hden : autDen (ModularGroup.T ^ ((N : ℤ) * n)) z = 1 := by
    simp [autDen, ModularGroup.coe_T_zpow]
  rw [hden, one_zpow, mul_one] at h1
  exact h1

lemma one_le_norm_autDen (γ : SL(2, ℤ)) (z : ℍ) (hz : 1 ≤ z.im) : 1 ≤ ‖autDen γ z‖ := by
  by_cases hc : γ 1 0 = 0
  · have hdet := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with h | h <;>
      simp [autDen, hc, h.2]
  · have h1 : (1 : ℝ) ≤ |((γ 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    have h2 : |(autDen γ z).im| ≤ ‖autDen γ z‖ := Complex.abs_im_le_norm _
    have h3 : (autDen γ z).im = ((γ 1 0 : ℤ) : ℝ) * z.im := by simp [autDen]
    rw [h3, abs_mul, abs_of_pos z.im_pos] at h2
    nlinarith

lemma norm_autDen_le (γ : SL(2, ℤ)) (N : ℝ) (z : ℍ) (hre : |z.re| ≤ N) (hz : 1 ≤ z.im) :
    ‖autDen γ z‖ ≤ (|((γ 1 0 : ℤ) : ℝ)| * (N + 1) + |((γ 1 1 : ℤ) : ℝ)|) * z.im := by
  have h1 : ‖autDen γ z‖ ≤ ‖((γ 1 0 : ℤ) : ℂ)‖ * ‖(z : ℂ)‖ + ‖((γ 1 1 : ℤ) : ℂ)‖ := by
    unfold autDen
    exact (norm_add_le _ _).trans (by rw [norm_mul])
  have h2 : ‖(z : ℂ)‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im _
  rw [Complex.norm_intCast, Complex.norm_intCast] at h1
  rw [abs_of_pos z.im_pos] at h2
  have hc := abs_nonneg ((γ 1 0 : ℤ) : ℝ)
  have hd := abs_nonneg ((γ 1 1 : ℤ) : ℝ)
  have hN : 0 ≤ N := (abs_nonneg _).trans hre
  have h3 : |((γ 1 0 : ℤ) : ℝ)| * ‖(z : ℂ)‖ ≤ |((γ 1 0 : ℤ) : ℝ)| * (N + z.im) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  have h4 : N + z.im ≤ (N + 1) * z.im := by nlinarith
  have h5 : |((γ 1 0 : ℤ) : ℝ)| * (N + z.im) ≤ |((γ 1 0 : ℤ) : ℝ)| * ((N + 1) * z.im) :=
    mul_le_mul_of_nonneg_left h4 hc
  have h6 : |((γ 1 1 : ℤ) : ℝ)| ≤ |((γ 1 1 : ℤ) : ℝ)| * z.im := le_mul_of_one_le_right hd hz
  nlinarith

/-- Pointwise growth of `f⁴ ∣[6] γ` on `Im z ≥ 1`. -/
lemma norm_slash_le (f : ℍ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ w : ℍ, ‖f w‖ ≤ C * (1 + 1 / w.im ^ 2)) (γ : SL(2, ℤ)) (z : ℍ)
    (hz : 1 ≤ z.im) :
    ‖SlashAction.map (6 : ℤ) γ (fun w => f w ^ 4) z‖ ≤ 16 * C ^ 4 * ‖autDen γ z‖ ^ 10 := by
  have hu1 : 1 ≤ ‖autDen γ z‖ := one_le_norm_autDen γ z hz
  have hu0 : 0 < ‖autDen γ z‖ := by linarith
  have him : (γ • z).im = z.im / ‖autDen γ z‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, denom_eq_autDen, Complex.normSq_eq_norm_sq]
  have hy : 0 < z.im := z.im_pos
  have hf1 : ‖f (γ • z)‖ ≤ 2 * C * ‖autDen γ z‖ ^ 4 := by
    have h := hgrowth (γ • z)
    rw [him] at h
    have h2 : 1 / (z.im / ‖autDen γ z‖ ^ 2) ^ 2 = ‖autDen γ z‖ ^ 4 / z.im ^ 2 := by
      field_simp
    rw [h2] at h
    have h3 : ‖autDen γ z‖ ^ 4 / z.im ^ 2 ≤ ‖autDen γ z‖ ^ 4 :=
      div_le_self (by positivity) (by nlinarith)
    have h4 : 1 ≤ ‖autDen γ z‖ ^ 4 := one_le_pow₀ hu1
    nlinarith
  rw [slash_apply_six, norm_mul, norm_pow, norm_zpow, zpow_neg]
  have h6 : ‖autDen γ z‖ ^ (6 : ℤ) = ‖autDen γ z‖ ^ (6 : ℕ) := zpow_natCast _ 6
  rw [h6]
  have h7 : ‖f (γ • z)‖ ^ 4 ≤ (2 * C * ‖autDen γ z‖ ^ 4) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hf1 4
  calc ‖f (γ • z)‖ ^ 4 * (‖autDen γ z‖ ^ 6)⁻¹
      ≤ (2 * C * ‖autDen γ z‖ ^ 4) ^ 4 * (‖autDen γ z‖ ^ 6)⁻¹ :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = 16 * C ^ 4 * ‖autDen γ z‖ ^ 10 := by
        field_simp
        ring

/-- Polynomial growth of `f⁴ ∣[6] γ` on `Im z ≥ 1`, uniformly in `Re z`, using periodicity. -/
lemma slash_bound (N : ℕ) [NeZero N] (f : ℍ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ w : ℍ, ‖f w‖ ≤ C * (1 + 1 / w.im ^ 2))
    (hinv : ∀ δ : SL(2, ℤ), δ ∈ Gamma N →
      SlashAction.map (6 : ℤ) δ (fun w => f w ^ 4) = fun w => f w ^ 4)
    (γ : SL(2, ℤ)) :
    ∃ K : ℝ, ∀ z : ℍ, 1 ≤ z.im →
      ‖SlashAction.map (6 : ℤ) γ (fun w => f w ^ 4) z‖ ≤ K * z.im ^ 10 := by
  refine ⟨16 * C ^ 4 * (|((γ 1 0 : ℤ) : ℝ)| * ((N : ℝ) + 1) + |((γ 1 1 : ℤ) : ℝ)|) ^ 10,
    fun z hz => ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = -⌊z.re / (N : ℝ)⌋ := ⟨_, rfl⟩
  have hz' : ModularGroup.T ^ ((N : ℤ) * n) • z = ((((N : ℤ) * n : ℤ)) : ℝ) +ᵥ z :=
    modular_T_zpow_smul z _
  rw [← slash_periodic N _ hinv γ n z, hz']
  have hre' : (((((N : ℤ) * n : ℤ)) : ℝ) +ᵥ z).re = z.re - N * ⌊z.re / (N : ℝ)⌋ := by
    rw [vadd_re, hn]
    push_cast
    ring
  have him : (((((N : ℤ) * n : ℤ)) : ℝ) +ᵥ z).im = z.im := vadd_im _ _
  have hfl1 := Int.floor_le (z.re / (N : ℝ))
  have hfl2 := Int.lt_floor_add_one (z.re / (N : ℝ))
  have hm1 : (N : ℝ) * ⌊z.re / (N : ℝ)⌋ ≤ z.re := by
    have := mul_le_mul_of_nonneg_left hfl1 hN.le
    rwa [mul_div_cancel₀ _ hN.ne'] at this
  have hm2 : z.re < (N : ℝ) * ⌊z.re / (N : ℝ)⌋ + N := by
    have := mul_lt_mul_of_pos_left hfl2 hN
    rw [mul_div_cancel₀ _ hN.ne'] at this
    linarith
  have habs : |(((((N : ℤ) * n : ℤ)) : ℝ) +ᵥ z).re| ≤ N := by
    rw [hre']
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hzw : 1 ≤ (((((N : ℤ) * n : ℤ)) : ℝ) +ᵥ z).im := by rw [him]; exact hz
  refine (norm_slash_le f C hC hgrowth γ _ hzw).trans ?_
  have hb := norm_autDen_le γ N _ habs hzw
  rw [him] at hb
  calc 16 * C ^ 4 * ‖autDen γ (((((N : ℤ) * n : ℤ)) : ℝ) +ᵥ z)‖ ^ 10
      ≤ 16 * C ^ 4 * ((|((γ 1 0 : ℤ) : ℝ)| * ((N : ℝ) + 1) + |((γ 1 1 : ℤ) : ℝ)|) * z.im) ^ 10 := by
        gcongr
    _ = 16 * C ^ 4 * (|((γ 1 0 : ℤ) : ℝ)| * ((N : ℝ) + 1) + |((γ 1 1 : ℤ) : ℝ)|) ^ 10 *
          z.im ^ 10 := by ring

open Filter Topology Function.Periodic in
/-- A holomorphic periodic function on `ℍ` of polynomial growth in `Im z` is bounded near the cusp
`i∞` (removable singularity in the coordinate `q = e^{2πiz/H}`). -/
lemma bounded_of_periodic (H : ℝ) (hH : 0 < H) (g : ℍ → ℂ)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hper : ∀ z : ℍ, g (H +ᵥ z) = g z) (K : ℝ)
    (hK : ∀ z : ℍ, 1 ≤ z.im → ‖g z‖ ≤ K * z.im ^ 10) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ z : ℍ, A ≤ z.im → ‖g z‖ ≤ B := by
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ (g ∘ ofComplex) w := fun w hw =>
    (UpperHalfPlane.mdifferentiable_iff.1 hg).differentiableAt (hU.mem_nhds hw)
  have hperφ : Function.Periodic (g ∘ ofComplex) H := by
    intro w
    by_cases hw : 0 < w.im
    · have hw' : 0 < (w + H).im := by simpa using hw
      simp only [Function.comp_apply]
      rw [ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw, ← hper ⟨w, hw⟩]
      congr 1
      apply UpperHalfPlane.ext
      simp [add_comm]
    · have hw' : (w + H).im ≤ 0 := by simpa using hw
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
        ofComplex_apply_of_im_nonpos (not_lt.mp hw)]
  set f₀ : ℂ → ℂ := (g ∘ ofComplex) ∘ invQParam H with hf₀
  have hd : DifferentiableOn ℂ f₀ (Metric.ball 0 1 \ {0}) := by
    intro q hq
    have hq1 : ‖q‖ < 1 := mem_ball_zero_iff.1 hq.1
    have hq0 : q ≠ 0 := hq.2
    have hw := im_invQParam_pos_of_norm_lt_one hH hq1 hq0
    have h1 := differentiableAt_cuspFunction hH.ne' hperφ (hdiff _ hw)
    rw [qParam_right_inv hH.ne' hq0] at h1
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hq0] with p hp
    rw [Function.Periodic.cuspFunction, Function.update_of_ne (show p ≠ 0 from hp)]
  have hb' : Tendsto (fun y : ℝ => K * y ^ 10 * Real.exp (-2 * Real.pi * y / H)) atTop (𝓝 0) := by
    have ha : 0 < 2 * Real.pi / H := by positivity
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10).comp
      (tendsto_id.const_mul_atTop ha)
    have h2 := h1.const_mul (K / (2 * Real.pi / H) ^ 10)
    rw [mul_zero] at h2
    refine h2.congr (fun y => ?_)
    simp only [Function.comp_apply, id]
    have hne : (2 * Real.pi / H) ^ 10 ≠ 0 := by positivity
    rw [show -(2 * Real.pi / H * y) = -2 * Real.pi * y / H by ring, mul_pow]
    field_simp
  have hb : Tendsto (fun q => K * (invQParam H q).im ^ 10 *
      Real.exp (-2 * Real.pi * (invQParam H q).im / H)) (𝓝[≠] 0) (𝓝 0) :=
    hb'.comp (tendsto_comap.comp (invQParam_tendsto hH))
  have hkey : Tendsto (fun q => f₀ q * q) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ hb
    have hev1 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ≠ 0 := self_mem_nhdsWithin
    have hev2 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Metric.ball (0 : ℂ) 1 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
    have hev3 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 ≤ (invQParam H q).im :=
      (tendsto_comap.comp (invQParam_tendsto hH)).eventually_ge_atTop 1
    filter_upwards [hev1, hev2, hev3] with q hq0 hq1 hq3
    have hw : 0 < (invQParam H q).im := by linarith
    have hnq : ‖q‖ = Real.exp (-2 * Real.pi * (invQParam H q).im / H) := by
      rw [← norm_qParam, qParam_right_inv hH.ne' hq0]
    have hgq : f₀ q = g ⟨invQParam H q, hw⟩ := by
      simp only [hf₀, Function.comp_apply, ofComplex_apply_of_im_pos hw]
    rw [norm_mul, hgq, hnq]
    exact mul_le_mul_of_nonneg_right (hK ⟨_, hw⟩ hq3) (Real.exp_pos _).le
  have ho : (fun q => f₀ q - f₀ 0) =o[𝓝[≠] 0] fun q => (q - 0)⁻¹ := by
    rw [Asymptotics.isLittleO_iff_tendsto]
    · have e : (fun x => (f₀ x - f₀ 0) / (x - 0)⁻¹) = fun x => f₀ x * x - f₀ 0 * x := by
        funext x
        rw [sub_zero, div_inv_eq_mul, sub_mul]
      rw [e]
      have h2 : Tendsto (fun x : ℂ => f₀ 0 * x) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun x : ℂ => f₀ 0 * x) (𝓝 0) (𝓝 (f₀ 0 * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := hkey.sub h2
      rwa [sub_zero] at this
    · intro x hx
      rw [sub_zero, inv_eq_zero] at hx
      rw [hx, sub_self]
  have hGd := Complex.differentiableOn_update_limUnder_of_isLittleO
    (Metric.ball_mem_nhds (0 : ℂ) one_pos) hd ho
  have hcont : ContinuousAt (Function.Periodic.cuspFunction H (g ∘ ofComplex)) 0 :=
    (hGd.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
  have hev : ∀ᶠ q in 𝓝 (0 : ℂ), ‖Function.Periodic.cuspFunction H (g ∘ ofComplex) q‖ ≤
      ‖Function.Periodic.cuspFunction H (g ∘ ofComplex) 0‖ + 1 :=
    hcont.norm.tendsto.eventually (ge_mem_nhds (lt_add_one _))
  have hev2 : ∀ᶠ w in comap Complex.im atTop,
      ‖Function.Periodic.cuspFunction H (g ∘ ofComplex) (qParam H w)‖ ≤
        ‖Function.Periodic.cuspFunction H (g ∘ ofComplex) 0‖ + 1 :=
    ((qParam_tendsto hH).mono_right nhdsWithin_le_nhds).eventually hev
  rw [eventually_comap, eventually_atTop] at hev2
  obtain ⟨A, hA⟩ := hev2
  refine ⟨A, ‖Function.Periodic.cuspFunction H (g ∘ ofComplex) 0‖ + 1, by positivity,
    fun z hz => ?_⟩
  have h1 := hA z.im hz (z : ℂ) rfl
  rwa [eq_cuspFunction hH.ne' hperφ, Function.comp_apply, ofComplex_apply] at h1

theorem cusp_of_pow_four (N : ℕ) [NeZero N] (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hF : ∀ δ : SL(2, ℤ), δ ∈ Gamma N → ∀ w : ℍ,
      f (δ • w) ^ 4 = ((δ 1 0 : ℂ) * w + (δ 1 1 : ℂ)) ^ 6 * f w ^ 4)
    (hgrowth : ∃ C : ℝ, ∀ w : ℍ, ‖f w‖ ≤ C * (1 + 1 / w.im ^ 2)) :
    ∀ γ : SL(2, ℤ), ∃ c A : ℝ, ∀ z : ℍ, A ≤ z.im →
      ‖f (γ • z)‖ ≤ c * ‖autDen γ z‖ ^ ((3 : ℝ) / 2) := by
  intro γ
  obtain ⟨C, hC⟩ := hgrowth
  have hC0 : 0 ≤ C := by
    have h := hC UpperHalfPlane.I
    have hpos : 0 < 1 + 1 / UpperHalfPlane.I.im ^ 2 := by positivity
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hpos
    linarith [norm_nonneg (f UpperHalfPlane.I)]
  have hinv : ∀ δ : SL(2, ℤ), δ ∈ Gamma N →
      SlashAction.map (6 : ℤ) δ (fun w => f w ^ 4) = fun w => f w ^ 4 :=
    slash_inv N (fun w => f w ^ 4) (fun δ hδ w => hF δ hδ w)
  obtain ⟨K, hK⟩ := slash_bound N f C hC0 hC hinv γ
  have hFmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w => f w ^ 4) := hf.pow 4
  have hgmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (SlashAction.map (6 : ℤ) γ (fun w => f w ^ 4)) :=
    hFmd.slash 6 _
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hper : ∀ z : ℍ, SlashAction.map (6 : ℤ) γ (fun w => f w ^ 4) ((N : ℝ) +ᵥ z) =
      SlashAction.map (6 : ℤ) γ (fun w => f w ^ 4) z := by
    intro z
    have h := slash_periodic N (fun w => f w ^ 4) hinv γ 1 z
    have e : ((((N : ℤ) * 1 : ℤ)) : ℝ) = (N : ℝ) := by push_cast; ring
    rw [modular_T_zpow_smul, e] at h
    exact h
  obtain ⟨A, B, hB0, hAB⟩ := bounded_of_periodic (N : ℝ) hN _ hgmd hper K hK
  refine ⟨B ^ ((1 : ℝ) / 4), A, fun z hz => ?_⟩
  have hu0 : 0 ≤ ‖autDen γ z‖ := norm_nonneg _
  have hne := autDen_ne_zero_cusp γ z
  have hgz := slash_apply_six (fun w => f w ^ 4) γ z
  have hF4 : f (γ • z) ^ 4 =
      SlashAction.map (6 : ℤ) γ (fun w => f w ^ 4) z * autDen γ z ^ 6 := by
    rw [hgz, zpow_neg]
    have h6 : autDen γ z ^ (6 : ℤ) = autDen γ z ^ (6 : ℕ) := zpow_natCast _ 6
    rw [h6]
    field_simp
  have h4 : ‖f (γ • z)‖ ^ 4 ≤ B * ‖autDen γ z‖ ^ 6 := by
    have := congrArg norm hF4
    rw [norm_pow, norm_mul, norm_pow] at this
    rw [this]
    exact mul_le_mul_of_nonneg_right (hAB z hz) (by positivity)
  have hx : ‖f (γ • z)‖ = (‖f (γ • z)‖ ^ 4) ^ ((1 : ℝ) / 4) := by
    rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (norm_nonneg _) (by norm_num)]
  calc ‖f (γ • z)‖ = (‖f (γ • z)‖ ^ 4) ^ ((1 : ℝ) / 4) := hx
    _ ≤ (B * ‖autDen γ z‖ ^ 6) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    _ = B ^ ((1 : ℝ) / 4) * ‖autDen γ z‖ ^ ((3 : ℝ) / 2) := by
        rw [Real.mul_rpow hB0 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hu0]
        norm_num

end ZInQ.Contrib.OneProof.Ms7Mx.R7
