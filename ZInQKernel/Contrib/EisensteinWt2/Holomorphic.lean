import ZInQKernel.Contrib.EisensteinWt2.Defs

/-!
# Holomorphy of the Weierstrass function at `N`-torsion points

For `N ≠ 0` and `v ∈ ℤ²` with `v ∉ Nℤ²`, the function `τ ↦ ℘(ℤτ + ℤ; (v₀τ + v₁)/N)` is
holomorphic on the upper half-plane.

The proof follows the pattern used for Eisenstein series. On a compact subset of the upper
half-plane the terms of the lattice sum are bounded by a constant multiple of `‖x‖ ^ (-3)` for all
but finitely many `x`, so the finite partial sums converge locally uniformly; each partial sum is
holomorphic, hence so is the limit.
-/

noncomputable section

open UpperHalfPlane Filter

open scoped Manifold

namespace ZInQ.Contrib.EisensteinWt2

/-- The `x`-th term of the lattice sum for `wpTorsion N v τ`. -/
def wpTorsionTerm (N : ℕ) (v x : Fin 2 → ℤ) (τ : ℍ) : ℂ :=
  1 / (torsionPoint N v τ - latticePt x τ) ^ 2 - 1 / latticePt x τ ^ 2

theorem continuous_torsionPoint (N : ℕ) (v : Fin 2 → ℤ) : Continuous (torsionPoint N v) := by
  unfold torsionPoint latticePt
  fun_prop

/-- On a vertical strip, the terms are bounded by a constant multiple of `‖x‖ ^ (-3)` once `‖x‖`
is large. -/
theorem norm_wpTorsionTerm_le {N : ℕ} (v x : Fin 2 → ℤ) {A B r : ℝ} (hB : 0 < B) (hr : 0 < r)
    {τ : ℍ} (hτ : τ ∈ verticalStrip A B) (hz : ‖torsionPoint N v τ‖ < r)
    (hx : 2 * r / EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ≤ ‖x‖) :
    ‖wpTorsionTerm N v x τ‖ ≤
      10 * r * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-3 : ℝ) * ‖x‖ ^ (-3 : ℝ)) := by
  have hr₀ : 0 < EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ := EisensteinSeries.r_pos _
  have h2r : 2 * r ≤ EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ * ‖x‖ := by
    rw [div_le_iff₀ hr₀] at hx
    linarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at h2r
    linarith
  have hl : 2 * r ≤ ‖latticePt x τ‖ :=
    h2r.trans ((mul_le_mul_of_nonneg_right
      (EisensteinSeries.r_lower_bound_on_verticalStrip τ hB hτ) (norm_nonneg x)).trans
      (EisensteinSeries.r_mul_max_le τ hx0))
  calc ‖wpTorsionTerm N v x τ‖ ≤ 10 * r * ‖latticePt x τ‖ ^ (-3 : ℝ) :=
        PeriodPair.weierstrassP_bound r hr _ hz _ hl
    _ ≤ 10 * r * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-3 : ℝ) * ‖x‖ ^ (-3 : ℝ)) := by
        gcongr
        exact EisensteinSeries.summand_bound_of_mem_verticalStrip (by norm_num) x hB hτ

/-- The finite partial sums of the lattice sum converge locally uniformly to `wpTorsion N v`. -/
theorem tendstoLocallyUniformly_wpTorsion (N : ℕ) (v : Fin 2 → ℤ) :
    TendstoLocallyUniformly
      (fun (s : Finset (Fin 2 → ℤ)) (τ : ℍ) => ∑ x ∈ s, wpTorsionTerm N v x τ)
      (wpTorsion N v) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, hKAB⟩ := subset_verticalStrip_of_isCompact hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_torsionPoint N v).continuousOn
  have hr : 0 < |C| + 1 := by positivity
  have hCr : C < |C| + 1 := by linarith [le_abs_self C]
  have hu : Summable fun x : Fin 2 → ℤ =>
      10 * (|C| + 1) * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-3 : ℝ) * ‖x‖ ^ (-3 : ℝ)) :=
    ((EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)).mul_left _).mul_left _
  have hev : ∀ᶠ x : Fin 2 → ℤ in cofinite,
      2 * (|C| + 1) / EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ≤ ‖x‖ := by
    have h := tendsto_norm_cocompact_atTop (E := Fin 2 → ℤ)
    rw [cocompact_eq_cofinite] at h
    exact h.eventually_ge_atTop _
  refine (tendstoUniformlyOn_tsum_of_cofinite_eventually (f := wpTorsionTerm N v) (s := K) hu
    (hev.mono fun x hx τ hτ => norm_wpTorsionTerm_le v x hB hr (hKAB hτ)
      ((hC τ hτ).trans_lt hCr) hx)).congr_right fun τ _ => ?_
  exact (wpTorsion_eq_tsum N v τ).symm

/-- The partial sums, as functions on `ℂ`, converge locally uniformly on the upper half-plane. -/
theorem tendstoLocallyUniformlyOn_wpTorsion (N : ℕ) (v : Fin 2 → ℤ) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset (Fin 2 → ℤ)) => (fun τ : ℍ => ∑ x ∈ s, wpTorsionTerm N v x τ) ∘ ofComplex)
      (wpTorsion N v ∘ ofComplex) atTop {z : ℂ | 0 < z.im} := by
  have hsrc : ofComplex.source = {z : ℂ | 0 < z.im} := by simp [ofComplex]
  refine (tendstoLocallyUniformlyOn_univ.mpr (tendstoLocallyUniformly_wpTorsion N v)).comp _
    (Set.mapsTo_univ _ _) ?_
  rw [← hsrc]
  exact ofComplex.continuousOn

/-- Each term of the lattice sum is holomorphic on the upper half-plane. -/
theorem differentiableOn_wpTorsionTerm {N : ℕ} (hN : N ≠ 0) (v : Fin 2 → ℤ)
    (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1)) (x : Fin 2 → ℤ) :
    DifferentiableOn ℂ (wpTorsionTerm N v x ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  have hD : DifferentiableOn ℂ
      (fun z : ℂ => 1 / (((v 0 : ℂ) * z + v 1) / N - ((x 0 : ℂ) * z + x 1)) ^ 2)
      {z : ℂ | 0 < z.im} := by
    refine (differentiableOn_const _).div (by fun_prop) fun z hz => pow_ne_zero 2 ?_
    have h := torsionPoint_sub_latticePt hN v x ⟨z, hz⟩
    have h2 : latticePt (v - (N : ℤ) • x) ⟨z, hz⟩ / N ≠ 0 :=
      div_ne_zero (latticePt_sub_ne_zero v x hv _) (Nat.cast_ne_zero.mpr hN)
    rw [← h] at h2
    exact h2
  refine (hD.sub (EisensteinSeries.div_linear_zpow_differentiableOn 2 x)).congr fun z hz => ?_
  rw [comp_ofComplex_of_im_pos _ z hz]
  simp only [wpTorsionTerm, torsionPoint, latticePt, Pi.sub_apply, zpow_neg, zpow_ofNat, one_div]

/-- `τ ↦ ℘(ℤτ + ℤ; (v₀τ + v₁)/N)` is holomorphic on the upper half-plane when `v ∉ Nℤ²`. -/
theorem mdifferentiable_wpTorsion {N : ℕ} (hN : N ≠ 0) (v : Fin 2 → ℤ)
    (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (wpTorsion N v) := by
  refine UpperHalfPlane.mdifferentiable_iff.mpr ?_
  refine (tendstoLocallyUniformlyOn_wpTorsion N v).differentiableOn
    (Eventually.of_forall fun s => ?_) isOpen_upperHalfPlaneSet
  exact DifferentiableOn.fun_sum fun x _ => differentiableOn_wpTorsionTerm hN v hv x

end ZInQ.Contrib.EisensteinWt2
