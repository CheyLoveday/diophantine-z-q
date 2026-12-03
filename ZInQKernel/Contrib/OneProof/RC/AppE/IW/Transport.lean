import ZInQKernel.Contrib.OneProof.RC.AppE.IW.HalfForm
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Row
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Cusps.Basic
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# `q`-expansions and coefficientwise conjugation

* `Nice f`: `f` is holomorphic on `ℍ`, `1`-periodic and bounded at `i∞`. For such functions the
  `q`-expansion at width `1` is additive and multiplicative, and determines the function.
* The `q`-expansion of `θ(z) = ∑_{n ∈ ℤ} q^{n²}` has coefficients `1, 2, 0` (at `0`, at nonzero
  squares, elsewhere), all integers.
* `exists_conj_cuspForm`: from `Shimura71Thm352` at `(Γ, k)`, for every cusp form `f` of weight `k`
  on `Γ` and every ring automorphism `σ` of `ℂ` there is a cusp form of weight `k` on `Γ` whose
  coefficients are the `σ`-images of those of `f`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open UpperHalfPlane CongruenceSubgroup Filter Matrix.SpecialLinearGroup PowerSeries
open ZInQ.Manuscript.RC.PrintsAnalytic (thetaFun thetaMultiplier)
open scoped MatrixGroups Manifold

/-- Holomorphic, `1`-periodic and bounded at `i∞`. -/
structure Nice (f : ℍ → ℂ) : Prop where
  hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  per : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z
  bdd : IsBoundedAtImInfty f

namespace Nice

variable {f g : ℍ → ℂ}

theorem periodic (hf : Nice f) : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + ((1 : ℝ) : ℂ)).im := by simpa using hw
    simp only [Function.comp, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw1]
    rw [← hf.per ⟨w, hw⟩]
    congr 1
    ext
    simp [UpperHalfPlane.coe_vadd, add_comm]
  · replace hw : w.im ≤ 0 := not_lt.mp hw
    have hw1 : (w + ((1 : ℝ) : ℂ)).im ≤ 0 := by simpa using hw
    simp only [Function.comp]
    rw [ofComplex_apply_eq_of_im_nonpos hw1 hw]

theorem analytic (hf : Nice f) : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  analyticAt_cuspFunction_zero one_pos hf.periodic hf.hol hf.bdd

theorem mul (hf : Nice f) (hg : Nice g) : Nice (f * g) := by
  refine ⟨hf.hol.mul hg.hol, fun z => by simp [hf.per z, hg.per z], ?_⟩
  obtain ⟨M₁, A₁, h₁⟩ := isBoundedAtImInfty_iff.mp hf.bdd
  obtain ⟨M₂, A₂, h₂⟩ := isBoundedAtImInfty_iff.mp hg.bdd
  refine isBoundedAtImInfty_iff.mpr ⟨M₁ * M₂, max A₁ A₂, fun z hz => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (h₁ z (le_trans (le_max_left _ _) hz)) (h₂ z (le_trans (le_max_right _ _) hz))
    (norm_nonneg _) (le_trans (norm_nonneg _) (h₁ z (le_trans (le_max_left _ _) hz)))

theorem sub (hf : Nice f) (hg : Nice g) : Nice (f - g) := by
  refine ⟨hf.hol.sub hg.hol, fun z => by simp [hf.per z, hg.per z], ?_⟩
  obtain ⟨M₁, A₁, h₁⟩ := isBoundedAtImInfty_iff.mp hf.bdd
  obtain ⟨M₂, A₂, h₂⟩ := isBoundedAtImInfty_iff.mp hg.bdd
  refine isBoundedAtImInfty_iff.mpr ⟨M₁ + M₂, max A₁ A₂, fun z hz => ?_⟩
  rw [Pi.sub_apply]
  exact le_trans (norm_sub_le _ _) (add_le_add (h₁ z (le_trans (le_max_left _ _) hz))
    (h₂ z (le_trans (le_max_right _ _) hz)))

theorem qExpansion_mul (hf : Nice f) (hg : Nice g) :
    qExpansion 1 (f * g) = qExpansion 1 f * qExpansion 1 g :=
  UpperHalfPlane.qExpansion_mul hf.analytic hg.analytic

/-- A nice function is determined by its `q`-expansion. -/
theorem eq_of_qExpansion_eq (hf : Nice f) (hg : Nice g) (h : qExpansion 1 f = qExpansion 1 g) :
    f = g := by
  have hs := hf.sub hg
  have h0 : qExpansion 1 (f - g) = 0 := by
    rw [qExpansion_sub hf.analytic hg.analytic, h, sub_self]
  exact sub_eq_zero.mp ((qExpansion_eq_zero_iff one_pos hs.periodic hs.hol hs.bdd).mp h0)

end Nice

theorem thetaFun_vadd (z : ℍ) : thetaFun ((1 : ℝ) +ᵥ z) = thetaFun z := by
  simp only [thetaFun, UpperHalfPlane.coe_vadd]
  rw [show (2 : ℂ) * (((1 : ℝ) : ℂ) + (z : ℂ)) = 2 + 2 * (z : ℂ) by push_cast; ring,
    jacobiTheta_two_add]

theorem thetaMultiplier_T (z : ℍ) : thetaMultiplier ModularGroup.T z = 1 := by
  unfold thetaMultiplier
  rw [UpperHalfPlane.modular_T_smul, thetaFun_vadd, div_self (thetaFun_ne_zero z)]

theorem den_one (z : ℍ) : den 1 z = 1 := by simp [den]

theorem T_mem_Gamma0 (M : ℕ) : ModularGroup.T ∈ Gamma0 M := by
  rw [Gamma0_mem]
  simp [ModularGroup.T]

/-- A form with a theta-multiplier law and polynomial growth is nice. -/
theorem nice_of_half {e M : ℕ} {χ : DirichletCharacter ℂ M} {f : ℍ → ℂ} (hl : HalfLaw e M χ f)
    (hg : HalfGrowth e f) : Nice f := by
  refine ⟨UpperHalfPlane.mdifferentiable_iff.mpr hl.holo, fun z => ?_, ?_⟩
  · rw [← UpperHalfPlane.modular_T_smul, hl.law _ (T_mem_Gamma0 M) z, thetaMultiplier_T]
    simp [ModularGroup.T]
  · obtain ⟨C, A, h⟩ := hg 1
    refine isBoundedAtImInfty_iff.mpr ⟨C, A, fun z hz => ?_⟩
    have := h z hz
    rwa [one_smul, den_one, norm_one, Real.one_rpow, mul_one] at this

/-- A cusp form on `Γ ∋ T` of finite index is nice. -/
theorem nice_of_cuspForm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ) {k : ℤ}
    (f : CuspForm (Γ.map (mapGL ℝ)) k) : Nice f := by
  refine ⟨f.holo', fun z => ?_, ?_⟩
  · rw [← UpperHalfPlane.modular_T_smul, cuspForm_apply_smul f hT z]
    simp [ModularGroup.T]
  · have h := vanishesAtCuspsSL_of_cuspForm f 1
    have hev := h.eventually (ge_mem_nhds one_pos)
    obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hev
    refine isBoundedAtImInfty_iff.mpr ⟨1, A, fun z hz => ?_⟩
    have := hA z hz
    simpa using this

/-! ## The `q`-expansion of `θ` -/

open Classical in
/-- The coefficients of `θ = ∑_{n ∈ ℤ} q^{n²}`. -/
def thetaCoeff (m : ℕ) : ℂ := if m = 0 then 1 else if IsSquare m then 2 else 0

theorem hasSum_thetaFun (z : ℍ) :
    HasSum (fun m : ℕ => thetaCoeff m • Function.Periodic.qParam 1 (z : ℂ) ^ m) (thetaFun z) := by
  classical
  set q := Function.Periodic.qParam 1 (z : ℂ)
  have h2z : 0 < (2 * (z : ℂ)).im := by simpa using mul_pos two_pos z.im_pos
  have hs := hasSum_nat_jacobiTheta h2z
  have hq : ∀ n : ℕ, Complex.exp (↑Real.pi * Complex.I * (↑n + 1) ^ 2 * (2 * (z : ℂ))) =
      q ^ ((n + 1) ^ 2) := by
    intro n
    simp only [q, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hq] at hs
  let g : ℕ → ℕ := fun n => (n + 1) ^ 2
  have hg : Function.Injective g := by
    intro a b hab
    have := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hab
    omega
  let b : ℕ → ℂ := fun m => if IsSquare m ∧ m ≠ 0 then q ^ m else 0
  have hb : HasSum b ((jacobiTheta (2 * (z : ℂ)) - 1) / 2) := by
    rw [← hg.hasSum_iff]
    · convert hs using 1
      funext n
      simp only [Function.comp, b, g]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨n + 1, by ring⟩, by positivity⟩)]
    · intro x hx
      simp only [b]
      refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
      rintro ⟨⟨r, hr⟩, hx0⟩
      apply hx
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hx0 hr
      exact ⟨r - 1, by simp only [g]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0), hr]; ring⟩
  have h1 : HasSum (fun m : ℕ => if m = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
  have htot := h1.add (hb.mul_left 2)
  have hval : 1 + 2 * ((jacobiTheta (2 * (z : ℂ)) - 1) / 2) = thetaFun z := by
    simp only [thetaFun]
    ring
  rw [hval] at htot
  convert htot using 1
  funext m
  simp only [thetaCoeff, b, smul_eq_mul]
  by_cases h0 : m = 0
  · simp [h0]
  · by_cases hsq : IsSquare m
    · simp [h0, hsq]
    · simp [h0, hsq]

theorem nice_theta : Nice thetaFun := nice_of_half halfLaw_theta halfGrowth_theta

theorem qExpansion_thetaFun_coeff (m : ℕ) : (qExpansion 1 thetaFun).coeff m = thetaCoeff m :=
  (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos nice_theta.analytic hasSum_thetaFun
    m).symm

theorem thetaCoeff_int (m : ℕ) : ∃ z : ℤ, thetaCoeff m = z := by
  unfold thetaCoeff
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨0, by simp⟩

theorem qExpansion_thetaFun_ne_zero : qExpansion 1 thetaFun ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  rw [qExpansion_thetaFun_coeff] at this
  simp [thetaCoeff] at this

/-- Coefficientwise action of a ring automorphism of `ℂ` on power series. -/
abbrev conjPS (σ : ℂ ≃+* ℂ) : PowerSeries ℂ →+* PowerSeries ℂ := PowerSeries.map σ.toRingHom

theorem conjPS_theta (σ : ℂ ≃+* ℂ) : conjPS σ (qExpansion 1 thetaFun) = qExpansion 1 thetaFun := by
  ext m
  rw [PowerSeries.coeff_map, qExpansion_thetaFun_coeff]
  obtain ⟨z, hz⟩ := thetaCoeff_int m
  rw [hz]
  exact map_intCast σ.toRingHom z

/-! ## Coefficientwise conjugation of integral-weight cusp forms (from Theorem 3.52) -/

/-- **Conjugate cusp forms.** From the rational-basis statement at `(Γ, k)`. -/
theorem exists_conj_cuspForm (hS : Shimura71Thm352) {N : ℕ} (hN : 0 < N)
    {Γ : Subgroup SL(2, ℤ)} (h1 : Gamma1 N ≤ Γ) (h0 : Γ ≤ Gamma0 N)
    (hT : (1 : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods) {k : ℤ} (hk : 2 ≤ k)
    (σ : ℂ ≃+* ℂ) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    ∃ f' : CuspForm (Γ.map (mapGL ℝ)) k, qExpansion 1 f' = conjPS σ (qExpansion 1 f) := by
  have hmem : f ∈ Submodule.span ℂ {f : CuspForm (Γ.map (mapGL ℝ)) k |
      ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 f).coeff n = (z : ℂ)} := by
    rw [hS N hN Γ h1 h0 k hk]
    exact Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    refine ⟨x, ?_⟩
    ext n
    rw [PowerSeries.coeff_map]
    obtain ⟨z, hz⟩ := hx n
    rw [hz]
    exact (map_intCast σ.toRingHom z).symm
  | zero =>
    refine ⟨0, ?_⟩
    simp [qExpansion_zero]
  | add x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    refine ⟨x' + y', ?_⟩
    rw [FunLike.coe_add, FunLike.coe_add, ModularForm.qExpansion_add one_pos hT,
      ModularForm.qExpansion_add one_pos hT, hx', hy', map_add]
  | smul c x _ hx =>
    obtain ⟨x', hx'⟩ := hx
    refine ⟨σ c • x', ?_⟩
    rw [FunLike.coe_smul, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hT,
      ModularForm.qExpansion_smul one_pos hT, hx']
    ext n
    simp [PowerSeries.coeff_map]

end ZInQ.Manuscript.RC.AppE.IW
