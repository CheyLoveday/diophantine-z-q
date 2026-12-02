import ZInQKernel.Contrib.OneProof.RC.AppE.IW.ThetaBridge
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.CuspBridge

/-!
# Forms of weight `e/2` with the theta multiplier

`HalfLaw e M χ f`: `f` is holomorphic on `ℍ` and `f(γz) = χ(d) j(γ, z)^e f(z)` for every
`γ ∈ Γ₀(M)`, where `j(γ, z) = θ(γz)/θ(z)`. Two growth conditions at the cusps are used:
`HalfGrowth e f` (`‖f(αz)‖ ≤ C ‖cz + d‖^{e/2}` near `∞`, for every `α ∈ SL₂(ℤ)`) and
`HalfVanish e f` (`‖f(αz)‖ ‖cz + d‖^{-e/2} → 0`).

Products add the weights and multiply the characters; a vanishing factor times a growing factor
vanishes. When `e = 4m` and `4 ∣ M`, the multiplier is `(cz + d)^{2m}`, and a vanishing form gives a
Mathlib cusp form of weight `2m` on `Γ₁(M)`, and on `Γ₀(M)` when `χ` is trivial on `Γ₀(M)`.
Lane RC8's cusp forms of weight `3/2` (`IsHalfIntegralWeightCuspForm 3`), the theta function and
the `Wt32` forms enter this format.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open UpperHalfPlane CongruenceSubgroup Filter Matrix.SpecialLinearGroup
open ZInQ.Manuscript.RC.PrintsAnalytic (thetaFun thetaMultiplier IsHalfIntegralWeightCuspForm)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (thetaH autDen Wt32)
open scoped MatrixGroups

/-- The automorphy denominator `cz + d`. -/
abbrev den (α : SL(2, ℤ)) (z : ℍ) : ℂ := ((α 1 0 : ℤ) : ℂ) * (z : ℂ) + ((α 1 1 : ℤ) : ℂ)

theorem den_ne_zero (α : SL(2, ℤ)) (z : ℍ) : den α z ≠ 0 := by
  have := UpperHalfPlane.denom_ne_zero
    (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) α)) z
  simpa [UpperHalfPlane.denom] using this

theorem norm_den_pos (α : SL(2, ℤ)) (z : ℍ) : 0 < ‖den α z‖ := norm_pos_iff.mpr (den_ne_zero α z)

/-- The transformation law of weight `e/2`, level `M`, character `χ`, with holomorphy. -/
structure HalfLaw (e M : ℕ) (χ : DirichletCharacter ℂ M) (f : ℍ → ℂ) : Prop where
  holo : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  law : ∀ γ ∈ Gamma0 M, ∀ z : ℍ,
    f (γ • z) = χ ((γ 1 1 : ℤ) : ZMod M) * thetaMultiplier γ z ^ e * f z

/-- Polynomial growth of weight `e/2` at every cusp. -/
def HalfGrowth (e : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ α : SL(2, ℤ), ∃ C A : ℝ, ∀ z : ℍ, A ≤ z.im → ‖f (α • z)‖ ≤ C * ‖den α z‖ ^ ((e : ℝ) / 2)

/-- Vanishing of weight `e/2` at every cusp. -/
def HalfVanish (e : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ α : SL(2, ℤ), Tendsto (fun z : ℍ => ‖f (α • z)‖ * ‖den α z‖ ^ (-(e : ℝ) / 2)) atImInfty
    (nhds 0)

/-! ## Lane RC8's forms, `θ` and `Wt32` -/

theorem halfLaw_of_hiw {N : ℕ} {ψ : DirichletCharacter ℂ N} {g : ℍ → ℂ}
    (hg : IsHalfIntegralWeightCuspForm 3 N ψ g) : HalfLaw 3 N ψ g :=
  ⟨hg.1, hg.2.1⟩

theorem halfVanish_of_hiw {N : ℕ} {ψ : DirichletCharacter ℂ N} {g : ℍ → ℂ}
    (hg : IsHalfIntegralWeightCuspForm 3 N ψ g) : HalfVanish 3 g :=
  fun α => hg.2.2 α

theorem hiw_of_half {N : ℕ} {ψ : DirichletCharacter ℂ N} {g : ℍ → ℂ}
    (hl : HalfLaw 3 N ψ g) (hv : HalfVanish 3 g) : IsHalfIntegralWeightCuspForm 3 N ψ g := by
  exact ⟨hl.holo, hl.law, fun α => hv α⟩

/-- `Γ₀(M') ≤ Γ₀(M)` for `M ∣ M'`. -/
theorem mem_Gamma0_of_dvd {M M' : ℕ} (h : M ∣ M') {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M') :
    γ ∈ Gamma0 M := by
  rw [Gamma0_mem] at hγ ⊢
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_trans (Int.natCast_dvd_natCast.mpr h) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ))

/-- `d` is a unit modulo `M` for `γ ∈ Γ₀(M)`. -/
theorem isCoprime_lower_right {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    IsCoprime (γ 1 1) (M : ℤ) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  refine ⟨γ 0 0, -(γ 0 1) * t, ?_⟩
  have h' : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := hdet
  rw [ht] at h'
  linear_combination h'

theorem isUnit_lower_right {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    IsUnit ((γ 1 1 : ℤ) : ZMod M) := by
  have h := isCoprime_lower_right hγ
  rw [← ZMod.coe_unitOfIsCoprime _ h]
  exact Units.isUnit _

/-- The character value at `d` is unchanged by raising the level. -/
theorem changeLevel_apply_lower_right {M M' : ℕ} (χ : DirichletCharacter ℂ M) (h : M ∣ M')
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M') :
    DirichletCharacter.changeLevel h χ ((γ 1 1 : ℤ) : ZMod M') = χ ((γ 1 1 : ℤ) : ZMod M) :=
  DirichletCharacter.changeLevel_eq_cast_of_dvd' χ h (isCoprime_lower_right hγ)

theorem one_apply_lower_right {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    (1 : DirichletCharacter ℂ M) ((γ 1 1 : ℤ) : ZMod M) = 1 :=
  MulChar.one_apply (isUnit_lower_right hγ)

/-- `θ` has weight `1/2`, level `4`, trivial character. -/
theorem halfLaw_theta : HalfLaw 1 4 1 thetaFun := by
  refine ⟨?_, fun γ hγ z => ?_⟩
  · intro z hz
    have hz' : 0 < z.im := hz
    have hd : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (2 * w)) z := by
      have h2 : 0 < (2 * z).im := by simpa using mul_pos two_pos hz'
      exact (differentiableAt_jacobiTheta h2).comp z ((differentiableAt_id.const_mul 2))
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds hz'] with w hw
    have hw' : 0 < w.im := hw
    simp only [Function.comp, thetaFun]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw']
  · rw [one_apply_lower_right hγ, one_mul, pow_one, thetaFun_smul]

theorem halfGrowth_theta : HalfGrowth 1 thetaFun := by
  intro α
  obtain ⟨C, A, h⟩ := ZInQ.Contrib.OneProof.Ms7Mx.R2.Cusp.thetaGrowth thetaLaw α
  refine ⟨C, A, fun z hz => ?_⟩
  rw [show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num]
  exact h z hz

/-- A `Wt32` form has weight `3/2`. -/
theorem halfLaw_wt32 {M : ℕ} {χ : DirichletCharacter ℂ (4 * M)} (f : Wt32 M χ) :
    HalfLaw 3 (4 * M) χ f.toFun :=
  ⟨UpperHalfPlane.mdifferentiable_iff.mp f.holo,
    fun _ hγ z => Wt32.transform_thetaMultiplier f hγ z⟩

theorem halfGrowth_wt32 {M : ℕ} {χ : DirichletCharacter ℂ (4 * M)} (f : Wt32 M χ) :
    HalfGrowth 3 f.toFun := by
  intro α
  obtain ⟨C, A, h⟩ := f.cusp α
  refine ⟨C, A, fun z hz => ?_⟩
  rw [show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num]
  exact h z hz

/-! ## Products, powers and level change -/

theorem HalfLaw.mul {e₁ e₂ M : ℕ} {χ₁ χ₂ : DirichletCharacter ℂ M} {f₁ f₂ : ℍ → ℂ}
    (h₁ : HalfLaw e₁ M χ₁ f₁) (h₂ : HalfLaw e₂ M χ₂ f₂) :
    HalfLaw (e₁ + e₂) M (χ₁ * χ₂) (f₁ * f₂) := by
  refine ⟨?_, fun γ hγ z => ?_⟩
  · exact h₁.holo.mul h₂.holo
  · simp only [Pi.mul_apply, h₁.law γ hγ z, h₂.law γ hγ z, MulChar.coeToFun_mul, pow_add]
    ring

theorem HalfLaw.of_char_eq {e M : ℕ} {χ χ' : DirichletCharacter ℂ M} {f : ℍ → ℂ}
    (h : HalfLaw e M χ f) (hχ : χ = χ') : HalfLaw e M χ' f := by
  subst hχ
  exact h

theorem HalfLaw.of_weight_eq {e e' M : ℕ} {χ : DirichletCharacter ℂ M} {f : ℍ → ℂ}
    (h : HalfLaw e M χ f) (he : e = e') : HalfLaw e' M χ f := by
  subst he
  exact h

theorem HalfVanish.of_weight_eq {e e' : ℕ} {f : ℍ → ℂ} (h : HalfVanish e f) (he : e = e') :
    HalfVanish e' f := by
  subst he
  exact h

theorem HalfLaw.changeLevel {e M M' : ℕ} {χ : DirichletCharacter ℂ M} {f : ℍ → ℂ}
    (h : HalfLaw e M χ f) (hM : M ∣ M') : HalfLaw e M' (DirichletCharacter.changeLevel hM χ) f := by
  refine ⟨h.holo, fun γ hγ z => ?_⟩
  rw [changeLevel_apply_lower_right χ hM hγ]
  exact h.law γ (mem_Gamma0_of_dvd hM hγ) z

theorem HalfGrowth.mul {e₁ e₂ : ℕ} {f₁ f₂ : ℍ → ℂ} (h₁ : HalfGrowth e₁ f₁)
    (h₂ : HalfGrowth e₂ f₂) : HalfGrowth (e₁ + e₂) (f₁ * f₂) := by
  intro α
  obtain ⟨C₁, A₁, hb₁⟩ := h₁ α
  obtain ⟨C₂, A₂, hb₂⟩ := h₂ α
  refine ⟨C₁ * C₂, max A₁ A₂, fun z hz => ?_⟩
  have hz₁ : A₁ ≤ z.im := le_trans (le_max_left _ _) hz
  have hz₂ : A₂ ≤ z.im := le_trans (le_max_right _ _) hz
  have hp := norm_den_pos α z
  rw [Pi.mul_apply, norm_mul]
  calc ‖f₁ (α • z)‖ * ‖f₂ (α • z)‖
      ≤ (C₁ * ‖den α z‖ ^ ((e₁ : ℝ) / 2)) * (C₂ * ‖den α z‖ ^ ((e₂ : ℝ) / 2)) :=
        mul_le_mul (hb₁ z hz₁) (hb₂ z hz₂) (norm_nonneg _)
          (le_trans (norm_nonneg _) (hb₁ z hz₁))
    _ = C₁ * C₂ * ‖den α z‖ ^ (((e₁ + e₂ : ℕ) : ℝ) / 2) := by
        rw [show (((e₁ + e₂ : ℕ) : ℝ) / 2) = (e₁ : ℝ) / 2 + (e₂ : ℝ) / 2 by push_cast; ring,
          Real.rpow_add hp]
        ring

theorem HalfVanish.mul_growth {e₁ e₂ : ℕ} {f₁ f₂ : ℍ → ℂ} (h₁ : HalfVanish e₁ f₁)
    (h₂ : HalfGrowth e₂ f₂) : HalfVanish (e₁ + e₂) (f₁ * f₂) := by
  intro α
  obtain ⟨C, A, hb⟩ := h₂ α
  have hbd : IsBoundedUnder (· ≤ ·) atImInfty
      (norm ∘ fun z : ℍ => ‖f₂ (α • z)‖ * ‖den α z‖ ^ (-(e₂ : ℝ) / 2)) := by
    refine ⟨C, ?_⟩
    rw [eventually_map]
    filter_upwards [(UpperHalfPlane.atImInfty_mem _).mpr ⟨A, fun z hz => hz⟩] with z hz
    have hp := norm_den_pos α z
    rw [Function.comp_apply, Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    calc ‖f₂ (α • z)‖ * ‖den α z‖ ^ (-(e₂ : ℝ) / 2)
        ≤ (C * ‖den α z‖ ^ ((e₂ : ℝ) / 2)) * ‖den α z‖ ^ (-(e₂ : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (hb z hz) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C := by
          rw [mul_assoc, ← Real.rpow_add hp, show (e₂ : ℝ) / 2 + -(e₂ : ℝ) / 2 = 0 by ring,
            Real.rpow_zero, mul_one]
  have hlim := (h₁ α).zero_mul_isBoundedUnder_le hbd
  refine hlim.congr' (Eventually.of_forall fun z => ?_)
  have hp := norm_den_pos α z
  simp only [Pi.mul_apply, norm_mul]
  rw [show (-((e₁ + e₂ : ℕ) : ℝ) / 2) = -(e₁ : ℝ) / 2 + -(e₂ : ℝ) / 2 by push_cast; ring,
    Real.rpow_add hp]
  ring

/-- A vanishing form of weight `e/2 ≥ 1/2` is bounded at every cusp with weight `e/2`. -/
theorem HalfVanish.growth {e : ℕ} {f : ℍ → ℂ} (h : HalfVanish e f) : HalfGrowth e f := by
  intro α
  have hev := (h α).eventually (ge_mem_nhds one_pos)
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hev
  refine ⟨1, A, fun z hz => ?_⟩
  have hp := norm_den_pos α z
  have h1 := hA z hz
  have hpow : 0 < ‖den α z‖ ^ ((e : ℝ) / 2) := Real.rpow_pos_of_pos hp _
  have : ‖f (α • z)‖ = ‖f (α • z)‖ * ‖den α z‖ ^ (-(e : ℝ) / 2) * ‖den α z‖ ^ ((e : ℝ) / 2) := by
    rw [mul_assoc, ← Real.rpow_add hp, show -(e : ℝ) / 2 + (e : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, mul_one]
  rw [this, one_mul]
  exact mul_le_of_le_one_left hpow.le h1

/-! ## Integral weight -/

/-- For `e = 4m` and `4 ∣ M` the multiplier is `(cz + d)^{2m}`. -/
theorem HalfLaw.law_int {m M : ℕ} {χ : DirichletCharacter ℂ M} {f : ℍ → ℂ}
    (h : HalfLaw (4 * m) M χ f) (h4 : 4 ∣ M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (z : ℍ) :
    f (γ • z) = χ ((γ 1 1 : ℤ) : ZMod M) * den γ z ^ (2 * m) * f z := by
  have hγ4 : γ ∈ Gamma0 4 := mem_Gamma0_of_dvd h4 hγ
  rw [h.law γ hγ z, pow_mul, thetaMultiplier_pow_four hγ4 z, ← pow_mul]

/-- **A vanishing form of weight `2m` on `Γ₁(M)`.** -/
def HalfLaw.toCuspFormGamma1 {m M : ℕ} {χ : DirichletCharacter ℂ M} {f : ℍ → ℂ}
    (h : HalfLaw (4 * m) M χ f) (h4 : 4 ∣ M) (hv : HalfVanish (4 * m) f) :
    CuspForm ((Gamma1 M).map (mapGL ℝ)) ((2 * m : ℕ) : ℤ) :=
  cuspFormOfSL _ f
    (fun γ hγ z => by
      have hγ0 : γ ∈ Gamma0 M := Gamma1_in_Gamma0 M hγ
      rw [h.law_int h4 hγ0 z]
      have hd : ((γ 1 1 : ℤ) : ZMod M) = 1 := ((Gamma1_mem M γ).mp hγ).2.1
      rw [hd, map_one, one_mul, zpow_natCast])
    h.holo
    (fun α => by
      rw [show (-((((2 * m : ℕ) : ℤ)) : ℝ)) = -((4 * m : ℕ) : ℝ) / 2 by push_cast; ring]
      exact hv α)

@[simp] theorem HalfLaw.coe_toCuspFormGamma1 {m M : ℕ} {χ : DirichletCharacter ℂ M}
    {f : ℍ → ℂ} (h : HalfLaw (4 * m) M χ f) (h4 : 4 ∣ M) (hv : HalfVanish (4 * m) f) :
    ⇑(h.toCuspFormGamma1 h4 hv) = f := rfl

/-- **A vanishing form of weight `2m` on `Γ₀(M)` with trivial character.** -/
def HalfLaw.toCuspFormGamma0 {m M : ℕ} {f : ℍ → ℂ}
    (h : HalfLaw (4 * m) M 1 f) (h4 : 4 ∣ M) (hv : HalfVanish (4 * m) f) :
    CuspForm ((Gamma0 M).map (mapGL ℝ)) ((2 * m : ℕ) : ℤ) :=
  cuspFormOfSL _ f
    (fun γ hγ z => by
      rw [h.law_int h4 hγ z, one_apply_lower_right hγ, one_mul, zpow_natCast])
    h.holo
    (fun α => by
      rw [show (-((((2 * m : ℕ) : ℤ)) : ℝ)) = -((4 * m : ℕ) : ℝ) / 2 by push_cast; ring]
      exact hv α)

@[simp] theorem HalfLaw.coe_toCuspFormGamma0 {m M : ℕ} {f : ℍ → ℂ}
    (h : HalfLaw (4 * m) M 1 f) (h4 : 4 ∣ M) (hv : HalfVanish (4 * m) f) :
    ⇑(h.toCuspFormGamma0 h4 hv) = f := rfl

end ZInQ.Manuscript.RC.AppE.IW
