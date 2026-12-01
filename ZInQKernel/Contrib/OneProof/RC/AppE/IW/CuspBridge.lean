import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# From cusp conditions over `SL₂(ℤ)` to Mathlib cusp forms

A classical cusp form of integral weight `k` on a subgroup `Γ ≤ SL₂(ℤ)` is often given by three
conditions on a function `F : ℍ → ℂ`:
* `F` is holomorphic;
* `F (γ • z) = (c z + d)^k F z` for `γ = (a b; c d) ∈ Γ`;
* `F` vanishes at every cusp: `‖F (α • z)‖ · ‖c z + d‖^{-k} → 0` as `Im z → ∞`, for every
  `α = (a b; c d) ∈ SL₂(ℤ)` (`VanishesAtCuspsSL`).

`cuspFormOfSL` builds the Mathlib `CuspForm (Γ.map (mapGL ℝ)) k` from these data, and
`vanishesAtCuspsSL_of_cuspForm` recovers the cusp condition from a Mathlib cusp form when `Γ` has
finite index in `SL₂(ℤ)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open UpperHalfPlane Matrix.SpecialLinearGroup Filter ModularForm
open scoped MatrixGroups ModularForm

/-- **Vanishing at every cusp, over `SL₂(ℤ)`**, for a function of integral weight `k`. -/
def VanishesAtCuspsSL (k : ℤ) (F : ℍ → ℂ) : Prop :=
  ∀ α : SL(2, ℤ), Tendsto
    (fun z : ℍ => ‖F (α • z)‖ * ‖((α 1 0 : ℤ) : ℂ) * (z : ℂ) + ((α 1 1 : ℤ) : ℂ)‖ ^ (-(k : ℝ)))
    atImInfty (nhds 0)

/-- The integral-weight slash by `α ∈ SL₂(ℤ)`, written out. -/
theorem slash_SL_apply (k : ℤ) (F : ℍ → ℂ) (α : SL(2, ℤ)) (z : ℍ) :
    (F ∣[k] α) z = F (α • z) * (((α 1 0 : ℤ) : ℂ) * (z : ℂ) + ((α 1 1 : ℤ) : ℂ)) ^ (-k) := by
  rw [SL_slash_apply]
  congr 2

/-- The norm of the slash by `α ∈ SL₂(ℤ)`. -/
theorem norm_slash_SL (k : ℤ) (F : ℍ → ℂ) (α : SL(2, ℤ)) (z : ℍ) :
    ‖(F ∣[k] α) z‖ =
      ‖F (α • z)‖ * ‖((α 1 0 : ℤ) : ℂ) * (z : ℂ) + ((α 1 1 : ℤ) : ℂ)‖ ^ (-(k : ℝ)) := by
  rw [slash_SL_apply, norm_mul, norm_zpow]
  congr 1
  rw [← Real.rpow_intCast]
  push_cast
  rfl

theorem isZeroAtImInfty_slash_of_vanishes {k : ℤ} {F : ℍ → ℂ} (hF : VanishesAtCuspsSL k F)
    (α : SL(2, ℤ)) : IsZeroAtImInfty (F ∣[k] α) := by
  change Tendsto _ atImInfty (nhds 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_slash_SL] using hF α

theorem vanishes_of_isZeroAtImInfty_slash {k : ℤ} {F : ℍ → ℂ}
    (hF : ∀ α : SL(2, ℤ), IsZeroAtImInfty (F ∣[k] α)) : VanishesAtCuspsSL k F := by
  intro α
  have h := hF α
  change Tendsto _ atImInfty (nhds 0) at h
  rw [tendsto_zero_iff_norm_tendsto_zero] at h
  simpa only [norm_slash_SL] using h

variable {Γ : Subgroup SL(2, ℤ)}

/-- **Mathlib cusp form from the classical data.** -/
def cuspFormOfSL (k : ℤ) (F : ℍ → ℂ)
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ,
      F (γ • z) = (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ k * F z)
    (hhol : DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hcusp : VanishesAtCuspsSL k F) : CuspForm (Γ.map (mapGL ℝ)) k where
  toFun := F
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    have h : F ∣[k] γ = F := by
      funext z
      rw [slash_SL_apply, hinv γ hγ z]
      have hne : (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ≠ 0 := by
        have := UpperHalfPlane.denom_ne_zero
          (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) z
        simpa [UpperHalfPlane.denom] using this
      rw [mul_comm, ← mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, one_mul]
    rw [SL_slash] at h
    exact h
  holo' := UpperHalfPlane.mdifferentiable_iff.mpr hhol
  zero_at_cusps' := by
    intro c hc
    have hc' : IsCusp c (mapGL ℝ).range := hc.mono (Subgroup.map_le_range _ _)
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    exact isZeroAtImInfty_slash_of_vanishes hcusp γ

@[simp] theorem coe_cuspFormOfSL (k : ℤ) (F : ℍ → ℂ) (hinv) (hhol) (hcusp) :
    ⇑(cuspFormOfSL (Γ := Γ) k F hinv hhol hcusp) = F := rfl

/-- **The cusp condition of a Mathlib cusp form**, for `Γ` of finite index in `SL₂(ℤ)`. -/
theorem vanishesAtCuspsSL_of_cuspForm [Γ.FiniteIndex] {k : ℤ} (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    VanishesAtCuspsSL k f := by
  refine vanishes_of_isZeroAtImInfty_slash fun α => ?_
  have hc : IsCusp (mapGL ℝ α • OnePoint.infty) (Γ.map (mapGL ℝ)) := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
    exact ⟨α, rfl⟩
  have h := f.zero_at_cusps' hc
  rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))] at h
  exact h α rfl

/-- The holomorphy of a Mathlib cusp form, in the classical form. -/
theorem differentiableOn_of_cuspForm {k : ℤ} (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    DifferentiableOn ℂ ((f : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
  UpperHalfPlane.mdifferentiable_iff.mp f.holo'

/-- The transformation law of a Mathlib cusp form, in the classical form. -/
theorem cuspForm_apply_smul {k : ℤ} (f : CuspForm (Γ.map (mapGL ℝ)) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) (z : ℍ) :
    f (γ • z) = (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ k * f z := by
  have h : (f : ℍ → ℂ) ∣[k] γ = f := by
    rw [SL_slash]
    exact f.slash_action_eq' _ ⟨γ, hγ, rfl⟩
  have hz := congrFun h z
  rw [slash_SL_apply] at hz
  have hne : (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero
      (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) z
    simpa [UpperHalfPlane.denom] using this
  rw [← hz, mul_left_comm, ← zpow_add₀ hne, add_neg_cancel, zpow_zero, mul_one]

end ZInQ.Manuscript.RC.AppE.IW
