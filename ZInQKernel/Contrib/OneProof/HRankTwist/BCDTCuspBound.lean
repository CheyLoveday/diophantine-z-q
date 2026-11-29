import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# Cusp forms from the printed growth bound

Reference:
Breuil–Conrad–Diamond–Taylor, J. Amer. Math. Soc. 14 (2001), 843–939, Introduction
(definition of cusp forms; p. 1 of the authors' January 2001 revision).
There a cusp form of weight `k` for `Γ₁(N)` is a function `f` on the upper half-plane `ℍ` that
is holomorphic on `ℍ`, invariant under `Γ₁(N)` in weight `k`, and such that `|f(z)|² (Im z)^k`
is bounded on `ℍ`.

The structure `CuspForm Γ k` asks instead for the cusp condition `OnePoint.IsZeroAt` at every
cusp of `Γ`. We show that for `0 < k` the printed bound implies `OnePoint.IsZeroAt` at every
point of `OnePoint ℝ`. Hence a holomorphic function that is invariant in weight `k` under a
subgroup `Γ` of `GL(2, ℝ)` and satisfies the printed bound is an element of `CuspForm Γ k`.

## Main results

* `ZInQ.BCDTCuspBound.isZeroAt_of_bounded`: if `0 < k` and `‖f z‖ ^ 2 * (im z) ^ k ≤ C` for
  all `z`, then `c.IsZeroAt f k` for every `c : OnePoint ℝ`.
* `ZInQ.BCDTCuspBound.cuspFormOfPrinted`: the cusp form with underlying function `f`.
* `ZInQ.BCDTCuspBound.cuspForm_of_printed`: there is `F : CuspForm Γ k` with `⇑F = f`.

## Proof

For `g ∈ GL(2, ℝ)`, `‖(f ∣[k] g) τ‖ ^ 2 * (im τ) ^ k` equals
`|det g| ^ (k - 2) * ‖f (g • τ)‖ ^ 2 * (im (g • τ)) ^ k`, hence is at most
`|det g| ^ (k - 2) * C`. So `‖(f ∣[k] g) τ‖ ≤ √(|det g| ^ (k - 2) * C * (im τ) ^ (-k))`,
and the right side tends to `0` as `im τ → ∞` because `0 < k`. No Fourier expansion is used.
-/

set_option autoImplicit false

open UpperHalfPlane Filter Topology
open scoped ModularForm Manifold

namespace ZInQ.BCDTCuspBound

/-- The Petersson integrand of `F` against itself has norm `‖F τ‖ ^ 2 * (im τ) ^ k`. -/
theorem norm_petersson_self (k : ℤ) (F : ℍ → ℂ) (τ : ℍ) :
    ‖petersson k F F τ‖ = ‖F τ‖ ^ 2 * τ.im ^ k := by
  rw [petersson, norm_mul, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg τ.im_pos.le, ← sq]

/-- Slash operators preserve the printed bound up to a factor: if `‖f z‖ ^ 2 * (im z) ^ k ≤ C`
for all `z`, then `‖(f ∣[k] g) τ‖ ^ 2 * (im τ) ^ k ≤ |det g| ^ (k - 2) * C` for every
`g ∈ GL(2, ℝ)` and every `τ`. -/
theorem norm_sq_slash_mul_im_zpow_le {k : ℤ} (f : ℍ → ℂ) (C : ℝ)
    (hC : ∀ z : ℍ, ‖f z‖ ^ 2 * z.im ^ k ≤ C) (g : GL (Fin 2) ℝ) (τ : ℍ) :
    ‖(f ∣[k] g) τ‖ ^ 2 * τ.im ^ k ≤ |(g.det : ℝ)| ^ (k - 2) * C := by
  rw [← norm_petersson_self k (f ∣[k] g) τ, petersson_slash, norm_mul, norm_σ,
    norm_petersson_self, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  exact mul_le_mul_of_nonneg_left (hC _) (zpow_nonneg (abs_nonneg _) _)

/-- If `0 < k` and `‖F τ‖ ^ 2 * (im τ) ^ k ≤ D` for all `τ ∈ ℍ`, then `F` tends to `0` as
`im τ → ∞`. -/
theorem isZeroAtImInfty_of_norm_sq_mul_im_zpow_le {k : ℤ} (hk : 0 < k) (F : ℍ → ℂ) (D : ℝ)
    (hD : ∀ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ k ≤ D) : IsZeroAtImInfty F := by
  have him : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := tendsto_comap
  have h0 : Tendsto (fun τ : ℍ => √(D * τ.im ^ (-k))) atImInfty (𝓝 0) := by
    have h := (((tendsto_zpow_atTop_zero (neg_lt_zero.mpr hk)).comp him).const_mul D).sqrt
    rwa [mul_zero, Real.sqrt_zero] at h
  refine squeeze_zero_norm (fun τ => ?_) h0
  have h1 : ‖F τ‖ ^ 2 ≤ D * τ.im ^ (-k) := by
    rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (zpow_pos τ.im_pos k)]
    exact hD τ
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

/-- The printed growth bound gives the cusp condition. Reference:
Breuil–Conrad–Diamond–Taylor, J. Amer. Math. Soc. 14 (2001), 843–939, Introduction
(definition of cusp forms; p. 1 of the authors' January 2001 revision).
If `0 < k` and `‖f z‖ ^ 2 * (im z) ^ k ≤ C` for all `z ∈ ℍ`, then `f` is zero at every
`c : OnePoint ℝ` in weight `k`. -/
theorem isZeroAt_of_bounded {k : ℤ} (hk : 0 < k) (f : ℍ → ℂ) (C : ℝ)
    (hC : ∀ z : ℍ, ‖f z‖ ^ 2 * z.im ^ k ≤ C) (c : OnePoint ℝ) : c.IsZeroAt f k := by
  intro g _
  exact isZeroAtImInfty_of_norm_sq_mul_im_zpow_le hk _ _ (norm_sq_slash_mul_im_zpow_le f C hC g)

/-- The cusp form given by the printed definition. Reference:
Breuil–Conrad–Diamond–Taylor, J. Amer. Math. Soc. 14 (2001), 843–939, Introduction
(definition of cusp forms; p. 1 of the authors' January 2001 revision).
The data are `0 < k` and a function `f` that is holomorphic on `ℍ`, invariant under `Γ` in
weight `k`, and satisfies `‖f z‖ ^ 2 * (im z) ^ k ≤ C` for all `z`. The underlying function is
`f`, and the cusp condition holds at every point of `OnePoint ℝ`. -/
def cuspFormOfPrinted {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hk : 0 < k) (f : ℍ → ℂ)
    (hf : MDiff f) (hΓ : ∀ γ ∈ Γ, f ∣[k] γ = f) (C : ℝ)
    (hC : ∀ z : ℍ, ‖f z‖ ^ 2 * z.im ^ k ≤ C) : CuspForm Γ k where
  toFun := f
  slash_action_eq' := hΓ
  holo' := hf
  zero_at_cusps' {c} _ := isZeroAt_of_bounded hk f C hC c

/-- The underlying function of `cuspFormOfPrinted` is `f`. -/
@[simp]
theorem coe_cuspFormOfPrinted {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hk : 0 < k) (f : ℍ → ℂ)
    (hf : MDiff f) (hΓ : ∀ γ ∈ Γ, f ∣[k] γ = f) (C : ℝ)
    (hC : ∀ z : ℍ, ‖f z‖ ^ 2 * z.im ^ k ≤ C) : ⇑(cuspFormOfPrinted hk f hf hΓ C hC) = f :=
  rfl

/-- A function satisfying the printed definition of a cusp form is a cusp form. Reference:
Breuil–Conrad–Diamond–Taylor, J. Amer. Math. Soc. 14 (2001), 843–939, Introduction
(definition of cusp forms; p. 1 of the authors' January 2001 revision).
For a subgroup `Γ` of `GL(2, ℝ)` and `0 < k`, a function `f` that is holomorphic on `ℍ`,
invariant under `Γ` in weight `k`, and satisfies `‖f z‖ ^ 2 * (im z) ^ k ≤ C` for all `z` is
the underlying function of an element of `CuspForm Γ k`. -/
theorem cuspForm_of_printed {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hk : 0 < k) (f : ℍ → ℂ)
    (hf : MDiff f) (hΓ : ∀ γ ∈ Γ, f ∣[k] γ = f) (C : ℝ)
    (hC : ∀ z : ℍ, ‖f z‖ ^ 2 * z.im ^ k ≤ C) : ∃ F : CuspForm Γ k, ⇑F = f :=
  ⟨cuspFormOfPrinted hk f hf hΓ C hC, coe_cuspFormOfPrinted hk f hf hΓ C hC⟩

end ZInQ.BCDTCuspBound
