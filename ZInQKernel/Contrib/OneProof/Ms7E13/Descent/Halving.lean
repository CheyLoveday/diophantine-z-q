import Mathlib

/-!
# Lane E13: the halving criterion on a curve with full rational two-torsion

For a Weierstrass curve over `ℚ` of the split form `y² = (x − e₁)(x − e₂)(x − e₃)` this file
proves, from the group law of Mathlib's affine points, the half of the classical halving
criterion that the torsion bound needs:

* `IsSplit` (definition): the coefficients of `W` are those of `(x − e₁)(x − e₂)(x − e₃)`;
* `x_two_smul_sub` (PROVED): if `Q = (x₀, y₀)` with `y₀ ≠ 0`, then
  `x(2Q) − e₁ = (((x₀ − e₁)² − (e₁ − e₂)(e₁ − e₃)) / (2y₀))²` (the duplication formula);
* `sub_isSquare_of_add_self` (PROVED): if `P = Q + Q` is affine, then `x(P) − eᵢ` is a square
  in `ℚ` for each `i`;
* `two_torsion_root` (PROVED): an affine point `P` with `P + P = 0` has `y(P) = 0` and `x(P)` a
  root of the cubic.

Kinds: definitions and PROVED. No printed input.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E13.Descent

open WeierstrassCurve WeierstrassCurve.Affine

/-- **Split form.** The Weierstrass curve `W` over `ℚ` is `y² = (x − e₁)(x − e₂)(x − e₃)`.
Kind: definition. -/
structure IsSplit (W : WeierstrassCurve ℚ) (e₁ e₂ e₃ : ℚ) : Prop where
  a₁ : W.a₁ = 0
  a₃ : W.a₃ = 0
  a₂ : W.a₂ = -(e₁ + e₂ + e₃)
  a₄ : W.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃
  a₆ : W.a₆ = -(e₁ * e₂ * e₃)

namespace IsSplit

variable {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ}

/-- Exchange of the first two roots. Kind: PROVED. -/
theorem swap₁₂ (hW : IsSplit W e₁ e₂ e₃) : IsSplit W e₂ e₁ e₃ where
  a₁ := hW.a₁
  a₃ := hW.a₃
  a₂ := by rw [hW.a₂]; ring
  a₄ := by rw [hW.a₄]; ring
  a₆ := by rw [hW.a₆]; ring

/-- Exchange of the first and third roots. Kind: PROVED. -/
theorem swap₁₃ (hW : IsSplit W e₁ e₂ e₃) : IsSplit W e₃ e₂ e₁ where
  a₁ := hW.a₁
  a₃ := hW.a₃
  a₂ := by rw [hW.a₂]; ring
  a₄ := by rw [hW.a₄]; ring
  a₆ := by rw [hW.a₆]; ring

/-- The affine equation in split form. Kind: PROVED. -/
theorem equation_iff (hW : IsSplit W e₁ e₂ e₃) (x y : ℚ) :
    W.toAffine.Equation x y ↔ y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [Affine.equation_iff]
  have h1 : W.toAffine.a₁ = 0 := hW.a₁
  have h3 : W.toAffine.a₃ = 0 := hW.a₃
  have h2 : W.toAffine.a₂ = -(e₁ + e₂ + e₃) := hW.a₂
  have h4 : W.toAffine.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := hW.a₄
  have h6 : W.toAffine.a₆ = -(e₁ * e₂ * e₃) := hW.a₆
  rw [h1, h2, h3, h4, h6]
  constructor <;> intro h <;> linear_combination h

/-- In split form, `negY x y = −y`. Kind: PROVED. -/
theorem negY_eq (hW : IsSplit W e₁ e₂ e₃) (x y : ℚ) : W.toAffine.negY x y = -y := by
  have h1 : W.toAffine.a₁ = 0 := hW.a₁
  have h3 : W.toAffine.a₃ = 0 := hW.a₃
  rw [Affine.negY, h1, h3]
  ring

end IsSplit

variable {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ}

/-- **The duplication formula, relative to a root.** For an affine point `(x₀, y₀)` with
`y₀ ≠ negY x₀ y₀` (that is `y₀ ≠ 0`), the `X`-coordinate of its double satisfies
`x(2Q) − e₁ = (((x₀ − e₁)² − (e₁ − e₂)(e₁ − e₃)) / (2y₀))²`. Kind: PROVED. -/
theorem x_two_smul_sub (hW : IsSplit W e₁ e₂ e₃) {x₀ y₀ : ℚ} (he : W.toAffine.Equation x₀ y₀)
    (hy : y₀ ≠ W.toAffine.negY x₀ y₀) :
    W.toAffine.addX x₀ x₀ (W.toAffine.slope x₀ x₀ y₀ y₀) - e₁ =
      (((x₀ - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y₀)) ^ 2 := by
  have heq := (hW.equation_iff x₀ y₀).mp he
  have hn : W.toAffine.negY x₀ y₀ = -y₀ := hW.negY_eq x₀ y₀
  have hy0 : y₀ ≠ 0 := by
    intro h0
    apply hy
    rw [hn, h0, neg_zero]
  have h2y : (2 : ℚ) * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy0
  have h1 : W.toAffine.a₁ = 0 := hW.a₁
  have h2 : W.toAffine.a₂ = -(e₁ + e₂ + e₃) := hW.a₂
  have h4 : W.toAffine.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := hW.a₄
  rw [Affine.slope_of_Y_ne rfl hy, Affine.addX, hn, h1, h2, h4]
  have hden : y₀ - -y₀ = 2 * y₀ := by ring
  rw [hden]
  field_simp
  linear_combination (-4 * (2 * x₀ - (e₁ + e₂ + e₃) + e₁)) * heq

/-- **The halving criterion, necessary half.** If an affine point `P = (x, y)` is the double
`Q + Q` of a rational point, then `x − e₁` is a square in `ℚ`. Kind: PROVED. -/
theorem sub_isSquare_of_add_self₁ (hW : IsSplit W e₁ e₂ e₃) (Q : W.toAffine.Point) {x y : ℚ}
    {h : W.toAffine.Nonsingular x y} (hQ : Q + Q = .some x y h) : IsSquare (x - e₁) := by
  rcases Q with _ | ⟨x₀, y₀, h₀⟩
  · exact absurd hQ.symm (Affine.Point.some_ne_zero h)
  · by_cases hy : y₀ = W.toAffine.negY x₀ y₀
    · rw [Affine.Point.add_self_of_Y_eq hy] at hQ
      exact absurd hQ.symm (Affine.Point.some_ne_zero h)
    · rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.some.injEq] at hQ
      rw [← hQ.1, x_two_smul_sub hW h₀.1 hy]
      exact IsSquare.sq _

/-- **The halving criterion, necessary half, at every root.** If `P = (x, y) = Q + Q`, then each
of `x − e₁`, `x − e₂`, `x − e₃` is a square in `ℚ`. Kind: PROVED. -/
theorem sub_isSquare_of_add_self (hW : IsSplit W e₁ e₂ e₃) (Q : W.toAffine.Point) {x y : ℚ}
    {h : W.toAffine.Nonsingular x y} (hQ : Q + Q = .some x y h) :
    IsSquare (x - e₁) ∧ IsSquare (x - e₂) ∧ IsSquare (x - e₃) :=
  ⟨sub_isSquare_of_add_self₁ hW Q hQ, sub_isSquare_of_add_self₁ hW.swap₁₂ Q hQ,
    sub_isSquare_of_add_self₁ hW.swap₁₃ Q hQ⟩

/-- **Rational two-torsion.** An affine point `P = (x, y)` with `P + P = 0` has `y = 0` and `x`
a root of `(x − e₁)(x − e₂)(x − e₃)`. Kind: PROVED. -/
theorem two_torsion_root (hW : IsSplit W e₁ e₂ e₃) {x y : ℚ} {h : W.toAffine.Nonsingular x y}
    (hP : (Affine.Point.some x y h : W.toAffine.Point) + .some x y h = 0) :
    y = 0 ∧ (x - e₁) * (x - e₂) * (x - e₃) = 0 := by
  have hy : y = W.toAffine.negY x y := by
    by_contra hne
    rw [Affine.Point.add_self_of_Y_ne hne] at hP
    exact Affine.Point.some_ne_zero _ hP
  rw [hW.negY_eq] at hy
  have hy0 : y = 0 := by linarith
  have heq := (hW.equation_iff x y).mp h.1
  refine ⟨hy0, ?_⟩
  rw [← heq, hy0]
  ring

end ZInQ.Contrib.OneProof.Ms7E13.Descent
