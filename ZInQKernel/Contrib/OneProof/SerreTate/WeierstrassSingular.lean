import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Weierstrass cubics: nonsingular iff the discriminant is nonzero

This file proves the classical fact that a Weierstrass cubic over a field is nonsingular if and
only if its discriminant is nonzero, in every characteristic (including `2` and `3`).

Mathlib already provides one direction: if `W.Δ ≠ 0` then every point on the affine curve is
nonsingular (`WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero`), and the point at
infinity is always nonsingular (`WeierstrassCurve.Projective.nonsingular_zero`). Here we prove the
converse over an algebraically closed field: if `W.Δ = 0` then the affine curve has a singular
point. The proof splits on whether `2 = 0`:

* if `2 ≠ 0`, completing the square turns the curve into `η ^ 2 = f x` with `f` a cubic whose
  discriminant is `16 * W.Δ`, and a repeated root of `f` gives the singular point;
* if `2 = 0`, the singular point is written down directly from the coefficients.

The results are used to identify good reduction of a Weierstrass model with a unit discriminant:
over a local ring, the reduction of an integral Weierstrass equation is a nonsingular cubic
(over an algebraic closure of the residue field) if and only if its discriminant is a unit.
-/

set_option autoImplicit false

namespace ZInQ.SerreTate

open Polynomial WeierstrassCurve

section Aux

variable {k : Type*} [Field k]

/-- Discriminant of a cubic `4 X ^ 3 + B₂ X ^ 2 + 2 B₄ X + B₆` with roots `r, s, t`, written in
the normalisation of the Weierstrass discriminant. Auxiliary to
`weierstrass_exists_singular_of_Δ_eq_zero`. -/
theorem weierstrass_cubic_disc_eq {B₂ B₄ B₆ r s t : k} (h₂ : B₂ = -4 * (r + s + t))
    (h₄ : B₄ = 2 * (r * s + r * t + s * t)) (h₆ : B₆ = -4 * r * s * t) :
    -B₂ ^ 2 * (B₂ * B₆ - B₄ ^ 2) - 32 * B₄ ^ 3 - 108 * B₆ ^ 2 + 36 * B₂ * B₄ * B₆ =
      64 * ((r - s) * (r - t) * (s - t)) ^ 2 := by
  subst h₂ h₄ h₆
  ring

/-- The characteristic-two identity behind `weierstrass_exists_singular_of_Δ_eq_zero`: at the
candidate singular point, `a₁ ^ 6` times the defining equation is minus the discriminant, up to
multiples of `2`. -/
theorem weierstrass_char_two_aux {a₁ a₂ a₃ a₄ a₆ x y : k} (h2 : (2 : k) = 0)
    (hx : a₃ = a₁ * x) (hy : a₄ = a₁ * y - x ^ 2)
    (hΔ : a₁ ^ 4 * (a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ + a₂ * a₃ ^ 2 - a₄ ^ 2) + a₃ ^ 4 +
      a₁ ^ 3 * a₃ ^ 3 = 0) :
    a₁ ^ 6 * (y ^ 2 + a₁ * x * y + a₃ * y - (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)) = 0 := by
  subst hx hy
  linear_combination (-1 : k) * hΔ +
    (2 * a₁ ^ 4 * a₂ * a₆ + a₁ ^ 6 * x ^ 3 + a₁ ^ 5 * x ^ 2 * y) * h2

end Aux

variable {k : Type*} [Field k]

/-- A point of the affine Weierstrass curve with vanishing partial derivatives forces the
discriminant to vanish. This is the contrapositive of Mathlib's
`WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero`, the easy half of the classical
fact "a Weierstrass cubic is nonsingular iff its discriminant is nonzero". -/
theorem weierstrass_Δ_eq_zero_of_singular (W : WeierstrassCurve k) {x y : k}
    (he : W.toAffine.Equation x y) (hns : ¬ W.toAffine.Nonsingular x y) : W.Δ = 0 := by
  by_contra hΔ
  exact hns ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 he)

/-- Over an algebraically closed field, in every characteristic, a Weierstrass curve with zero
discriminant has a singular point on its affine part. This is the hard half of the classical fact
"a Weierstrass cubic is nonsingular iff its discriminant is nonzero", used to identify good
reduction of a Weierstrass model with a unit discriminant. -/
theorem weierstrass_exists_singular_of_Δ_eq_zero [IsAlgClosed k] (W : WeierstrassCurve k)
    (h : W.Δ = 0) : ∃ x y, W.toAffine.Equation x y ∧ ¬ W.toAffine.Nonsingular x y := by
  by_cases h2 : (2 : k) = 0
  · -- characteristic two
    have : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    have hΔ' := W.Δ_of_char_two
    rw [h] at hΔ'
    by_cases ha₁ : W.a₁ = 0
    · have ha₃ : W.a₃ = 0 := by
        have h4 : W.a₃ ^ 4 = 0 := by
          rw [ha₁] at hΔ'
          linear_combination -hΔ'
        exact pow_eq_zero_iff (by norm_num) |>.1 h4
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq W.a₄ (n := 2) (by norm_num)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) (n := 2) (by norm_num)
      have he : W.toAffine.Equation x y := by
        rw [Affine.equation_iff, ha₁, ha₃, hy]
        ring
      refine ⟨x, y, he, fun hns => ?_⟩
      rcases ((Affine.nonsingular_iff' x y).1 hns).2 with hX | hY
      · apply hX
        rw [ha₁]
        linear_combination (-3 : k) * hx + (-(2 * W.a₄ + W.a₂ * x)) * h2
      · apply hY
        rw [ha₁, ha₃]
        linear_combination y * h2
    · obtain ⟨x, hx⟩ : ∃ x, W.a₃ = W.a₁ * x := ⟨W.a₃ / W.a₁, by field_simp⟩
      obtain ⟨y, hy⟩ : ∃ y, W.a₄ = W.a₁ * y - x ^ 2 :=
        ⟨(W.a₄ + x ^ 2) / W.a₁, by field_simp; ring⟩
      have hb₈ : W.b₈ = W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ +
          W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2 := rfl
      rw [hb₈] at hΔ'
      have key := weierstrass_char_two_aux h2 hx hy hΔ'.symm
      have he : W.toAffine.Equation x y := by
        rw [Affine.equation_iff]
        have h6 : W.a₁ ^ 6 ≠ 0 := pow_ne_zero _ ha₁
        have := (mul_eq_zero.1 key).resolve_left h6
        linear_combination this
      refine ⟨x, y, he, fun hns => ?_⟩
      rcases ((Affine.nonsingular_iff' x y).1 hns).2 with hX | hY
      · apply hX
        rw [hy]
        linear_combination (-(x ^ 2 + W.a₂ * x)) * h2
      · apply hY
        rw [hx]
        linear_combination (y + W.a₁ * x) * h2
  · -- characteristic different from two: complete the square
    have h4 : (4 : k) ≠ 0 := by
      have : (4 : k) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    set B₂ := W.b₂ with hB₂
    set B₄ := W.b₄ with hB₄
    set B₆ := W.b₆ with hB₆
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
      (C 4 * X ^ 3 + C B₂ * X ^ 2 + C (2 * B₄) * X + C B₆) (by rw [degree_cubic h4]; decide)
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hr
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root
      (C 4 * X ^ 2 + C (B₂ + 4 * r) * X + C (2 * B₄ + B₂ * r + 4 * r ^ 2))
      (by rw [degree_quadratic h4]; decide)
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hs
    obtain ⟨t, ht⟩ : ∃ t, 4 * t = -(B₂ + 4 * r) - 4 * s :=
      ⟨(-(B₂ + 4 * r) - 4 * s) / 4, by field_simp⟩
    have e₂ : B₂ = -4 * (r + s + t) := by linear_combination ht
    have e₄ : B₄ = 2 * (r * s + r * t + s * t) := by
      apply mul_left_cancel₀ h2
      linear_combination hs - s * ht - r * ht
    have e₆ : B₆ = -4 * r * s * t := by
      linear_combination hr - r * hs + r * s * ht
    have hD : (r - s) * (r - t) * (s - t) = 0 := by
      have hΔ4 : 4 * W.Δ =
          -B₂ ^ 2 * (B₂ * B₆ - B₄ ^ 2) - 32 * B₄ ^ 3 - 108 * B₆ ^ 2 + 36 * B₂ * B₄ * B₆ := by
        simp only [hB₂, hB₄, hB₆, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
        ring
      rw [h, mul_zero, weierstrass_cubic_disc_eq e₂ e₄ e₆] at hΔ4
      have h64 : (64 : k) ≠ 0 := by
        have : (64 : k) = 4 * 4 * 4 := by norm_num
        rw [this]
        exact mul_ne_zero (mul_ne_zero h4 h4) h4
      have hsq : ((r - s) * (r - t) * (s - t)) ^ 2 = 0 :=
        (mul_eq_zero.1 hΔ4.symm).resolve_left h64
      exact pow_eq_zero_iff (by norm_num) |>.1 hsq
    obtain ⟨x, hx₁, hx₂⟩ : ∃ x, (x - r) * (x - s) * (x - t) = 0 ∧
        (x - s) * (x - t) + (x - r) * (x - t) + (x - r) * (x - s) = 0 := by
      rcases mul_eq_zero.1 hD with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact ⟨r, by ring, by linear_combination (r - t) * h''⟩
        · exact ⟨r, by ring, by linear_combination (r - s) * h''⟩
      · exact ⟨s, by ring, by linear_combination (s - r) * h'⟩
    have hf : 4 * x ^ 3 + B₂ * x ^ 2 + 2 * B₄ * x + B₆ = 0 := by
      rw [e₂, e₄, e₆]
      linear_combination 4 * hx₁
    have hf' : 12 * x ^ 2 + 2 * B₂ * x + 2 * B₄ = 0 := by
      rw [e₂, e₄]
      linear_combination 4 * hx₂
    simp only [hB₂, hB₄, hB₆, b₂, b₄, b₆] at hf hf'
    obtain ⟨y, hy⟩ : ∃ y, 2 * y + W.a₁ * x + W.a₃ = 0 :=
      ⟨-(W.a₁ * x + W.a₃) / 2, by field_simp; ring⟩
    have he : W.toAffine.Equation x y := by
      rw [Affine.equation_iff]
      apply mul_left_cancel₀ h4
      linear_combination (2 * y + W.a₁ * x + W.a₃) * hy - hf
    refine ⟨x, y, he, fun hns => ?_⟩
    rcases ((Affine.nonsingular_iff' x y).1 hns).2 with hX | hY
    · have h4X : 4 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) = 0 := by
        linear_combination 2 * W.a₁ * hy - hf'
      exact hX ((mul_eq_zero.1 h4X).resolve_left h4)
    · exact hY hy

/-- Over an algebraically closed field, in every characteristic: a Weierstrass curve has
nonzero discriminant if and only if every point of its affine part is nonsingular. This is the
classical fact "a Weierstrass cubic is nonsingular iff its discriminant is nonzero" (the point at
infinity is always nonsingular, see `weierstrass_Δ_ne_zero_iff_projective`). -/
theorem weierstrass_Δ_ne_zero_iff_forall_nonsingular [IsAlgClosed k] (W : WeierstrassCurve k) :
    W.Δ ≠ 0 ↔ ∀ x y, W.toAffine.Equation x y → W.toAffine.Nonsingular x y := by
  refine ⟨fun hΔ x y he => (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 he,
    fun hall hΔ => ?_⟩
  obtain ⟨x, y, he, hns⟩ := weierstrass_exists_singular_of_Δ_eq_zero W hΔ
  exact hns (hall x y he)

/-- Projective form of the classical fact "a Weierstrass cubic is nonsingular iff its
discriminant is nonzero": over an algebraically closed field, in every characteristic, `W.Δ ≠ 0`
if and only if every nonzero solution of the homogeneous Weierstrass equation is a nonsingular
point, the point at infinity included. -/
theorem weierstrass_Δ_ne_zero_iff_projective [IsAlgClosed k] (W : WeierstrassCurve k) :
    W.Δ ≠ 0 ↔
      ∀ P : Fin 3 → k, P ≠ 0 → W.toProjective.Equation P → W.toProjective.Nonsingular P := by
  constructor
  · intro hΔ P hP he
    by_cases hZ : P 2 = 0
    · rw [Projective.nonsingular_of_Z_eq_zero hZ]
      refine ⟨he, Or.inr ?_⟩
      have h0 : P 0 = 0 :=
        pow_eq_zero_iff (n := 3) (by norm_num) |>.1 ((Projective.equation_of_Z_eq_zero hZ).1 he)
      have h1 : P 1 ≠ 0 := by
        intro h1
        apply hP
        funext i
        fin_cases i <;> simp [h0, h1, hZ]
      simpa [h0] using pow_ne_zero 2 h1
    · rw [Projective.nonsingular_of_Z_ne_zero hZ]
      rw [Projective.equation_of_Z_ne_zero hZ] at he
      exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 he
  · intro hall hΔ
    obtain ⟨x, y, he, hns⟩ := weierstrass_exists_singular_of_Δ_eq_zero W hΔ
    apply hns
    have hP : (![x, y, 1] : Fin 3 → k) ≠ 0 := by
      intro h0
      have := congrFun h0 2
      simp at this
    exact (Projective.nonsingular_some x y).1
      (hall _ hP ((Projective.equation_some x y).2 he))

/-- Over an algebraically closed field, in every characteristic: a Weierstrass curve is elliptic
(its discriminant is a unit) if and only if every point of its affine part is nonsingular. This
is the classical fact "a Weierstrass cubic is nonsingular iff its discriminant is nonzero" in the
language of `WeierstrassCurve.IsElliptic`. -/
theorem weierstrass_isElliptic_iff_forall_nonsingular [IsAlgClosed k] (W : WeierstrassCurve k) :
    W.IsElliptic ↔ ∀ x y, W.toAffine.Equation x y → W.toAffine.Nonsingular x y := by
  rw [← weierstrass_Δ_ne_zero_iff_forall_nonsingular]
  exact ⟨fun h => (W.isUnit_Δ).ne_zero, fun h => ⟨isUnit_iff_ne_zero.2 h⟩⟩

/-- Over an arbitrary field `k`, in every characteristic: `W.Δ ≠ 0` if and only if the
Weierstrass cubic is nonsingular over an algebraically closed extension `K` of `k` (for instance
an algebraic closure). This is the classical fact "a Weierstrass cubic is nonsingular iff its
discriminant is nonzero" over a field that need not be algebraically closed. -/
theorem weierstrass_Δ_ne_zero_iff_baseChange_nonsingular {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra k K] (W : WeierstrassCurve k) :
    W.Δ ≠ 0 ↔ ∀ x y : K,
      (W.baseChange K).toAffine.Equation x y → (W.baseChange K).toAffine.Nonsingular x y := by
  rw [← weierstrass_Δ_ne_zero_iff_forall_nonsingular, baseChange, map_Δ]
  exact (map_ne_zero (algebraMap k K)).symm

/-- Good reduction criterion: for a Weierstrass curve over a local ring `R` (for instance a
discrete valuation ring), the discriminant is a unit if and only if the reduction of the
Weierstrass equation to the residue field is a nonsingular cubic over an algebraically closed
extension `K` of the residue field. This identifies good reduction of a Weierstrass model with a
unit discriminant, via the classical fact "a Weierstrass cubic is nonsingular iff its
discriminant is nonzero". -/
theorem weierstrass_isUnit_Δ_iff_reduction_nonsingular {R : Type*} [CommRing R] [IsLocalRing R]
    (W : WeierstrassCurve R) {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra (IsLocalRing.ResidueField R) K] :
    IsUnit W.Δ ↔ ∀ x y : K,
      ((W.map (IsLocalRing.residue R)).baseChange K).toAffine.Equation x y →
        ((W.map (IsLocalRing.residue R)).baseChange K).toAffine.Nonsingular x y := by
  rw [← weierstrass_Δ_ne_zero_iff_baseChange_nonsingular, map_Δ,
    IsLocalRing.residue_ne_zero_iff_isUnit]

end ZInQ.SerreTate
