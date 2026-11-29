import Mathlib

/-!
# `#E(F)[2ⁿ] = 4ⁿ` over an algebraically closed field of characteristic `≠ 2` (core)

For an elliptic curve `E : W` over an algebraically closed field `F` with `2 ≠ 0`:

* **`natCard_torsTwoPow_one`**: `#E(F)[2] = 4`. The nonzero `2`-torsion points are the points
  `(x, -(a₁x + a₃)/2)` over the three distinct roots of the `2`-division polynomial (Mathlib:
  `isRoot_twoTorsionPolynomial_of_add_self`, `card_roots_of_discr_ne_zero`, discriminant `16Δ`).
* **`exists_add_self_eq`**: `[2]` is surjective on `E(F)`. For `Q = (x₀, y₀)`, a root `x₁` of
  `φ₂ - x₀ψ₂²` (`φ₂ = x⁴ - b₄x² - 2b₆x - b₈`, `ψ₂² = 4x³ + b₂x² + 2b₄x + b₆`) is not a root of
  `ψ₂²`. At a common root, nonsingularity forces `φ₂(x₁) = N² ≠ 0`. Any `P = (x₁, y₁)` then has
  `x(2P) = φ₂(x₁)/ψ₂²(x₁) = x₀` (`dup_identity`), so `2P = ±Q`.
* **`natCard_torsTwoPow`**: `#E(F)[2ⁿ] = 4ⁿ`, by induction. `[2] : E[2ⁿ⁺¹] → E[2ⁿ]` is surjective
  with kernel `E[2]`.

This module imports only Mathlib. All results are PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7HK

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Identities

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

/-- `(2y + a₁x + a₃)² = 4·(equation) + ψ₂²(x)`. -/
theorem psi_sq_identity (x y : R) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      4 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) +
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **The duplication identity**: with `N = 3x² + 2a₂x + a₄ - a₁y` and `ψ = 2y + a₁x + a₃`,
`N² + a₁Nψ - (a₂ + 2x)ψ² = φ₂(x) - (b₂ + 8x)·(equation)`. -/
theorem dup_identity (x y : R) :
    (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
        W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * (2 * y + W.a₁ * x + W.a₃) -
        (W.a₂ + 2 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) -
        (W.b₂ + 8 * x) *
          (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- `y = negY x y` iff `2y + a₁x + a₃ = 0`. -/
theorem eq_negY_iff (x y : R) : y = W.negY x y ↔ 2 * y + W.a₁ * x + W.a₃ = 0 := by
  rw [WeierstrassCurve.Affine.negY]
  constructor <;> intro h <;> linear_combination h

end Identities

section General

variable {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]

/-- The `2ⁿ`-torsion subgroup `E(F)[2ⁿ]`. -/
abbrev torsTwoPow (n : ℕ) : AddSubgroup W.Point :=
  AddSubgroup.torsionBy W.Point ((2 ^ n : ℕ) : ℤ)

omit [IsAlgClosed F] [W.IsElliptic] in
/-- Membership in `E(F)[2ⁿ]`. -/
theorem mem_torsTwoPow_iff (n : ℕ) (P : W.Point) :
    P ∈ torsTwoPow W n ↔ ((2 ^ n : ℕ) : ℤ) • P = 0 :=
  Iff.rfl

omit [IsAlgClosed F] [W.IsElliptic] in
/-- `2ⁿ⁺¹ • P = 2ⁿ • (P + P)`. -/
theorem two_pow_succ_smul (n : ℕ) (P : W.Point) :
    ((2 ^ (n + 1) : ℕ) : ℤ) • P = ((2 ^ n : ℕ) : ℤ) • (P + P) := by
  rw [smul_add, ← add_smul]
  congr 1
  push_cast
  ring

omit [IsAlgClosed F] [W.IsElliptic] in
/-- `P ∈ E[2]` iff `P + P = 0`. -/
theorem mem_torsTwoPow_one_iff (P : W.Point) : P ∈ torsTwoPow W 1 ↔ P + P = 0 := by
  have h : ((2 ^ 1 : ℕ) : ℤ) = 2 := by norm_num
  rw [mem_torsTwoPow_iff, h, two_zsmul]

variable {W}

omit [IsAlgClosed F] [W.IsElliptic] in
/-- A `2`-torsion affine point has `y = negY x y`. -/
theorem eq_negY_of_add_self {x y : F} {h : W.Nonsingular x y}
    (hadd : Point.some x y h + Point.some x y h = 0) : y = W.negY x y := by
  by_contra hy
  rw [Point.add_self_of_Y_ne hy] at hadd
  change Point.some _ _ _ = Point.zero at hadd
  cases hadd

variable (W)

/-- The `y`-coordinate of the `2`-torsion point over `x`: `-(a₁x + a₃)/2`. -/
def yTwo (x : F) : F :=
  -(W.a₁ * x + W.a₃) / 2

omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
/-- `2 yTwo(x) + a₁x + a₃ = 0`. -/
theorem two_yTwo (h2 : (2 : F) ≠ 0) (x : F) : 2 * yTwo W x + W.a₁ * x + W.a₃ = 0 := by
  rw [yTwo, mul_div_cancel₀ _ h2]
  ring

omit [IsAlgClosed F] [DecidableEq F] in
/-- Over a root `x` of the `2`-division polynomial, `(x, yTwo x)` is a point. -/
theorem nonsingular_yTwo (h2 : (2 : F) ≠ 0) {x : F}
    (hx : W.twoTorsionPolynomial.toPoly.IsRoot x) : W.Nonsingular x (yTwo W x) := by
  have hroot : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 :=
    (eval_toPoly_twoTorsionPolynomial W x).symm.trans hx
  have h4 : (4 : F) ≠ 0 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h2
  have hid := psi_sq_identity W x (yTwo W x)
  rw [two_yTwo W h2, hroot] at hid
  have h0 : 4 * ((yTwo W x) ^ 2 + W.a₁ * x * yTwo W x + W.a₃ * yTwo W x -
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
    linear_combination -hid
  exact equation_iff_nonsingular.mp ((equation_iff' _ _).mpr
    ((mul_eq_zero.mp h0).resolve_left h4))

/-- The roots of the `2`-division polynomial in `F`. -/
abbrev rootsTwo : Finset F :=
  (W.twoTorsionPolynomial.toPoly).roots.toFinset

omit [IsAlgClosed F] [W.IsElliptic] in
/-- Elements of `rootsTwo` are roots. -/
theorem isRoot_of_mem_rootsTwo {x : F} (hx : x ∈ rootsTwo W) :
    W.twoTorsionPolynomial.toPoly.IsRoot x :=
  isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)

/-- **The `2`-division polynomial has three distinct roots in `F`** (discriminant `16Δ ≠ 0`). -/
theorem card_rootsTwo (h2 : (2 : F) ≠ 0) : (rootsTwo W).card = 3 := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    change (4 : F) ≠ 0
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h2
  have hd := W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.mpr h2)
  have h := Cubic.card_roots_of_discr_ne_zero (φ := RingHom.id F) ha (IsAlgClosed.splits _) hd
  have hmap : Cubic.map (RingHom.id F) W.twoTorsionPolynomial = W.twoTorsionPolynomial := rfl
  rw [hmap] at h
  exact h

/-- The `2`-torsion points: `O`, and the point over each root of the `2`-division polynomial. -/
def twoTorsionPt (h2 : (2 : F) ≠ 0) : Option (rootsTwo W) → torsTwoPow W 1
  | none => 0
  | some x => ⟨Point.some x.1 (yTwo W x.1) (nonsingular_yTwo W h2 (isRoot_of_mem_rootsTwo W x.2)),
      (mem_torsTwoPow_one_iff W _).mpr
        (Point.add_self_of_Y_eq ((eq_negY_iff W _ _).mpr (two_yTwo W h2 x.1)))⟩

omit [IsAlgClosed F] in
/-- `twoTorsionPt` is a bijection onto `E(F)[2]`. -/
theorem twoTorsionPt_bijective (h2 : (2 : F) ≠ 0) : Function.Bijective (twoTorsionPt W h2) := by
  refine ⟨fun a b hab => ?_, fun P => ?_⟩
  · have hv := congrArg Subtype.val hab
    rcases a with _ | ⟨x, hx⟩ <;> rcases b with _ | ⟨x', hx'⟩
    · rfl
    · simp only [twoTorsionPt, ZeroMemClass.coe_zero] at hv
      change Point.zero = _ at hv
      cases hv
    · simp only [twoTorsionPt, ZeroMemClass.coe_zero] at hv
      change _ = Point.zero at hv
      cases hv
    · simp only [twoTorsionPt, Point.some.injEq] at hv
      exact congrArg some (Subtype.ext hv.1)
  · obtain ⟨P, hP⟩ := P
    cases P with
    | zero => exact ⟨none, rfl⟩
    | some x y h =>
      have hadd := (mem_torsTwoPow_one_iff W _).mp hP
      have hroot := Point.isRoot_twoTorsionPolynomial_of_add_self h hadd
      have hmem : x ∈ rootsTwo W := Multiset.mem_toFinset.mpr ((mem_roots (by
        intro h0
        have := congrArg (Polynomial.coeff · 3) h0
        simp only [Cubic.coeff_eq_a, coeff_zero] at this
        exact (show (4 : F) ≠ 0 by
          have e : (4 : F) = 2 * 2 := by norm_num
          rw [e]
          exact mul_ne_zero h2 h2) this)).mpr hroot)
      have hy : y = yTwo W x := by
        have h1 := (eq_negY_iff W x y).mp (eq_negY_of_add_self hadd)
        have h2' := two_yTwo W h2 x
        exact mul_left_cancel₀ h2 (by linear_combination h1 - h2')
      refine ⟨some ⟨x, hmem⟩, Subtype.ext ?_⟩
      simp only [twoTorsionPt, Point.some.injEq, true_and]
      exact hy.symm

/-- **`#E(F)[2] = 4`.** -/
theorem natCard_torsTwoPow_one (h2 : (2 : F) ≠ 0) : Nat.card (torsTwoPow W 1) = 4 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (twoTorsionPt_bijective W h2)),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, card_rootsTwo W h2]

/-- **`[2]` is surjective on `E(F)`.** -/
theorem exists_add_self_eq (h2 : (2 : F) ≠ 0) (Q : W.Point) : ∃ P : W.Point, P + P = Q := by
  cases Q with
  | zero => exact ⟨0, add_zero 0⟩
  | some x₀ y₀ hQ =>
    obtain ⟨x₁, hx₁⟩ := IsAlgClosed.exists_root
      (X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈ -
        C x₀ * (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆)) (by
          have hd : (X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈ -
              C x₀ * (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆) :
                F[X]).degree = 4 := by
            compute_degree!
          rw [hd]
          norm_num)
    have hq : x₁ ^ 4 - W.b₄ * x₁ ^ 2 - 2 * W.b₆ * x₁ - W.b₈ =
        x₀ * (4 * x₁ ^ 3 + W.b₂ * x₁ ^ 2 + 2 * W.b₄ * x₁ + W.b₆) := by
      have h := hx₁
      simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
      linear_combination h
    have hψ : 4 * x₁ ^ 3 + W.b₂ * x₁ ^ 2 + 2 * W.b₄ * x₁ + W.b₆ ≠ 0 := by
      intro h0
      have hy2 := two_yTwo W h2 x₁
      have hroot : W.twoTorsionPolynomial.toPoly.IsRoot x₁ :=
        (eval_toPoly_twoTorsionPolynomial W x₁).trans h0
      have hns := nonsingular_yTwo W h2 hroot
      have hE := (equation_iff' _ _).mp hns.1
      have hN := ((nonsingular_iff' _ _).mp hns).2.resolve_right (not_not.mpr hy2)
      apply hN
      have hsq : (W.a₁ * yTwo W x₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)) ^ 2 = 0 := by
        linear_combination dup_identity W x₁ (yTwo W x₁) +
          (-W.a₁ * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * yTwo W x₁) +
            (W.a₂ + 2 * x₁) * (2 * yTwo W x₁ + W.a₁ * x₁ + W.a₃)) * hy2 +
          hq + x₀ * h0 - (W.b₂ + 8 * x₁) * hE
      exact (pow_eq_zero_iff two_ne_zero).mp hsq
    obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_root
      (X ^ 2 + C (W.a₁ * x₁ + W.a₃) * X - C (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) (by
        have hd : (X ^ 2 + C (W.a₁ * x₁ + W.a₃) * X -
            C (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) : F[X]).degree = 2 := by
          compute_degree!
        rw [hd]
        norm_num)
    have hE₁ : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ -
        (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) = 0 := by
      have h := hy₁
      simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
      linear_combination h
    have h₁ : W.Nonsingular x₁ y₁ := equation_iff_nonsingular.mp ((equation_iff' _ _).mpr hE₁)
    have hs₁sq : (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 =
        4 * x₁ ^ 3 + W.b₂ * x₁ ^ 2 + 2 * W.b₄ * x₁ + W.b₆ := by
      rw [psi_sq_identity, hE₁, mul_zero, zero_add]
    have hs₁0 : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := fun h0 => hψ (by rw [← hs₁sq, h0]; ring)
    have hy : y₁ ≠ W.negY x₁ y₁ := fun h => hs₁0 ((eq_negY_iff W _ _).mp h)
    have hℓ : W.slope x₁ x₁ y₁ y₁ * (2 * y₁ + W.a₁ * x₁ + W.a₃) =
        3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
      have hden : y₁ - W.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
        rw [WeierstrassCurve.Affine.negY]
        ring
      rw [slope_of_Y_ne rfl hy, hden, div_mul_cancel₀ _ hs₁0]
    have hX : W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) = x₀ := by
      have hmul : (W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) - x₀) *
          (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 = 0 := by
        rw [WeierstrassCurve.Affine.addX]
        linear_combination (W.slope x₁ x₁ y₁ y₁ * (2 * y₁ + W.a₁ * x₁ + W.a₃) +
            (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) +
            W.a₁ * (2 * y₁ + W.a₁ * x₁ + W.a₃)) * hℓ + dup_identity W x₁ y₁ + hq -
          (W.b₂ + 8 * x₁ + 4 * x₀) * hE₁ - x₀ * psi_sq_identity W x₁ y₁
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hs₁0))
    obtain ⟨x₂, y₂, h₂, hP, rfl⟩ : ∃ (x₂ y₂ : F) (h₂ : W.Nonsingular x₂ y₂),
        Point.some x₁ y₁ h₁ + Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ ∧
          x₂ = W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) :=
      ⟨_, _, _, Point.add_self_of_Y_ne hy, rfl⟩
    rcases Y_eq_of_X_eq h₂.1 hQ.1 hX with hY | hY
    · refine ⟨Point.some x₁ y₁ h₁, ?_⟩
      rw [hP]
      simp only [Point.some.injEq]
      exact ⟨hX, hY⟩
    · refine ⟨-Point.some x₁ y₁ h₁, ?_⟩
      rw [← neg_add, hP, Point.neg_some]
      simp only [Point.some.injEq]
      refine ⟨hX, ?_⟩
      rw [hY, hX, negY_negY]

/-- `[2] : E[2ⁿ⁺¹] → E[2ⁿ]`. -/
def dblTors (n : ℕ) : torsTwoPow W (n + 1) →+ torsTwoPow W n :=
  AddMonoidHom.codRestrict ((AddMonoidHom.id W.Point + AddMonoidHom.id W.Point).comp
    (torsTwoPow W (n + 1)).subtype) (torsTwoPow W n) fun P => by
      change ((2 ^ n : ℕ) : ℤ) • ((P : W.Point) + P) = 0
      rw [← two_pow_succ_smul]
      exact P.2

/-- `[2] : E[2ⁿ⁺¹] → E[2ⁿ]` is surjective. -/
theorem dblTors_surjective (h2 : (2 : F) ≠ 0) (n : ℕ) : Function.Surjective (dblTors W n) := by
  rintro ⟨Q, hQ⟩
  obtain ⟨P, hP⟩ := exists_add_self_eq W h2 Q
  refine ⟨⟨P, ?_⟩, Subtype.ext hP⟩
  change ((2 ^ (n + 1) : ℕ) : ℤ) • P = 0
  rw [two_pow_succ_smul, hP]
  exact hQ

omit [IsAlgClosed F] [W.IsElliptic] in
/-- The kernel of `[2] : E[2ⁿ⁺¹] → E[2ⁿ]` is `E[2]`. -/
def kerEquiv (n : ℕ) : (dblTors W n).ker ≃ torsTwoPow W 1 where
  toFun P := ⟨((P : torsTwoPow W (n + 1)) : W.Point), (mem_torsTwoPow_one_iff W _).mpr
    (congrArg Subtype.val (AddMonoidHom.mem_ker.mp P.2) :)⟩
  invFun R := ⟨⟨(R : W.Point), by
      change ((2 ^ (n + 1) : ℕ) : ℤ) • (R : W.Point) = 0
      rw [two_pow_succ_smul, (mem_torsTwoPow_one_iff W _).mp R.2, smul_zero]⟩, by
    rw [AddMonoidHom.mem_ker]
    exact Subtype.ext ((mem_torsTwoPow_one_iff W _).mp R.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`#E(F)[2ⁿ] = 4ⁿ`** for an elliptic curve over an algebraically closed field with
`2 ≠ 0`. -/
theorem natCard_torsTwoPow (h2 : (2 : F) ≠ 0) (n : ℕ) :
    Nat.card (torsTwoPow W n) = (2 ^ n) ^ 2 := by
  induction n with
  | zero =>
    have h0 : torsTwoPow W 0 = ⊥ := by
      ext P
      rw [mem_torsTwoPow_iff, AddSubgroup.mem_bot, pow_zero, Nat.cast_one, one_smul]
    rw [h0, AddSubgroup.card_bot]
    norm_num
  | succ n ih =>
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (dblTors W n).ker,
      Nat.card_congr
        (QuotientAddGroup.quotientKerEquivOfSurjective _ (dblTors_surjective W h2 n)).toEquiv,
      Nat.card_congr (kerEquiv W n), ih, natCard_torsTwoPow_one W h2]
    ring

end General

end ZInQ.Contrib.OneProof.Ms7HK
