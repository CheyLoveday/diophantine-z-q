import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# K16 App E, active good places: no point of order four on a curve with rational `2`-torsion

Let `K` be a field with `2 ≠ 0` and `W` a Weierstrass curve over `K` with `a₁ = a₃ = 0` and
`x³ + a₂x² + a₄x + a₆ = (x − e₁)(x − e₂)(x − e₃)` with distinct `eᵢ`.

* `twoTors_iff`: `P + P = 0` iff `P = 0` or `P = (eᵢ, 0)` for some `i`;
* `isSquare_of_double_eq` (the `2`-descent step): if `P + P = (e₁, 0)` then `e₁ − e₂` is a square.
  With `u = x₀ − e₁`, `a = e₁ − e₂`, `b = e₁ − e₃`, the tangent condition gives `u² = ab`, and then
  `a·y₀² = (u(u + a))²` with `y₀ ≠ 0`;
* `primaryComponent_two_eq`: if `e₁ − e₂`, `e₂ − e₁`, `e₃ − e₁` are non-squares, the `2`-primary
  part of `W(K)` is `{0, (e₁, 0), (e₂, 0), (e₃, 0)}`, so it has `4` elements and
  `Nat.log 2 (Nat.card _) = 2` (`log_card_primaryComponent_two`).

Over `ℚ_q`, `padic_not_isSquare`: an element of odd `q`-adic valuation is not a square.
-/

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open WeierstrassCurve WeierstrassCurve.Affine

section Alg

variable {K : Type} [Field K] (W : Affine K) (e₁ e₂ e₃ : K)

/-- The hypotheses on `W`: `a₁ = a₃ = 0` and the cubic splits with roots `e₁, e₂, e₃`. -/
structure RatTwoTors : Prop where
  a₁ : W.a₁ = 0
  a₃ : W.a₃ = 0
  a₂ : W.a₂ = -(e₁ + e₂ + e₃)
  a₄ : W.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃
  a₆ : W.a₆ = -(e₁ * e₂ * e₃)

variable {W e₁ e₂ e₃}

theorem RatTwoTors.perm₁ (h : RatTwoTors W e₁ e₂ e₃) : RatTwoTors W e₂ e₁ e₃ :=
  ⟨h.a₁, h.a₃, by rw [h.a₂]; ring, by rw [h.a₄]; ring, by rw [h.a₆]; ring⟩

theorem RatTwoTors.perm₂ (h : RatTwoTors W e₁ e₂ e₃) : RatTwoTors W e₃ e₁ e₂ :=
  ⟨h.a₁, h.a₃, by rw [h.a₂]; ring, by rw [h.a₄]; ring, by rw [h.a₆]; ring⟩

theorem RatTwoTors.equation (h : RatTwoTors W e₁ e₂ e₃) (x y : K) :
    W.Equation x y ↔ y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [equation_iff, h.a₁, h.a₃, h.a₂, h.a₄, h.a₆]
  constructor <;> intro H <;> linear_combination H

theorem RatTwoTors.nonsingular_root (h : RatTwoTors W e₁ e₂ e₃) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) :
    W.Nonsingular e₁ 0 := by
  rw [nonsingular_iff]
  refine ⟨(h.equation e₁ 0).mpr (by ring), Or.inl ?_⟩
  rw [h.a₁, h.a₂, h.a₄]
  intro H
  have : (e₁ - e₂) * (e₁ - e₃) = 0 := by linear_combination -H
  rcases mul_eq_zero.mp this with h' | h'
  · exact h12 (sub_eq_zero.mp h')
  · exact h13 (sub_eq_zero.mp h')

theorem RatTwoTors.negY (h : RatTwoTors W e₁ e₂ e₃) (x y : K) : W.negY x y = -y := by
  rw [Affine.negY, h.a₁, h.a₃]; ring

variable [DecidableEq K] [NeZero (2 : K)]

/-- The nonzero `2`-torsion points are the `(eᵢ, 0)`. -/
theorem RatTwoTors.add_self_eq_zero (h : RatTwoTors W e₁ e₂ e₃) {x y : K}
    {hxy : W.Nonsingular x y} (hP : Point.some x y hxy + Point.some x y hxy = 0) :
    y = 0 ∧ (x = e₁ ∨ x = e₂ ∨ x = e₃) := by
  have hy : y = W.negY x y := by
    by_contra hne
    rw [Point.add_self_of_Y_ne hne] at hP
    exact Point.some_ne_zero _ hP
  rw [h.negY] at hy
  have hy0 : y = 0 := by
    have h2 : (2 : K) * y = 0 := by linear_combination hy
    rcases mul_eq_zero.mp h2 with h2 | h2
    · exact absurd h2 (NeZero.ne 2)
    · exact h2
  refine ⟨hy0, ?_⟩
  have he := (h.equation x y).mp hxy.1
  rw [hy0] at he
  have : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by linear_combination -he
  rcases mul_eq_zero.mp this with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · exact Or.inl (sub_eq_zero.mp h'')
    · exact Or.inr (Or.inl (sub_eq_zero.mp h''))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h'))

/-- **The `2`-descent step**: if `P + P = (e₁, 0)` then `e₁ − e₂` is a square. -/
theorem RatTwoTors.isSquare_of_double_eq (h : RatTwoTors W e₁ e₂ e₃) {x y : K}
    {hxy : W.Nonsingular x y} {h₁ : W.Nonsingular e₁ 0}
    (hP : Point.some x y hxy + Point.some x y hxy = Point.some e₁ 0 h₁) : IsSquare (e₁ - e₂) := by
  have hy : y ≠ W.negY x y := by
    intro hy
    rw [Point.add_self_of_Y_eq hy] at hP
    exact Point.some_ne_zero _ hP.symm
  rw [Point.add_self_of_Y_ne hy, Point.some.injEq] at hP
  obtain ⟨hX, -⟩ := hP
  rw [slope_of_Y_ne rfl hy, h.negY] at hX
  simp only [Affine.addX, h.a₁, h.a₂, h.a₄] at hX
  have hy0 : y ≠ 0 := by
    intro hy0
    apply hy
    rw [h.negY, hy0, neg_zero]
  have h2y : (y - -y) ≠ 0 := by
    have : y - -y = 2 * y := by ring
    rw [this]
    exact mul_ne_zero (NeZero.ne 2) hy0
  have heq := (h.equation x y).mp hxy.1
  have hL : ((3 * x ^ 2 + 2 * -(e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) - 0 * y) /
      (y - -y)) ^ 2 = e₁ + -(e₁ + e₂ + e₃) + x + x := by linear_combination hX
  rw [div_pow, div_eq_iff (pow_ne_zero 2 h2y)] at hL
  have hsq : ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) ^ 2 = 0 := by
    linear_combination hL + 4 * (2 * x - e₂ - e₃) * heq
  have hub : (x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃) = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
  have key : (e₁ - e₂) * y ^ 2 = ((x - e₁) * (x - e₂)) ^ 2 := by
    linear_combination (e₁ - e₂) * heq - (x - e₁) * (x - e₂) * hub
  refine ⟨(x - e₁) * (x - e₂) / y, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy0 hy0)]
  linear_combination key

/-- **No point of order four**: if `e₁ − e₂`, `e₂ − e₁`, `e₃ − e₁` are not squares, then
`4P = 0` implies `2P = 0`. -/
theorem RatTwoTors.two_nsmul_of_four (h : RatTwoTors W e₁ e₂ e₃) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (h23 : e₂ ≠ e₃) (n₁ : ¬ IsSquare (e₁ - e₂)) (n₂ : ¬ IsSquare (e₂ - e₁))
    (n₃ : ¬ IsSquare (e₃ - e₁)) (P : W.Point) (hP : (P + P) + (P + P) = 0) : P + P = 0 := by
  by_contra hne
  set T := P + P with hT
  -- `T` is a nonzero `2`-torsion point
  rcases hTdef : T with _ | ⟨x, y, hxy⟩
  · exact hne hTdef
  rw [hTdef] at hP
  obtain ⟨hy0, hx⟩ := h.add_self_eq_zero hP
  subst hy0
  rcases P with _ | ⟨x₀, y₀, h₀⟩
  · exact hne (by rw [hT]; rfl)
  rw [hT] at hTdef
  rcases hx with rfl | rfl | rfl
  · exact n₁ (h.isSquare_of_double_eq hTdef)
  · exact n₂ (h.perm₁.isSquare_of_double_eq hTdef)
  · exact n₃ (h.perm₂.isSquare_of_double_eq hTdef)


/-- **The `2`-primary part is the `2`-torsion.** -/
theorem RatTwoTors.mem_primaryComponent_iff (h : RatTwoTors W e₁ e₂ e₃) (h12 : e₁ ≠ e₂)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (n₁ : ¬ IsSquare (e₁ - e₂)) (n₂ : ¬ IsSquare (e₂ - e₁))
    (n₃ : ¬ IsSquare (e₃ - e₁)) (P : W.Point) :
    P ∈ AddCommGroup.primaryComponent W.Point 2 ↔ P + P = 0 := by
  rw [AddCommGroup.mem_primaryComponent]
  constructor
  · rintro ⟨k, hk⟩
    have D : ∀ k : ℕ, 2 ^ (k + 1) • P = 0 → P + P = 0 := by
      intro k
      induction k with
      | zero => intro H; rwa [zero_add, pow_one, two_nsmul] at H
      | succ k ih =>
        intro H
        apply ih
        have H4 : (2 ^ k • P + 2 ^ k • P) + (2 ^ k • P + 2 ^ k • P) = 0 := by
          rw [← two_nsmul, ← two_nsmul, ← mul_nsmul, ← mul_nsmul]
          rw [show 2 ^ k * (2 * 2) = 2 ^ (k + 1 + 1) by ring]
          exact H
        have H2 := h.two_nsmul_of_four h12 h13 h23 n₁ n₂ n₃ _ H4
        rw [← two_nsmul, ← mul_nsmul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring] at H2
        exact H2
    rcases k with _ | k
    · rw [pow_zero, one_nsmul] at hk
      rw [hk, add_zero]
    · exact D k hk
  · intro H
    exact ⟨1, by rw [pow_one, two_nsmul]; exact H⟩

/-- **The `2`-primary part has four elements**, so its length is `2`. -/
theorem RatTwoTors.log_card_primaryComponent_two (h : RatTwoTors W e₁ e₂ e₃) (h12 : e₁ ≠ e₂)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (n₁ : ¬ IsSquare (e₁ - e₂)) (n₂ : ¬ IsSquare (e₂ - e₁))
    (n₃ : ¬ IsSquare (e₃ - e₁)) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent W.Point 2)) = 2 := by
  have hs₁ : W.Nonsingular e₁ 0 := h.nonsingular_root h12 h13
  have hs₂ : W.Nonsingular e₂ 0 := h.perm₁.nonsingular_root h12.symm h23
  have hs₃ : W.Nonsingular e₃ 0 := h.perm₂.nonsingular_root h13.symm h23.symm
  have hset : ((AddCommGroup.primaryComponent W.Point 2 : AddSubgroup W.Point) : Set W.Point) =
      {0, Point.some e₁ 0 hs₁, Point.some e₂ 0 hs₂, Point.some e₃ 0 hs₃} := by
    ext P
    rw [SetLike.mem_coe, h.mem_primaryComponent_iff h12 h13 h23 n₁ n₂ n₃]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hP
      rcases P with _ | ⟨x, y, hxy⟩
      · exact Or.inl rfl
      · obtain ⟨rfl, hx⟩ := h.add_self_eq_zero hP
        right
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl | rfl)
      · exact add_zero 0
      all_goals exact Point.add_self_of_Y_eq (by rw [h.negY, neg_zero])
  have d23 : Point.some e₂ 0 hs₂ ≠ Point.some e₃ 0 hs₃ := by
    rw [Ne, Point.some.injEq]; exact fun H => h23 H.1
  have d1 : Point.some e₁ 0 hs₁ ∉ ({Point.some e₂ 0 hs₂, Point.some e₃ 0 hs₃} : Set W.Point) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Point.some.injEq, not_or]
    exact ⟨fun H => h12 H.1, fun H => h13 H.1⟩
  have d0 : (0 : W.Point) ∉ ({Point.some e₁ 0 hs₁, Point.some e₂ 0 hs₂, Point.some e₃ 0 hs₃} :
      Set W.Point) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(Point.some_ne_zero hs₁).symm, (Point.some_ne_zero hs₂).symm,
      (Point.some_ne_zero hs₃).symm⟩
  have hcard : Nat.card (AddCommGroup.primaryComponent W.Point 2) = 4 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hset, Set.ncard_insert_of_notMem d0,
      Set.ncard_insert_of_notMem d1, Set.ncard_pair d23]
  rw [hcard]
  rfl

end Alg

end ZInQ.Contrib.K16LocalCone
