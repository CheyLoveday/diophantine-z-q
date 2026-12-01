import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.Torsion

/-! # App E fixed bounds: the twist scaling isomorphism

For a field `F` and Weierstrass curves `W`, `W'` over `F` with `a₁ = a₃ = 0` whose coefficients
are related by `a₂' = c² a₂`, `a₄' = c⁴ a₄`, `a₆' = c⁶ a₆` (`c ≠ 0`), the map
`(x, y) ↦ (c² x, c³ y)` is an isomorphism of the groups of points:

* `appEBdScale`: the additive homomorphism `W(F) →+ W'(F)`;
* `appEBdScaleEquiv`: the additive equivalence (inverse: the scaling by `c⁻¹`);
* `appEBd_card_primaryComponent_eq`: isomorphic groups have `2`-primary parts of the same order.
-/

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve WeierstrassCurve.Affine

section Scale

variable {F : Type u} [Field F]

/-- The coefficient relations of the scaling by `c`. -/
structure AppEBdScaleData (W W' : WeierstrassCurve.Affine F) (c : F) : Prop where
  hc : c ≠ 0
  a₁ : W.a₁ = 0
  a₃ : W.a₃ = 0
  a₁' : W'.a₁ = 0
  a₃' : W'.a₃ = 0
  a₂ : W'.a₂ = c ^ 2 * W.a₂
  a₄ : W'.a₄ = c ^ 4 * W.a₄
  a₆ : W'.a₆ = c ^ 6 * W.a₆

variable {W W' : WeierstrassCurve.Affine F} {c : F}

/-- The inverse scaling data. -/
theorem AppEBdScaleData.symm (d : AppEBdScaleData W W' c) : AppEBdScaleData W' W c⁻¹ where
  hc := inv_ne_zero d.hc
  a₁ := d.a₁'
  a₃ := d.a₃'
  a₁' := d.a₁
  a₃' := d.a₃
  a₂ := by rw [d.a₂]; field_simp [d.hc]
  a₄ := by rw [d.a₄]; field_simp [d.hc]
  a₆ := by rw [d.a₆]; field_simp [d.hc]

theorem AppEBdScaleData.equation (d : AppEBdScaleData W W' c) (x y : F) :
    W'.Equation (c ^ 2 * x) (c ^ 3 * y) ↔ W.Equation x y := by
  rw [equation_iff, equation_iff, d.a₁, d.a₃, d.a₁', d.a₃', d.a₂, d.a₄, d.a₆]
  have hc6 : c ^ 6 ≠ 0 := pow_ne_zero _ d.hc
  constructor
  · intro h
    apply mul_left_cancel₀ hc6
    linear_combination h
  · intro h
    linear_combination c ^ 6 * h

theorem AppEBdScaleData.nonsingular (d : AppEBdScaleData W W' c) (x y : F) :
    W'.Nonsingular (c ^ 2 * x) (c ^ 3 * y) ↔ W.Nonsingular x y := by
  rw [nonsingular_iff, nonsingular_iff, d.equation, d.a₁, d.a₃, d.a₁', d.a₃', d.a₂, d.a₄]
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero _ d.hc
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero _ d.hc
  refine and_congr Iff.rfl (or_congr (not_congr ?_) (not_congr ?_))
  · constructor
    · intro h
      apply mul_left_cancel₀ hc4
      linear_combination h
    · intro h
      linear_combination c ^ 4 * h
  · constructor
    · intro h
      apply mul_left_cancel₀ hc3
      linear_combination h
    · intro h
      linear_combination c ^ 3 * h

theorem AppEBdScaleData.negY (d : AppEBdScaleData W W' c) (x y : F) :
    W'.negY (c ^ 2 * x) (c ^ 3 * y) = c ^ 3 * W.negY x y := by
  simp only [WeierstrassCurve.Affine.negY, d.a₁, d.a₃, d.a₁', d.a₃']
  ring

omit [Field F] in
/-- `c^(k+1) N / (c^k D) = c (N / D)`. -/
theorem appEBd_div_scale {K : Type u} [Field K] {c : K} (k : ℕ) (hc : c ≠ 0) (N D : K) :
    c ^ (k + 1) * N / (c ^ k * D) = c * (N / D) := by
  have hck : c ^ k ≠ 0 := pow_ne_zero _ hc
  rw [pow_succ, mul_comm (c ^ k) c, mul_assoc, mul_div_assoc, mul_div_mul_left N D hck]

variable [DecidableEq F]

theorem AppEBdScaleData.slope (d : AppEBdScaleData W W' c) (x₁ x₂ y₁ y₂ : F) :
    W'.slope (c ^ 2 * x₁) (c ^ 2 * x₂) (c ^ 3 * y₁) (c ^ 3 * y₂) = c * W.slope x₁ x₂ y₁ y₂ := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ d.hc
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero _ d.hc
  have hx : c ^ 2 * x₁ = c ^ 2 * x₂ ↔ x₁ = x₂ := ⟨fun h => mul_left_cancel₀ hc2 h, fun h => h ▸ rfl⟩
  have hy : c ^ 3 * y₁ = W'.negY (c ^ 2 * x₂) (c ^ 3 * y₂) ↔ y₁ = W.negY x₂ y₂ := by
    rw [d.negY]
    exact ⟨fun h => mul_left_cancel₀ hc3 h, fun h => h ▸ rfl⟩
  unfold WeierstrassCurve.Affine.slope
  simp only [hx, hy]
  split_ifs with h1 h2
  · rw [mul_zero]
  · rw [d.negY, d.a₁, d.a₁', d.a₂, d.a₄]
    have e1 : 3 * (c ^ 2 * x₁) ^ 2 + 2 * (c ^ 2 * W.a₂) * (c ^ 2 * x₁) + c ^ 4 * W.a₄ - 0 * (c ^ 3 * y₁) =
        c ^ (3 + 1) * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - 0 * y₁) := by ring
    have e2 : c ^ 3 * y₁ - c ^ 3 * W.negY x₁ y₁ = c ^ 3 * (y₁ - W.negY x₁ y₁) := by ring
    rw [e1, e2, appEBd_div_scale 3 d.hc]
  · have e1 : c ^ 3 * y₁ - c ^ 3 * y₂ = c ^ (2 + 1) * (y₁ - y₂) := by ring
    have e2 : c ^ 2 * x₁ - c ^ 2 * x₂ = c ^ 2 * (x₁ - x₂) := by ring
    rw [e1, e2, appEBd_div_scale 2 d.hc]

omit [DecidableEq F] in
theorem AppEBdScaleData.addX (d : AppEBdScaleData W W' c) (x₁ x₂ ℓ : F) :
    W'.addX (c ^ 2 * x₁) (c ^ 2 * x₂) (c * ℓ) = c ^ 2 * W.addX x₁ x₂ ℓ := by
  simp only [WeierstrassCurve.Affine.addX, d.a₁, d.a₁', d.a₂]
  ring

omit [DecidableEq F] in
theorem AppEBdScaleData.addY (d : AppEBdScaleData W W' c) (x₁ x₂ y₁ ℓ : F) :
    W'.addY (c ^ 2 * x₁) (c ^ 2 * x₂) (c ^ 3 * y₁) (c * ℓ) = c ^ 3 * W.addY x₁ x₂ y₁ ℓ := by
  have h1 : W'.negAddY (c ^ 2 * x₁) (c ^ 2 * x₂) (c ^ 3 * y₁) (c * ℓ) =
      c ^ 3 * W.negAddY x₁ x₂ y₁ ℓ := by
    simp only [WeierstrassCurve.Affine.negAddY, d.addX]
    ring
  unfold WeierstrassCurve.Affine.addY
  rw [h1, d.addX, d.negY]

/-- The scaling on points. -/
def appEBdScaleFun (d : AppEBdScaleData W W' c) : W.Point → W'.Point
  | 0 => 0
  | .some x y h => .some (c ^ 2 * x) (c ^ 3 * y) ((d.nonsingular x y).mpr h)

omit [DecidableEq F] in
theorem appEBd_some_congr {x y x' y' : F} (hx : x = x') (hy : y = y')
    (h : W'.Nonsingular x y) (h' : W'.Nonsingular x' y') :
    (Point.some x y h : W'.Point) = Point.some x' y' h' := by
  subst hx hy
  rfl

/-- **The scaling `(x, y) ↦ (c² x, c³ y)`** as an additive homomorphism. -/
def appEBdScale (d : AppEBdScaleData W W' c) : W.Point →+ W'.Point where
  toFun := appEBdScaleFun d
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · exact (zero_add _).symm
    · exact (add_zero _).symm
    · have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ d.hc
      have hc3 : c ^ 3 ≠ 0 := pow_ne_zero _ d.hc
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        change (0 : W'.Point) = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_of_Y_eq (congrArg _ hxy.1) (by rw [hxy.2, d.negY])]
      · have hxy' : ¬(c ^ 2 * x₁ = c ^ 2 * x₂ ∧ c ^ 3 * y₁ = W'.negY (c ^ 2 * x₂) (c ^ 3 * y₂)) := by
          rintro ⟨h1, h2⟩
          rw [d.negY] at h2
          exact hxy ⟨mul_left_cancel₀ hc2 h1, mul_left_cancel₀ hc3 h2⟩
        rw [Point.add_some hxy]
        change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_some hxy']
        refine appEBd_some_congr ?_ ?_ _ _
        · rw [d.slope, d.addX]
        · rw [d.slope, d.addY]

theorem appEBdScale_symm_comp (d : AppEBdScaleData W W' c) (P : W.Point) :
    appEBdScale d.symm (appEBdScale d P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Point.some _ _ _ = Point.some _ _ _
    refine appEBd_some_congr ?_ ?_ _ _
    · field_simp [d.hc]
    · field_simp [d.hc]

/-- **The scaling isomorphism** `W(F) ≃+ W'(F)`. -/
def appEBdScaleEquiv (d : AppEBdScaleData W W' c) : W.Point ≃+ W'.Point where
  toFun := appEBdScale d
  invFun := appEBdScale d.symm
  left_inv P := appEBdScale_symm_comp d P
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · change Point.some _ _ _ = Point.some _ _ _
      refine appEBd_some_congr ?_ ?_ _ _
      · field_simp [d.hc]
      · field_simp [d.hc]
  map_add' := (appEBdScale d).map_add

end Scale

section Primary

/-- Isomorphic groups have `p`-primary components of the same order. -/
theorem appEBd_card_primaryComponent_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : ℕ) [Fact p.Prime] :
    Nat.card (AddCommGroup.primaryComponent A p) = Nat.card (AddCommGroup.primaryComponent B p) := by
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)
  rw [AddCommGroup.mem_primaryComponent, AddCommGroup.mem_primaryComponent]
  refine exists_congr fun k => ?_
  change _ ↔ p ^ k • e x = 0
  rw [← map_nsmul, AddEquiv.map_eq_zero_iff]

end Primary

end ZInQ.Manuscript.RC.Even
