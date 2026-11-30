import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Scaling isomorphisms between short Weierstrass curves

For Weierstrass curves `W`, `W'` over a field `K` with `a₁ = a₃ = 0`, we say that `W'` is the
scaling of `W` by `u` if `a₂' = u² a₂`, `a₄' = u⁴ a₄` and `a₆' = u⁶ a₆`. For `u ≠ 0` the map
`(x, y) ↦ (u² x, u³ y)` sends nonsingular affine points of `W` to nonsingular affine points of
`W'`, and it extends to an additive isomorphism of the groups of nonsingular points.

## Main declarations

* `IsScaling`: the coefficient relation between `W` and `W'`.
* `IsScaling.nonsingular`: the scaling of a nonsingular point is nonsingular.
* `IsScaling.symm`: scaling by `u⁻¹` goes back.
* `scalePoint`: the induced additive homomorphism of points.
* `scalePoint_zero`, `scalePoint_some`: its values.
* `scalePoint_injective`, `scalePoint_bijective`, `scaleEquiv`: it is an isomorphism.
-/

namespace ZInQ.Contrib.LocalTwoDescent

variable {K : Type*} [Field K]

/-- `W'` is the scaling of `W` by `u`: both have `a₁ = a₃ = 0`, and
`a₂' = u² a₂`, `a₄' = u⁴ a₄`, `a₆' = u⁶ a₆`. -/
structure IsScaling (W W' : WeierstrassCurve K) (u : K) : Prop where
  a₁ : W.a₁ = 0
  a₃ : W.a₃ = 0
  a₁' : W'.a₁ = 0
  a₃' : W'.a₃ = 0
  a₂' : W'.a₂ = u ^ 2 * W.a₂
  a₄' : W'.a₄ = u ^ 4 * W.a₄
  a₆' : W'.a₆ = u ^ 6 * W.a₆

namespace IsScaling

variable {W W' : WeierstrassCurve K} {u : K}

/-- Auxiliary cancellation of `u ^ k` in a quotient. -/
private lemma div_scale {a b n d : K} (k : ℕ) (hu : u ≠ 0) (ha : a = u ^ k * (u * n))
    (hb : b = u ^ k * d) : a / b = u * (n / d) := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero k hu), mul_div_assoc]

/-- Scaling by `u` and then by `u⁻¹` returns to the original curve. -/
theorem symm (h : IsScaling W W' u) (hu : u ≠ 0) : IsScaling W' W u⁻¹ where
  a₁ := h.a₁'
  a₃ := h.a₃'
  a₁' := h.a₁
  a₃' := h.a₃
  a₂' := by rw [h.a₂', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]
  a₄' := by rw [h.a₄', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]
  a₆' := by rw [h.a₆', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]

theorem nonsingular (h : IsScaling W W' u) (hu : u ≠ 0) {x y : K}
    (hxy : W.toAffine.Nonsingular x y) :
    W'.toAffine.Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff'] at hxy ⊢
  simp only [h.a₁, h.a₃] at hxy
  simp only [h.a₁', h.a₃', h.a₂', h.a₄', h.a₆']
  obtain ⟨he, hd⟩ := hxy
  refine ⟨by linear_combination u ^ 6 * he, ?_⟩
  rcases hd with hd | hd
  · refine Or.inl fun hc => hd ?_
    exact mul_left_cancel₀ (pow_ne_zero 4 hu) (by linear_combination hc)
  · refine Or.inr fun hc => hd ?_
    exact mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hc)

theorem negY_scale (h : IsScaling W W' u) (x y : K) :
    W'.toAffine.negY (u ^ 2 * x) (u ^ 3 * y) = u ^ 3 * W.toAffine.negY x y := by
  simp only [WeierstrassCurve.Affine.negY, h.a₁, h.a₃, h.a₁', h.a₃']
  ring

theorem addCond_scale_iff (h : IsScaling W W' u) (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : K) :
    (u ^ 2 * x₁ = u ^ 2 * x₂ ∧ u ^ 3 * y₁ = W'.toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
      (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
  rw [h.negY_scale, mul_right_inj' (pow_ne_zero 2 hu), mul_right_inj' (pow_ne_zero 3 hu)]

theorem slope_scale [DecidableEq K] (h : IsScaling W W' u) (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : K) :
    W'.toAffine.slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * W.toAffine.slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = W.toAffine.negY x₁ y₂
    · rw [WeierstrassCurve.Affine.slope_of_Y_eq rfl hy,
        WeierstrassCurve.Affine.slope_of_Y_eq rfl (by rw [h.negY_scale, hy]), mul_zero]
    · have hy' : u ^ 3 * y₁ ≠ W'.toAffine.negY (u ^ 2 * x₁) (u ^ 3 * y₂) := by
        rw [h.negY_scale]
        exact fun e => hy (mul_left_cancel₀ (pow_ne_zero 3 hu) e)
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
      refine div_scale 3 hu ?_ ?_
      · simp only [h.a₁, h.a₁', h.a₂', h.a₄']
        ring
      · rw [h.negY_scale]
        ring
  · have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := fun e => hx (mul_left_cancel₀ (pow_ne_zero 2 hu) e)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hx']
    exact div_scale 2 hu (by ring) (by ring)

theorem addX_scale (h : IsScaling W W' u) (x₁ x₂ ℓ : K) :
    W'.toAffine.addX (u ^ 2 * x₁) (u ^ 2 * x₂) (u * ℓ) = u ^ 2 * W.toAffine.addX x₁ x₂ ℓ := by
  simp only [WeierstrassCurve.Affine.addX, h.a₁, h.a₁', h.a₂']
  ring

theorem negAddY_scale (h : IsScaling W W' u) (x₁ x₂ y₁ ℓ : K) :
    W'.toAffine.negAddY (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u * ℓ) =
      u ^ 3 * W.toAffine.negAddY x₁ x₂ y₁ ℓ := by
  rw [WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY, h.addX_scale]
  ring

theorem addY_scale (h : IsScaling W W' u) (x₁ x₂ y₁ ℓ : K) :
    W'.toAffine.addY (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u * ℓ) =
      u ^ 3 * W.toAffine.addY x₁ x₂ y₁ ℓ := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY, h.addX_scale, h.negAddY_scale,
    h.negY_scale]

end IsScaling

variable {W W' : WeierstrassCurve K} {u : K}

/-- The underlying function of `scalePoint`. -/
def scalePointFun (h : IsScaling W W' u) (hu : u ≠ 0) :
    W.toAffine.Point → W'.toAffine.Point
  | .zero => .zero
  | .some x y hxy => .some (u ^ 2 * x) (u ^ 3 * y) (h.nonsingular hu hxy)

variable [DecidableEq K]

/-- The additive homomorphism `(x, y) ↦ (u² x, u³ y)` on nonsingular points induced by a
scaling of Weierstrass curves with `a₁ = a₃ = 0`. -/
noncomputable def scalePoint (h : IsScaling W W' u) (hu : u ≠ 0) :
    W.toAffine.Point →+ W'.toAffine.Point where
  toFun := scalePointFun h hu
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    show scalePointFun h hu (_ + _) = scalePointFun h hu _ + scalePointFun h hu _
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      exact (WeierstrassCurve.Affine.Point.add_of_Y_eq (by rw [hxy.1])
        (by rw [h.negY_scale, hxy.2])).symm
    · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧
          u ^ 3 * y₁ = W'.toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
        rwa [h.addCond_scale_iff hu]
      rw [WeierstrassCurve.Affine.Point.add_some hxy]
      show WeierstrassCurve.Affine.Point.some _ _ _ =
        WeierstrassCurve.Affine.Point.some _ _ _ + WeierstrassCurve.Affine.Point.some _ _ _
      rw [WeierstrassCurve.Affine.Point.add_some hxy']
      simp only [h.slope_scale hu, h.addX_scale, h.addY_scale]

theorem scalePoint_zero (h : IsScaling W W' u) (hu : u ≠ 0) : scalePoint h hu 0 = 0 :=
  rfl

theorem scalePoint_some (h : IsScaling W W' u) (hu : u ≠ 0) {x y : K}
    (hxy : W.toAffine.Nonsingular x y) :
    scalePoint h hu (.some x y hxy) = .some (u ^ 2 * x) (u ^ 3 * y) (h.nonsingular hu hxy) :=
  rfl

/-- Scaling by `u⁻¹` undoes scaling by `u`. -/
theorem scalePoint_comp_inv (h : IsScaling W W' u) (hu : u ≠ 0) (P : W.toAffine.Point) :
    scalePoint (h.symm hu) (inv_ne_zero hu) (scalePoint h hu P) = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · rw [scalePoint_some, scalePoint_some]
    simp only [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]

/-- Scaling by `u` undoes scaling by `u⁻¹`. -/
theorem scalePoint_inv_comp (h : IsScaling W W' u) (hu : u ≠ 0) (P : W'.toAffine.Point) :
    scalePoint h hu (scalePoint (h.symm hu) (inv_ne_zero hu) P) = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · rw [scalePoint_some, scalePoint_some]
    simp only [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, one_mul]

theorem scalePoint_injective (h : IsScaling W W' u) (hu : u ≠ 0) :
    Function.Injective (scalePoint h hu) :=
  Function.LeftInverse.injective (scalePoint_comp_inv h hu)

theorem scalePoint_bijective (h : IsScaling W W' u) (hu : u ≠ 0) :
    Function.Bijective (scalePoint h hu) :=
  ⟨scalePoint_injective h hu, Function.RightInverse.surjective (scalePoint_inv_comp h hu)⟩

/-- The additive isomorphism of point groups induced by a scaling. -/
noncomputable def scaleEquiv (h : IsScaling W W' u) (hu : u ≠ 0) :
    W.toAffine.Point ≃+ W'.toAffine.Point :=
  AddEquiv.ofBijective (scalePoint h hu) (scalePoint_bijective h hu)

theorem scaleEquiv_apply (h : IsScaling W W' u) (hu : u ≠ 0) (P : W.toAffine.Point) :
    scaleEquiv h hu P = scalePoint h hu P :=
  rfl

end ZInQ.Contrib.LocalTwoDescent
