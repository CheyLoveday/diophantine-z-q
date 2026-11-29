import ZInQKernel.Contrib.OneProof.Ms7HK.TwoTorsionCore
import ZInQKernel.Contrib.OneProof.Ms7HK.Frobenius

/-!
# Reduction of the `2`-power torsion of an elliptic curve at a place of good reduction

Setting: `F → K` with `K` a field, `O` a valuation subring of `K`, and `W` a Weierstrass curve
over `F` whose coefficients lie in `O`, with `2` and `Δ` units of `O` (`GoodModel`). The model
`W` then has a canonical `O`-form `model hW`. A reduction (`IsReduction`) is a ring map
`ρ : O →+* L` to a field `L` whose kernel is the maximal ideal of `O` and which carries the
`O`-form to `Er` over `L`; `ρ` need not be surjective.

* **Integrality** (`x_mem_of_torsion`, `y_mem_of_x_mem`, `isIntegralPt_of_torsion`): every affine
  point of `E(K)` killed by some `2ⁿ` has `O`-integral coordinates. If `v(x) > 1` then `2P` is
  affine with `v(x(2P)) = v(x)`, by `ψ² = ψ₂²(x)` and `x(2P)·ψ² = φ₂(x)`, so `2ⁿP ≠ O`.
* **The reduction map** `red` (integral affine points reduce coordinatewise, every other point
  goes to `O`) is additive on integral points with integral sum (`red_add`). It restricts to a
  homomorphism `redTors : E(K)[2ⁿ] →+ Ẽ(L)[2ⁿ]` with trivial kernel (`redTors_injective`).
* **Bijectivity** (`K` and `L` algebraically closed): both sides have `4ⁿ` points, giving
  `redTorsEquiv : E(K)[2ⁿ] ≃+ Ẽ(L)[2ⁿ]` and `tateRedEquiv : T₂(E(K)) ≃ₗ[ℤ₂] T₂(Ẽ(L))`.
* **Equivariance** (`red_map`, `tateRedEquiv_map`): for an `F`-algebra endomorphism `σ` of `K`
  preserving `O` and a `k`-algebra endomorphism `τ` of `L` with `ρ ∘ σ = τ ∘ ρ` on `O`, reduction
  intertwines `σ` and `τ`. For `τ` the `q`-power Frobenius of `L = k̄` this gives `red_map_frob`
  and `exists_tateEquiv_frob`.

All results are PROVED. The module imports only Mathlib, the TauCeti Tate-module file, and
`Ms7HK.TwoTorsionCore` and `Ms7HK.Frobenius`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7TS

open WeierstrassCurve WeierstrassCurve.Affine Polynomial ZInQ.Contrib.OneProof.Ms7HK

attribute [local instance] Classical.propDecidable

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- **Good model at the place of `O`**: the coefficients of `W` lie in `O`, and `2` and the
discriminant are units of `O`. -/
structure GoodModel (O : ValuationSubring K) (W : WeierstrassCurve F) : Prop where
  /-- `a₁ ∈ O`. -/
  a₁ : algebraMap F K W.a₁ ∈ O
  /-- `a₂ ∈ O`. -/
  a₂ : algebraMap F K W.a₂ ∈ O
  /-- `a₃ ∈ O`. -/
  a₃ : algebraMap F K W.a₃ ∈ O
  /-- `a₄ ∈ O`. -/
  a₄ : algebraMap F K W.a₄ ∈ O
  /-- `a₆ ∈ O`. -/
  a₆ : algebraMap F K W.a₆ ∈ O
  /-- `2` is a unit of `O`. -/
  two : O.valuation (2 : K) = 1
  /-- The discriminant is a unit of `O`. -/
  Δ : O.valuation (algebraMap F K W.Δ) = 1

variable {O : ValuationSubring K} {W : WeierstrassCurve F}

/-- The `O`-form of a good model. -/
def model (hW : GoodModel O W) : WeierstrassCurve O :=
  ⟨⟨_, hW.a₁⟩, ⟨_, hW.a₂⟩, ⟨_, hW.a₃⟩, ⟨_, hW.a₄⟩, ⟨_, hW.a₆⟩⟩

/-- The `O`-form maps back to `W` over `K`. -/
theorem model_map (hW : GoodModel O W) :
    (model hW).toAffine.map O.subtype = W.toAffine.baseChange K := by
  rfl

/-! ### Valuation estimates far from the origin -/

section Estimates

variable (O)

/-- `v(c · xᵏ) < v(x)ᵐ` for `v(c) ≤ 1`, `v(x) > 1`, `k < m`. -/
theorem val_mul_pow_lt {c x : K} (hc : O.valuation c ≤ 1) (hx : 1 < O.valuation x) {k m : ℕ}
    (hkm : k < m) : O.valuation (c * x ^ k) < O.valuation x ^ m := by
  rw [map_mul, map_pow]
  calc O.valuation c * O.valuation x ^ k ≤ 1 * O.valuation x ^ k :=
        mul_le_mul_of_nonneg_right hc zero_le
    _ = O.valuation x ^ k := one_mul _
    _ < O.valuation x ^ m := pow_lt_pow_right₀ hx hkm

/-- **`v(4x³ + b₂x² + 2b₄x + b₆) = v(x)³`** when `v(x) > 1`, `v(2) = 1` and `v(bᵢ) ≤ 1`. -/
theorem val_psi2 {x b₂ b₄ b₆ : K} (hx : 1 < O.valuation x) (h2 : O.valuation (2 : K) = 1)
    (hb₂ : O.valuation b₂ ≤ 1) (hb₄ : O.valuation b₄ ≤ 1) (hb₆ : O.valuation b₆ ≤ 1) :
    O.valuation (4 * x ^ 3 + b₂ * x ^ 2 + 2 * b₄ * x + b₆) = O.valuation x ^ 3 := by
  have h4 : O.valuation (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hA : O.valuation (4 * x ^ 3) = O.valuation x ^ 3 := by rw [map_mul, map_pow, h4, one_mul]
  have hB := val_mul_pow_lt O hb₂ hx (show 2 < 3 by norm_num)
  have hC : O.valuation (2 * b₄ * x) < O.valuation x ^ 3 := by
    have h := val_mul_pow_lt O (c := 2 * b₄) (by rw [map_mul, h2, one_mul]; exact hb₄) hx
      (show 1 < 3 by norm_num)
    rwa [pow_one] at h
  have hD : O.valuation b₆ < O.valuation x ^ 3 := by
    have h := val_mul_pow_lt O hb₆ hx (show 0 < 3 by norm_num)
    rwa [pow_zero, mul_one] at h
  have e1 : O.valuation (4 * x ^ 3 + b₂ * x ^ 2) = O.valuation x ^ 3 := by
    rw [Valuation.map_add_eq_of_lt_left _ (hA ▸ hB), hA]
  have e2 : O.valuation (4 * x ^ 3 + b₂ * x ^ 2 + 2 * b₄ * x) = O.valuation x ^ 3 := by
    rw [Valuation.map_add_eq_of_lt_left _ (e1 ▸ hC), e1]
  rw [Valuation.map_add_eq_of_lt_left _ (e2 ▸ hD), e2]

/-- **`v(x⁴ - b₄x² - 2b₆x - b₈) = v(x)⁴`** when `v(x) > 1`, `v(2) = 1` and `v(bᵢ) ≤ 1`. -/
theorem val_phi2 {x b₄ b₆ b₈ : K} (hx : 1 < O.valuation x) (h2 : O.valuation (2 : K) = 1)
    (hb₄ : O.valuation b₄ ≤ 1) (hb₆ : O.valuation b₆ ≤ 1) (hb₈ : O.valuation b₈ ≤ 1) :
    O.valuation (x ^ 4 - b₄ * x ^ 2 - 2 * b₆ * x - b₈) = O.valuation x ^ 4 := by
  have hA : O.valuation (x ^ 4) = O.valuation x ^ 4 := map_pow _ _ _
  have hB : O.valuation (-(b₄ * x ^ 2)) < O.valuation x ^ 4 := by
    rw [Valuation.map_neg]; exact val_mul_pow_lt O hb₄ hx (show 2 < 4 by norm_num)
  have hC : O.valuation (-(2 * b₆ * x)) < O.valuation x ^ 4 := by
    rw [Valuation.map_neg]
    have h := val_mul_pow_lt O (c := 2 * b₆) (by rw [map_mul, h2, one_mul]; exact hb₆) hx
      (show 1 < 4 by norm_num)
    rwa [pow_one] at h
  have hD : O.valuation (-b₈) < O.valuation x ^ 4 := by
    rw [Valuation.map_neg]
    have h := val_mul_pow_lt O hb₈ hx (show 0 < 4 by norm_num)
    rwa [pow_zero, mul_one] at h
  simp only [sub_eq_add_neg]
  have e1 : O.valuation (x ^ 4 + -(b₄ * x ^ 2)) = O.valuation x ^ 4 := by
    rw [Valuation.map_add_eq_of_lt_left _ (hA ▸ hB), hA]
  have e2 : O.valuation (x ^ 4 + -(b₄ * x ^ 2) + -(2 * b₆ * x)) = O.valuation x ^ 4 := by
    rw [Valuation.map_add_eq_of_lt_left _ (e1 ▸ hC), e1]
  rw [Valuation.map_add_eq_of_lt_left _ (e2 ▸ hD), e2]

end Estimates

/-! ### Integrality of the `2`-power torsion -/

section Integrality

variable (O)

/-- Valuation bounds on the coefficients of a curve over `K` (integral coefficients, `2` a
unit). -/
structure Bounds (E : Affine K) : Prop where
  /-- `v(a₁) ≤ 1`. -/
  a₁ : O.valuation E.a₁ ≤ 1
  /-- `v(a₂) ≤ 1`. -/
  a₂ : O.valuation E.a₂ ≤ 1
  /-- `v(a₃) ≤ 1`. -/
  a₃ : O.valuation E.a₃ ≤ 1
  /-- `v(a₄) ≤ 1`. -/
  a₄ : O.valuation E.a₄ ≤ 1
  /-- `v(a₆) ≤ 1`. -/
  a₆ : O.valuation E.a₆ ≤ 1
  /-- `v(b₂) ≤ 1`. -/
  b₂ : O.valuation E.b₂ ≤ 1
  /-- `v(b₄) ≤ 1`. -/
  b₄ : O.valuation E.b₄ ≤ 1
  /-- `v(b₆) ≤ 1`. -/
  b₆ : O.valuation E.b₆ ≤ 1
  /-- `v(b₈) ≤ 1`. -/
  b₈ : O.valuation E.b₈ ≤ 1
  /-- `v(2) = 1`. -/
  two : O.valuation (2 : K) = 1

variable {O}

/-- A good model gives the bounds for `W` over `K`. -/
theorem GoodModel.bounds (hW : GoodModel O W) : Bounds O (W.toAffine.baseChange K) := by
  have hm : ∀ c : O, O.valuation (c : K) ≤ 1 :=
    fun c => (O.valuation_le_one_iff _).mpr (Subtype.coe_prop c)
  rw [← model_map hW]
  exact ⟨hm _, hm _, hm _, hm _, hm _, by rw [WeierstrassCurve.map_b₂]; exact hm _,
    by rw [WeierstrassCurve.map_b₄]; exact hm _, by rw [WeierstrassCurve.map_b₆]; exact hm _,
    by rw [WeierstrassCurve.map_b₈]; exact hm _, hW.two⟩

variable {E : Affine K} (hE : Bounds O E)
include hE

/-- **Doubling far from the origin**: for an affine point `Q = (x, y)` with `v(x) > 1`, `2Q` is
affine with `v(x(2Q)) = v(x)`. -/
theorem double_far {x y : K} (h : E.Nonsingular x y) (hx : 1 < O.valuation x) :
    ∃ (x' y' : K) (h' : E.Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧
        O.valuation x' = O.valuation x := by
  have heq : y ^ 2 + E.a₁ * x * y + E.a₃ * y - (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) = 0 :=
    (equation_iff' _ _).mp h.1
  have hψ2 := val_psi2 O hx hE.two hE.b₂ hE.b₄ hE.b₆
  have hψsq : (2 * y + E.a₁ * x + E.a₃) ^ 2 = 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
    rw [psi_sq_identity, heq, mul_zero, zero_add]
  have hx0 : O.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hψ0 : 2 * y + E.a₁ * x + E.a₃ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hψsq
    rw [← hψsq, map_zero] at hψ2
    exact pow_ne_zero 3 hx0 hψ2.symm
  have hy : y ≠ E.negY x y := fun h' => hψ0 ((eq_negY_iff E x y).mp h')
  refine ⟨_, _, _, Point.add_self_of_Y_ne hy, ?_⟩
  have hℓ : E.slope x x y y * (2 * y + E.a₁ * x + E.a₃) =
      3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y := by
    have hden : y - E.negY x y = 2 * y + E.a₁ * x + E.a₃ := by
      rw [WeierstrassCurve.Affine.negY]; ring
    rw [slope_of_Y_ne rfl hy, hden, div_mul_cancel₀ _ hψ0]
  have hX : E.addX x x (E.slope x x y y) * (2 * y + E.a₁ * x + E.a₃) ^ 2 =
      x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈ := by
    rw [WeierstrassCurve.Affine.addX]
    linear_combination (E.slope x x y y * (2 * y + E.a₁ * x + E.a₃) +
        (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) + E.a₁ * (2 * y + E.a₁ * x + E.a₃)) * hℓ +
      dup_identity E x y - (E.b₂ + 8 * x) * heq
  have hφ := val_phi2 O hx hE.two hE.b₄ hE.b₆ hE.b₈
  have hv := congrArg O.valuation hX
  rw [map_mul, hφ, map_pow, ← map_pow, hψsq, hψ2, pow_succ (O.valuation x) 3] at hv
  exact mul_right_cancel₀ (pow_ne_zero 3 hx0) (hv.trans (mul_comm _ _))

/-- **A point far from the origin is not `2`-power torsion**: if `v(x) > 1` then
`2ⁿ • (x, y)` is affine with the same `v(x)`, so it is never `O`. -/
theorem two_pow_smul_far {x y : K} (h : E.Nonsingular x y) (hx : 1 < O.valuation x) (n : ℕ) :
    ∃ (x' y' : K) (h' : E.Nonsingular x' y'),
      ((2 ^ n : ℕ) : ℤ) • Point.some x y h = Point.some x' y' h' ∧
        O.valuation x' = O.valuation x := by
  induction n with
  | zero => exact ⟨x, y, h, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨x', y', h', hP, hv⟩ := ih
    obtain ⟨x'', y'', h'', hQ, hv'⟩ := double_far hE h' (hv ▸ hx)
    refine ⟨x'', y'', h'', ?_, hv'.trans hv⟩
    rw [show ((2 ^ (n + 1) : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) + ((2 ^ n : ℕ) : ℤ) by push_cast; ring,
      add_smul, hP, hQ]

/-- **Integrality, `x`**: an affine point killed by `2ⁿ` has `x ∈ O`. -/
theorem x_mem_of_torsion {x y : K} (h : E.Nonsingular x y) {n : ℕ}
    (hn : ((2 ^ n : ℕ) : ℤ) • Point.some x y h = 0) : x ∈ O := by
  by_contra hx
  have hx' : 1 < O.valuation x := not_le.mp (mt (O.valuation_le_one_iff x).mp hx)
  obtain ⟨x', y', h', hP, -⟩ := two_pow_smul_far hE h hx' n
  rw [hP] at hn
  cases hn

/-- **Integrality, `y`**: on the curve, `x ∈ O` forces `y ∈ O`. -/
theorem y_mem_of_x_mem {x y : K} (h : E.Equation x y) (hx : x ∈ O) : y ∈ O := by
  have hO : ∀ c : K, c ∈ O → O.valuation c ≤ 1 := fun c hc => (O.valuation_le_one_iff c).mpr hc
  have hm : ∀ c : K, O.valuation c ≤ 1 → c ∈ O := fun c hc => (O.valuation_le_one_iff c).mp hc
  have hrhs : x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ ∈ O :=
    O.add_mem _ _ (O.add_mem _ _ (O.add_mem _ _ (O.pow_mem hx 3)
      (O.mul_mem _ _ (hm _ hE.a₂) (O.pow_mem hx 2))) (O.mul_mem _ _ (hm _ hE.a₄) hx))
      (hm _ hE.a₆)
  have hlin : E.a₁ * x + E.a₃ ∈ O :=
    O.add_mem _ _ (O.mul_mem _ _ (hm _ hE.a₁) hx) (hm _ hE.a₃)
  by_contra hy
  have hyv : 1 < O.valuation y := not_le.mp (mt (O.valuation_le_one_iff y).mp hy)
  have heq : y * (y + (E.a₁ * x + E.a₃)) = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    rw [← (equation_iff _ _).mp h]; ring
  have hs : O.valuation (y + (E.a₁ * x + E.a₃)) = O.valuation y :=
    Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt (hO _ hlin) hyv)
  have h1 := congrArg O.valuation heq
  rw [map_mul, hs] at h1
  have h2 : 1 < O.valuation y * O.valuation y := one_lt_mul_of_lt_of_le hyv hyv.le
  rw [h1] at h2
  exact absurd (hO _ hrhs) (not_le.mpr h2)

/-- **Integral sums have integral slopes**: if `x₁, x₂ ∈ O` and `addX x₁ x₂ m ∈ O`, then
`m ∈ O`. -/
theorem slope_mem {x₁ x₂ m : K} (hx₁ : x₁ ∈ O) (hx₂ : x₂ ∈ O) (h : E.addX x₁ x₂ m ∈ O) :
    m ∈ O := by
  have hO : ∀ c : K, c ∈ O → O.valuation c ≤ 1 := fun c hc => (O.valuation_le_one_iff c).mpr hc
  have hm' : ∀ c : K, O.valuation c ≤ 1 → c ∈ O := fun c hc => (O.valuation_le_one_iff c).mp hc
  by_contra hm
  have hmv : 1 < O.valuation m := not_le.mp (mt (O.valuation_le_one_iff m).mp hm)
  have hsq : O.valuation m < O.valuation m ^ 2 := by
    simpa using pow_lt_pow_right₀ hmv (show 1 < 2 by norm_num)
  have hrest : O.valuation (E.a₁ * m - (E.a₂ + x₁ + x₂)) < O.valuation (m ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      calc O.valuation E.a₁ * O.valuation m ≤ 1 * O.valuation m :=
            mul_le_mul_of_nonneg_right hE.a₁ zero_le
        _ = O.valuation m := one_mul _
        _ < O.valuation m ^ 2 := hsq
    · exact lt_of_le_of_lt (hO _ (O.add_mem _ _ (O.add_mem _ _ (hm' _ hE.a₂) hx₁) hx₂))
        (lt_trans hmv hsq)
  have hX : E.addX x₁ x₂ m = m ^ 2 + (E.a₁ * m - (E.a₂ + x₁ + x₂)) := by
    rw [WeierstrassCurve.Affine.addX]; ring
  have hv : O.valuation (E.addX x₁ x₂ m) = O.valuation m ^ 2 := by
    rw [hX, Valuation.map_add_eq_of_lt_left _ hrest, map_pow]
  exact absurd (hO _ h) (by rw [hv]; exact not_le.mpr (lt_trans hmv hsq))

end Integrality

/-! ### Slopes -/

section Slopes

variable {L : Type*} [Field L] (EL : Affine L)

/-- A slope `m` with `m (x₁ - x₂) = y₁ - y₂`, `x₁ ≠ x₂`, is the chord slope. -/
theorem slope_eq_of_chord {x₁ x₂ y₁ y₂ m : L} (hx : x₁ ≠ x₂) (h : m * (x₁ - x₂) = y₁ - y₂) :
    EL.slope x₁ x₂ y₁ y₂ = m := by
  rw [slope_of_X_ne hx, ← h, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx)]

/-- **A tangent slope at a nonsingular point**: if `m (2y + a₁x + a₃) = 3x² + 2a₂x + a₄ - a₁y` at
a nonsingular `(x, y)`, then `y ≠ -y - a₁x - a₃` and `m` is the tangent slope. -/
theorem slope_eq_of_tangent {x y m : L} (h : EL.Nonsingular x y)
    (hm : m * (2 * y + EL.a₁ * x + EL.a₃) = 3 * x ^ 2 + 2 * EL.a₂ * x + EL.a₄ - EL.a₁ * y) :
    y ≠ EL.negY x y ∧ EL.slope x x y y = m := by
  have hψ : 2 * y + EL.a₁ * x + EL.a₃ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    have hn := ((nonsingular_iff' _ _).mp h).2
    rcases hn with hn | hn
    · exact hn (by linear_combination hm)
    · exact hn h0
  have hy : y ≠ EL.negY x y := fun h' => hψ ((eq_negY_iff EL x y).mp h')
  refine ⟨hy, ?_⟩
  have hden : y - EL.negY x y = 2 * y + EL.a₁ * x + EL.a₃ := by
    rw [WeierstrassCurve.Affine.negY]; ring
  rw [slope_of_Y_ne rfl hy, hden, ← hm, mul_div_cancel_right₀ _ hψ]

/-- **The secant identity**: for two points with `x₁ ≠ x₂` and chord slope `m`,
`m (y₁ + y₂ + a₁x₁ + a₃) = x₁² + x₁x₂ + x₂² + a₂(x₁ + x₂) + a₄ - a₁y₂`. -/
theorem secant_identity {x₁ x₂ y₁ y₂ m : L} (h₁ : EL.Equation x₁ y₁) (h₂ : EL.Equation x₂ y₂)
    (hx : x₁ ≠ x₂) (h : m * (x₁ - x₂) = y₁ - y₂) :
    m * (y₁ + y₂ + EL.a₁ * x₁ + EL.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + EL.a₂ * (x₁ + x₂) + EL.a₄ - EL.a₁ * y₂ := by
  have e₁ := (equation_iff' _ _).mp h₁
  have e₂ := (equation_iff' _ _).mp h₂
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  linear_combination (y₁ + y₂ + EL.a₁ * x₁ + EL.a₃) * h + e₁ - e₂

end Slopes

/-! ### The reduction map -/

/-- Integral points: `O`, or an affine point with `x ∈ O`. -/
def IsIntegralPt (O : ValuationSubring K) {W : WeierstrassCurve F} :
    (W.toAffine.baseChange K).Point → Prop
  | .zero => True
  | .some x _ _ => x ∈ O

/-- `2`-power torsion points are integral. -/
theorem isIntegralPt_of_torsion (hW : GoodModel O W) {P : (W.toAffine.baseChange K).Point}
    {n : ℕ} (hP : ((2 ^ n : ℕ) : ℤ) • P = 0) : IsIntegralPt O P := by
  rcases P with _ | ⟨x, y, h⟩
  · trivial
  · exact x_mem_of_torsion hW.bounds h hP

section Reduction

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (hW : GoodModel O W)
  (Er : WeierstrassCurve k) (ρ : O →+* L)

/-- **`ρ` reduces `W` to `Er`**: the kernel of `ρ : O →+* L` is the maximal ideal of `O`, and
`ρ` maps the `O`-form of `W` to `Er` over `L` (`ρ` need not be surjective). -/
structure IsReduction : Prop where
  /-- `ρ o = 0` iff `o` lies in the maximal ideal. -/
  ker : ∀ o : O, ρ o = 0 ↔ O.valuation (o : K) < 1
  /-- The reduction of the model is `Er` over `L`. -/
  map : (model hW).toAffine.map ρ = Er.toAffine.baseChange L

variable {hW Er ρ} (hρ : IsReduction hW Er ρ)
include hρ

/-- Elements of valuation `1` do not reduce to `0`. -/
theorem IsReduction.ne_zero {o : O} (ho : O.valuation (o : K) = 1) : ρ o ≠ 0 := by
  rw [ne_eq, hρ.ker, ho]
  exact lt_irrefl 1

/-- The reduced curve is elliptic. -/
theorem IsReduction.isElliptic : (Er.toAffine.baseChange L).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [← hρ.map, WeierstrassCurve.map_Δ]
  exact hρ.ne_zero (o := (model hW).Δ) (by
    have : (((model hW).Δ : O) : K) = algebraMap F K W.Δ :=
      (WeierstrassCurve.map_Δ (model hW) O.subtype).symm.trans
        (WeierstrassCurve.map_Δ W (algebraMap F K))
    rw [this]; exact hW.Δ)

/-- `2 ≠ 0` in `L`. -/
theorem IsReduction.two_ne_zero : (2 : L) ≠ 0 := by
  have h := hρ.ne_zero (o := 2) (by exact hW.two)
  rwa [map_ofNat] at h

/-- The reduction of an integral point is a point of the reduced curve. -/
theorem nonsingular_red {x y : K} (h : (W.toAffine.baseChange K).Nonsingular x y) (hx : x ∈ O)
    (hy : y ∈ O) :
    (Er.toAffine.baseChange L).Nonsingular (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) := by
  have := hρ.isElliptic
  refine equation_iff_nonsingular.mp ?_
  have hO : (model hW).toAffine.Equation ⟨x, hx⟩ ⟨y, hy⟩ :=
    ((map_equation (f := O.subtype) (model hW).toAffine Subtype.val_injective ⟨x, hx⟩
      ⟨y, hy⟩).mp (by exact h.1))
  have h' := hO.map ρ
  rwa [hρ.map] at h'


/-- **The reduction map** `E(K) → Ẽ(L)`: an integral affine point reduces coordinatewise, and
every other point (including `O`) goes to `O`. -/
def red : (W.toAffine.baseChange K).Point → (Er.toAffine.baseChange L).Point
  | .zero => 0
  | .some x y h =>
    if hx : x ∈ O then
      .some (ρ ⟨x, hx⟩) (ρ ⟨y, y_mem_of_x_mem hW.bounds h.1 hx⟩)
        (nonsingular_red hρ h hx (y_mem_of_x_mem hW.bounds h.1 hx))
    else 0

/-- `red O = O`. -/
theorem red_zero : red hρ 0 = 0 :=
  rfl

/-- `red` of an integral affine point. -/
theorem red_some {x y : K} (h : (W.toAffine.baseChange K).Nonsingular x y) (hx : x ∈ O) :
    red hρ (.some x y h) = .some (ρ ⟨x, hx⟩) (ρ ⟨y, y_mem_of_x_mem hW.bounds h.1 hx⟩)
      (nonsingular_red hρ h hx (y_mem_of_x_mem hW.bounds h.1 hx)) := by
  simp only [red, hx, ↓reduceDIte]

/-- Coefficients of the reduced curve are reductions of the `O`-form's. -/
theorem IsReduction.coeffs :
    (Er.toAffine.baseChange L).a₁ = ρ (model hW).a₁ ∧
      (Er.toAffine.baseChange L).a₂ = ρ (model hW).a₂ ∧
      (Er.toAffine.baseChange L).a₃ = ρ (model hW).a₃ ∧
      (Er.toAffine.baseChange L).a₄ = ρ (model hW).a₄ :=
  ⟨(congrArg WeierstrassCurve.a₁ hρ.map).symm, (congrArg WeierstrassCurve.a₂ hρ.map).symm,
    (congrArg WeierstrassCurve.a₃ hρ.map).symm, (congrArg WeierstrassCurve.a₄ hρ.map).symm⟩

/-- `ρ` commutes with `addX`. -/
theorem IsReduction.map_addX (X₁ X₂ M : O) :
    ρ ((model hW).toAffine.addX X₁ X₂ M) = (Er.toAffine.baseChange L).addX (ρ X₁) (ρ X₂) (ρ M) := by
  rw [← WeierstrassCurve.Affine.map_addX, hρ.map]

/-- `ρ` commutes with `addY`. -/
theorem IsReduction.map_addY (X₁ X₂ Y₁ M : O) :
    ρ ((model hW).toAffine.addY X₁ X₂ Y₁ M) =
      (Er.toAffine.baseChange L).addY (ρ X₁) (ρ X₂) (ρ Y₁) (ρ M) := by
  rw [← WeierstrassCurve.Affine.map_addY, hρ.map]

/-- `ρ` commutes with `negY`. -/
theorem IsReduction.map_negY (X Y : O) :
    ρ ((model hW).toAffine.negY X Y) = (Er.toAffine.baseChange L).negY (ρ X) (ρ Y) := by
  rw [← WeierstrassCurve.Affine.map_negY, hρ.map]

omit hρ in
/-- `addX` of the `O`-form is that of `W` over `K`. -/
theorem coe_model_addX (X₁ X₂ M : O) :
    (((model hW).toAffine.addX X₁ X₂ M : O) : K) = (W.toAffine.baseChange K).addX X₁ X₂ M := by
  rw [← model_map hW]
  exact (WeierstrassCurve.Affine.map_addX O.subtype X₁ X₂ M).symm

omit hρ in
/-- `addY` of the `O`-form is that of `W` over `K`. -/
theorem coe_model_addY (X₁ X₂ Y₁ M : O) :
    (((model hW).toAffine.addY X₁ X₂ Y₁ M : O) : K) =
      (W.toAffine.baseChange K).addY X₁ X₂ Y₁ M := by
  rw [← model_map hW]
  exact (WeierstrassCurve.Affine.map_addY O.subtype X₁ Y₁ X₂ M).symm

omit hρ in
/-- `negY` of the `O`-form is that of `W` over `K`. -/
theorem coe_model_negY (X Y : O) :
    (((model hW).toAffine.negY X Y : O) : K) = (W.toAffine.baseChange K).negY X Y := by
  rw [← model_map hW]
  exact (WeierstrassCurve.Affine.map_negY O.subtype X Y).symm

/-- **Reduction of a tangent-type relation**: an `O`-relation
`M (2Y + A₁X + A₃) = 3X² + 2A₂X + A₄ - A₁Y` reduces to the tangent relation on the reduced curve. -/
theorem IsReduction.tangent {X Y M : O}
    (h : M * (2 * Y + (model hW).a₁ * X + (model hW).a₃) =
      3 * X ^ 2 + 2 * (model hW).a₂ * X + (model hW).a₄ - (model hW).a₁ * Y) :
    ρ M * (2 * ρ Y + (Er.toAffine.baseChange L).a₁ * ρ X + (Er.toAffine.baseChange L).a₃) =
      3 * ρ X ^ 2 + 2 * (Er.toAffine.baseChange L).a₂ * ρ X + (Er.toAffine.baseChange L).a₄ -
        (Er.toAffine.baseChange L).a₁ * ρ Y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hρ.coeffs
  have h' := congrArg ρ h
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat] at h'
  rw [h₁, h₂, h₃, h₄]
  exact h'

/-- **The reduction map is additive on integral affine pairs with integral sum.** -/
theorem red_add_some {x₁ y₁ x₂ y₂ : K} (h₁ : (W.toAffine.baseChange K).Nonsingular x₁ y₁)
    (h₂ : (W.toAffine.baseChange K).Nonsingular x₂ y₂) (hx₁ : x₁ ∈ O) (hx₂ : x₂ ∈ O)
    (hS : IsIntegralPt O (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂)) :
    red hρ (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
      red hρ (Point.some x₁ y₁ h₁) + red hρ (Point.some x₂ y₂ h₂) := by
  have hy₁ := y_mem_of_x_mem hW.bounds h₁.1 hx₁
  have hy₂ := y_mem_of_x_mem hW.bounds h₂.1 hx₂
  rw [red_some hρ h₁ hx₁, red_some hρ h₂ hx₂]
  by_cases hxy : x₁ = x₂ ∧ y₁ = (W.toAffine.baseChange K).negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, red_zero]
    symm
    apply Point.add_of_Y_eq
    · exact congrArg ρ (Subtype.ext hxy.1)
    · rw [← hρ.map_negY]
      exact congrArg ρ (Subtype.ext (hxy.2.trans (coe_model_negY ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩).symm))
  · have hS' : (W.toAffine.baseChange K).addX x₁ x₂
        ((W.toAffine.baseChange K).slope x₁ x₂ y₁ y₂) ∈ O := by
      rw [Point.add_some hxy] at hS; exact hS
    have hm := slope_mem hW.bounds hx₁ hx₂ hS'
    rw [Point.add_some hxy, red_some hρ _ hS']
    have hn₁ := nonsingular_red hρ h₁ hx₁ hy₁
    -- the reduced slope and the non-opposite condition
    have key : ¬(ρ ⟨x₁, hx₁⟩ = ρ ⟨x₂, hx₂⟩ ∧
        ρ ⟨y₁, hy₁⟩ = (Er.toAffine.baseChange L).negY (ρ ⟨x₂, hx₂⟩) (ρ ⟨y₂, hy₂⟩)) ∧
        (Er.toAffine.baseChange L).slope (ρ ⟨x₁, hx₁⟩) (ρ ⟨x₂, hx₂⟩) (ρ ⟨y₁, hy₁⟩)
          (ρ ⟨y₂, hy₂⟩) = ρ ⟨_, hm⟩ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ = y₂ := by
          rcases Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
          · exact hy
          · exact absurd ⟨hx, hy⟩ hxy
        subst hx hy
        have hne : y₁ ≠ (W.toAffine.baseChange K).negY x₁ y₁ := fun h' => hxy ⟨rfl, h'⟩
        have hψ : 2 * y₁ + (W.toAffine.baseChange K).a₁ * x₁ + (W.toAffine.baseChange K).a₃ ≠ 0 :=
          fun h0 => hne ((eq_negY_iff _ x₁ y₁).mpr h0)
        have hK : (W.toAffine.baseChange K).slope x₁ x₁ y₁ y₁ *
            (2 * y₁ + (W.toAffine.baseChange K).a₁ * x₁ + (W.toAffine.baseChange K).a₃) =
            3 * x₁ ^ 2 + 2 * (W.toAffine.baseChange K).a₂ * x₁ + (W.toAffine.baseChange K).a₄ -
              (W.toAffine.baseChange K).a₁ * y₁ := by
          have hden : y₁ - (W.toAffine.baseChange K).negY x₁ y₁ =
              2 * y₁ + (W.toAffine.baseChange K).a₁ * x₁ + (W.toAffine.baseChange K).a₃ := by
            rw [WeierstrassCurve.Affine.negY]; ring
          rw [slope_of_Y_ne rfl hne, hden, div_mul_cancel₀ _ hψ]
        have hO : (⟨_, hm⟩ : O) * (2 * ⟨y₁, hy₁⟩ + (model hW).a₁ * ⟨x₁, hx₁⟩ + (model hW).a₃) =
            3 * ⟨x₁, hx₁⟩ ^ 2 + 2 * (model hW).a₂ * ⟨x₁, hx₁⟩ + (model hW).a₄ -
              (model hW).a₁ * ⟨y₁, hy₁⟩ := Subtype.ext (by push_cast; exact hK)
        obtain ⟨hne', hsl⟩ := slope_eq_of_tangent _ hn₁ (hρ.tangent hO)
        exact ⟨fun h' => hne' h'.2, hsl⟩
      · have hch : (W.toAffine.baseChange K).slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
          rw [slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
        have hO : (⟨_, hm⟩ : O) * (⟨x₁, hx₁⟩ - ⟨x₂, hx₂⟩) = ⟨y₁, hy₁⟩ - ⟨y₂, hy₂⟩ :=
          Subtype.ext (by push_cast; exact hch)
        have hL := congrArg ρ hO
        simp only [map_mul, map_sub] at hL
        by_cases hxL : ρ ⟨x₁, hx₁⟩ = ρ ⟨x₂, hx₂⟩
        · have hyL : ρ ⟨y₁, hy₁⟩ = ρ ⟨y₂, hy₂⟩ := by
            rw [hxL, sub_self, mul_zero] at hL
            exact (sub_eq_zero.mp hL.symm)
          have hsec := secant_identity _ h₁.1 h₂.1 hx hch
          have hsO : (⟨_, hm⟩ : O) * (⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ + (model hW).a₁ * ⟨x₁, hx₁⟩ +
              (model hW).a₃) = ⟨x₁, hx₁⟩ ^ 2 + ⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩ + ⟨x₂, hx₂⟩ ^ 2 +
              (model hW).a₂ * (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) + (model hW).a₄ -
              (model hW).a₁ * ⟨y₂, hy₂⟩ := Subtype.ext (by push_cast; exact hsec)
          have hsL := congrArg ρ hsO
          simp only [map_add, map_mul, map_sub, map_pow] at hsL
          rw [← hxL, ← hyL] at hsL
          obtain ⟨c₁, c₂, c₃, c₄⟩ := hρ.coeffs
          have htanL : ρ ⟨_, hm⟩ * (2 * ρ ⟨y₁, hy₁⟩ +
              (Er.toAffine.baseChange L).a₁ * ρ ⟨x₁, hx₁⟩ + (Er.toAffine.baseChange L).a₃) =
              3 * ρ ⟨x₁, hx₁⟩ ^ 2 + 2 * (Er.toAffine.baseChange L).a₂ * ρ ⟨x₁, hx₁⟩ +
                (Er.toAffine.baseChange L).a₄ - (Er.toAffine.baseChange L).a₁ * ρ ⟨y₁, hy₁⟩ := by
            rw [c₁, c₂, c₃, c₄]
            linear_combination hsL
          obtain ⟨hne', hsl⟩ := slope_eq_of_tangent _ hn₁ htanL
          rw [← hxL, ← hyL]
          exact ⟨fun h' => hne' h'.2, hsl⟩
        · exact ⟨fun h' => hxL h'.1, slope_eq_of_chord _ hxL hL⟩
    obtain ⟨hxy', hsl⟩ := key
    rw [Point.add_some hxy', Point.some.injEq, hsl, ← hρ.map_addX, ← hρ.map_addY]
    exact ⟨congrArg ρ (Subtype.ext (coe_model_addX (hW := hW) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨_, hm⟩).symm),
      congrArg ρ (Subtype.ext
        (coe_model_addY (hW := hW) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩ ⟨_, hm⟩).symm)⟩

/-- **The reduction map is additive on integral points with integral sum.** -/
theorem red_add {P Q : (W.toAffine.baseChange K).Point} (hP : IsIntegralPt O P)
    (hQ : IsIntegralPt O Q) (hPQ : IsIntegralPt O (P + Q)) :
    red hρ (P + Q) = red hρ P + red hρ Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show red hρ (0 + 0) = red hρ 0 + red hρ 0
    rw [add_zero, red_zero, add_zero]
  · show red hρ (0 + _) = red hρ 0 + _
    rw [zero_add, red_zero, zero_add]
  · show red hρ (_ + 0) = _ + red hρ 0
    rw [add_zero, red_zero, add_zero]
  · exact red_add_some hρ h₁ h₂ hP hQ hPQ

/-- `red` commutes with multiplication by natural numbers on `2`-power torsion. -/
theorem red_nsmul {P : (W.toAffine.baseChange K).Point} {n : ℕ}
    (hP : ((2 ^ n : ℕ) : ℤ) • P = 0) (m : ℕ) : red hρ (m • P) = m • red hρ P := by
  have htors : ∀ j : ℕ, ((2 ^ n : ℕ) : ℤ) • (j • P) = 0 := fun j => by
    rw [smul_comm, hP, smul_zero]
  induction m with
  | zero => rw [zero_smul, zero_smul, red_zero]
  | succ m ih =>
    have hsum : IsIntegralPt O (m • P + P) := by
      rw [← succ_nsmul]
      exact isIntegralPt_of_torsion hW (htors (m + 1))
    rw [succ_nsmul, succ_nsmul, red_add hρ (isIntegralPt_of_torsion hW (htors m))
      (isIntegralPt_of_torsion hW hP) hsum, ih]

/-- `red` maps `E(K)[2ⁿ]` into `Ẽ(L)[2ⁿ]`. -/
theorem red_mem_torsTwoPow {P : (W.toAffine.baseChange K).Point} {n : ℕ}
    (hP : P ∈ torsTwoPow (W.toAffine.baseChange K) n) :
    red hρ P ∈ torsTwoPow (Er.toAffine.baseChange L) n := by
  rw [mem_torsTwoPow_iff] at hP ⊢
  rw [natCast_zsmul, ← red_nsmul hρ hP, ← natCast_zsmul, hP, red_zero]

/-- **Reduction on `2ⁿ`-torsion** as a group homomorphism `E(K)[2ⁿ] →+ Ẽ(L)[2ⁿ]`. -/
def redTors (n : ℕ) :
    torsTwoPow (W.toAffine.baseChange K) n →+ torsTwoPow (Er.toAffine.baseChange L) n where
  toFun P := ⟨red hρ P, red_mem_torsTwoPow hρ P.2⟩
  map_zero' := Subtype.ext (red_zero hρ)
  map_add' P Q := Subtype.ext (red_add hρ (isIntegralPt_of_torsion hW P.2)
    (isIntegralPt_of_torsion hW Q.2) (isIntegralPt_of_torsion hW (P + Q).2))

/-- `red` of a non-integral affine point is `O`. -/
theorem red_some_of_not_mem {x y : K} (h : (W.toAffine.baseChange K).Nonsingular x y)
    (hx : x ∉ O) : red hρ (.some x y h) = 0 := by
  simp only [red, hx, ↓reduceDIte]

/-- **Equivariance**: if an `F`-algebra endomorphism `σ` of `K` preserves `O` and a `k`-algebra
endomorphism `τ` of `L` satisfies `ρ ∘ σ = τ ∘ ρ` on `O`, then `red ∘ σ = τ ∘ red` on all
points. -/
theorem red_map (σ : K →ₐ[F] K) (hσ : ∀ x, x ∈ O ↔ σ x ∈ O) (τ : L →ₐ[k] L)
    (hτ : ∀ o : O, ρ ⟨σ o, (hσ o).mp o.2⟩ = τ (ρ o)) (P : (W.toAffine.baseChange K).Point) :
    red hρ (Point.map (W' := W.toAffine) σ P) = Point.map (W' := Er.toAffine) τ (red hρ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · show red hρ (Point.map (W' := W.toAffine) σ 0) = Point.map (W' := Er.toAffine) τ (red hρ 0)
    rw [map_zero, red_zero, map_zero]
  · by_cases hx : x ∈ O
    · rw [Point.map_some, red_some hρ _ ((hσ x).mp hx), red_some hρ h hx, Point.map_some]
      have hy := y_mem_of_x_mem hW.bounds h.1 hx
      rw [Point.some.injEq]
      exact ⟨hτ ⟨x, hx⟩, hτ ⟨y, hy⟩⟩
    · rw [Point.map_some, red_some_of_not_mem hρ _ (fun h' => hx ((hσ x).mpr h')),
        red_some_of_not_mem hρ h hx, map_zero]

/-- `redTors` on underlying points. -/
theorem coe_redTors (n : ℕ) (P : torsTwoPow (W.toAffine.baseChange K) n) :
    (redTors hρ n P : (Er.toAffine.baseChange L).Point) = red hρ P :=
  rfl

/-- **Injectivity on `2ⁿ`-torsion**: the kernel of `redTors` is trivial, since an integral affine
point reduces to an affine point. -/
theorem redTors_injective (n : ℕ) : Function.Injective (redTors hρ n) := by
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  have h0 : red hρ (P : (W.toAffine.baseChange K).Point) = 0 :=
    congrArg Subtype.val hP
  apply Subtype.ext
  have hint := isIntegralPt_of_torsion hW P.2
  rcases hP' : (P : (W.toAffine.baseChange K).Point) with _ | ⟨x, y, h⟩
  · rfl
  · rw [hP'] at h0 hint
    rw [red_some hρ h hint] at h0
    cases h0

end Reduction

/-! ### Bijectivity and the Tate modules -/

section Bijective

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed K] [IsAlgClosed L]
  {hW : GoodModel O W} {Er : WeierstrassCurve k} {ρ : O →+* L} (hρ : IsReduction hW Er ρ)
include hρ

omit [IsAlgClosed K] [IsAlgClosed L] hρ in
/-- `W` over `K` is elliptic. -/
theorem GoodModel.isElliptic (hW : GoodModel O W) : (W.toAffine.baseChange K).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [show (W.toAffine.baseChange K).Δ = algebraMap F K W.Δ from WeierstrassCurve.map_Δ _ _]
  intro h0
  have := hW.Δ
  rw [h0, map_zero] at this
  exact zero_ne_one this

omit [IsAlgClosed K] [IsAlgClosed L] hρ in
/-- `2 ≠ 0` in `K`. -/
theorem GoodModel.two_ne_zero (hW : GoodModel O W) : (2 : K) ≠ 0 := by
  intro h0
  have := hW.two
  rw [h0, map_zero] at this
  exact zero_ne_one this

/-- **Reduction is bijective on `2ⁿ`-torsion**: both sides have `4ⁿ` points. -/
theorem redTors_bijective (n : ℕ) : Function.Bijective (redTors hρ n) := by
  have := hW.isElliptic
  have := hρ.isElliptic
  have hK := natCard_torsTwoPow (W.toAffine.baseChange K) hW.two_ne_zero n
  have hL := natCard_torsTwoPow (Er.toAffine.baseChange L) hρ.two_ne_zero n
  have : Finite (torsTwoPow (Er.toAffine.baseChange L) n) :=
    Nat.finite_of_card_ne_zero (by rw [hL]; positivity)
  exact (redTors_injective hρ n).bijective_of_nat_card_le (by rw [hK, hL])

/-- **`E(K)[2ⁿ] ≃+ Ẽ(L)[2ⁿ]`** by reduction. -/
def redTorsEquiv (n : ℕ) :
    torsTwoPow (W.toAffine.baseChange K) n ≃+ torsTwoPow (Er.toAffine.baseChange L) n :=
  AddEquiv.ofBijective (redTors hρ n) (redTors_bijective hρ n)

/-- `redTorsEquiv` on underlying points. -/
theorem coe_redTorsEquiv (n : ℕ) (P : torsTwoPow (W.toAffine.baseChange K) n) :
    (redTorsEquiv hρ n P : (Er.toAffine.baseChange L).Point) = red hρ P :=
  rfl

end Bijective

/-! ### Tate modules -/

section Tate

open TauCeti

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- **A compatible family of level isomorphisms `A[2ⁿ] ≃+ B[2ⁿ]` gives a `ℤ₂`-linear isomorphism
of `2`-adic Tate modules.** -/
def tateEquivOfLevels (e : ∀ n, TateModuleLevel 2 A n ≃+ TateModuleLevel 2 B n)
    (he : ∀ n x, tateModuleTransition 2 B n (e (n + 1) x) = e n (tateModuleTransition 2 A n x)) :
    TateModule 2 A ≃ₗ[ℤ_[2]] TateModule 2 B where
  toFun x := TateModule.mk (fun n => e n (TateModule.proj n x)) fun n => by
    rw [he, TateModule.proj_succ]
  invFun y := TateModule.mk (fun n => (e n).symm (TateModule.proj n y)) fun n => by
    apply (e n).injective
    rw [← he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, TateModule.proj_succ]
  left_inv x := TateModule.ext fun n => by simp [TateModule.proj_mk]
  right_inv y := TateModule.ext fun n => by simp [TateModule.proj_mk]
  map_add' x y := TateModule.ext fun n => by simp [TateModule.proj_mk, map_add]
  map_smul' a x := TateModule.ext fun n => by
    simp only [TateModule.proj_mk, TateModule.proj_smul, RingHom.id_apply]
    exact ZMod.map_smul (e n).toAddMonoidHom _ _

/-- `tateEquivOfLevels` is computed levelwise. -/
theorem proj_tateEquivOfLevels (e : ∀ n, TateModuleLevel 2 A n ≃+ TateModuleLevel 2 B n)
    (he : ∀ n x, tateModuleTransition 2 B n (e (n + 1) x) = e n (tateModuleTransition 2 A n x))
    (x : TateModule 2 A) (n : ℕ) :
    TateModule.proj n (tateEquivOfLevels e he x) = e n (TateModule.proj n x) :=
  TateModule.proj_mk _ _ n

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed K] [IsAlgClosed L]
  {hW : GoodModel O W} {Er : WeierstrassCurve k} {ρ : O →+* L} (hρ : IsReduction hW Er ρ)
include hρ

/-- Reduction commutes with the transition maps (multiplication by `2`). -/
theorem redTorsEquiv_transition (n : ℕ)
    (x : TateModuleLevel 2 (W.toAffine.baseChange K).Point (n + 1)) :
    tateModuleTransition 2 (Er.toAffine.baseChange L).Point n (redTorsEquiv hρ (n + 1) x) =
      redTorsEquiv hρ n (tateModuleTransition 2 (W.toAffine.baseChange K).Point n x) := by
  apply Subtype.ext
  rw [tateModuleTransition_apply, coe_redTorsEquiv, coe_redTorsEquiv, tateModuleTransition_apply,
    red_nsmul hρ x.2]

/-- **The `ℤ₂`-linear isomorphism `T₂(E(K)) ≃ T₂(Ẽ(L))` induced by reduction.** -/
def tateRedEquiv :
    TateModule 2 (W.toAffine.baseChange K).Point ≃ₗ[ℤ_[2]]
      TateModule 2 (Er.toAffine.baseChange L).Point :=
  tateEquivOfLevels (redTorsEquiv hρ) (redTorsEquiv_transition hρ)

/-- `tateRedEquiv` is reduction levelwise. -/
theorem coe_proj_tateRedEquiv (x : TateModule 2 (W.toAffine.baseChange K).Point) (n : ℕ) :
    (TateModule.proj n (tateRedEquiv hρ x) : (Er.toAffine.baseChange L).Point) =
      red hρ (TateModule.proj n x) := by
  rw [tateRedEquiv, proj_tateEquivOfLevels, coe_redTorsEquiv]

/-- **Equivariance on Tate modules**: `T₂(red) ∘ T₂(σ) = T₂(τ) ∘ T₂(red)`. -/
theorem tateRedEquiv_map (σ : K →ₐ[F] K) (hσ : ∀ x, x ∈ O ↔ σ x ∈ O) (τ : L →ₐ[k] L)
    (hτ : ∀ o : O, ρ ⟨σ o, (hσ o).mp o.2⟩ = τ (ρ o))
    (x : TateModule 2 (W.toAffine.baseChange K).Point) :
    tateRedEquiv hρ (TateModule.mapLinearMap (Point.map (W' := W.toAffine) σ) x) =
      TateModule.mapLinearMap (Point.map (W' := Er.toAffine) τ) (tateRedEquiv hρ x) := by
  refine TateModule.ext fun n => Subtype.ext ?_
  rw [coe_proj_tateRedEquiv, TateModule.mapLinearMap_apply, TateModule.mapLinearMap_apply,
    TateModule.proj_map, TateModule.proj_map, TateModule.levelMap_apply,
    TateModule.levelMap_apply, coe_proj_tateRedEquiv, red_map hρ σ hσ τ hτ]

end Tate

/-! ### The Frobenius case -/

section Frobenius

open TauCeti

variable {k : Type} [Field k] [Fintype k] [IsAlgClosed K] {hW : GoodModel O W}
  {Er : WeierstrassCurve k} {ρ : O →+* AlgebraicClosure k} (hρ : IsReduction hW Er ρ)
include hρ

omit [IsAlgClosed K] in
/-- **Frobenius equivariance on points**: if `σ` preserves `O` and induces `x ↦ x^q` modulo the
maximal ideal (`ρ(σ o) = ρ(o)^q`, `q = #k`), then `red ∘ σ = π ∘ red`. -/
theorem red_map_frob (σ : K →ₐ[F] K) (hσ : ∀ x, x ∈ O ↔ σ x ∈ O)
    (hfrob : ∀ o : O, ρ ⟨σ o, (hσ o).mp o.2⟩ = ρ o ^ Fintype.card k)
    (P : (W.toAffine.baseChange K).Point) :
    red hρ (Point.map (W' := W.toAffine) σ P) = frobPts k Er (red hρ P) :=
  red_map hρ σ hσ _ (fun o => (hfrob o).trans (FiniteField.frobeniusAlgHom_apply k _ _).symm) P

/-- **The Tate-module statement**: reduction gives a `ℤ₂`-linear isomorphism
`T₂(E(K)) ≃ T₂(Ẽ(k̄))` carrying `T₂(σ)` to the Frobenius `frobT`. -/
theorem exists_tateEquiv_frob (σ : K →ₐ[F] K) (hσ : ∀ x, x ∈ O ↔ σ x ∈ O)
    (hfrob : ∀ o : O, ρ ⟨σ o, (hσ o).mp o.2⟩ = ρ o ^ Fintype.card k) :
    ∃ e : TateModule 2 (W.toAffine.baseChange K).Point ≃ₗ[ℤ_[2]] T2Red k Er,
      ∀ x, e (TateModule.mapLinearMap (Point.map (W' := W.toAffine) σ) x) = frobT k Er (e x) :=
  ⟨tateRedEquiv hρ, fun x =>
    tateRedEquiv_map hρ σ hσ _ (fun o => (hfrob o).trans
      (FiniteField.frobeniusAlgHom_apply k _ _).symm) x⟩

end Frobenius

end ZInQ.Contrib.OneProof.Ms7TS
