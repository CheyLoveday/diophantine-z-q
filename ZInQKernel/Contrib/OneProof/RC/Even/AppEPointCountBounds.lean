import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Elementary point-count bounds for Weierstrass curves over `ZMod p`

* The cuspidal cubic `y² = x³` has exactly `p` points over `𝔽_p` (for every prime `p`):
  its nonsingular affine points are `(t², t³)` for `t ∈ 𝔽_p^×`, plus the point at infinity.
* Any Weierstrass curve over `𝔽_p` has at most `p² + 1` points.
* The reduction of `y² = x³ + 2ℓh·x² − 3ℓ²h²·x` at a prime `p ∣ h` is the cusp, so it has
  `p` points.
* The `2`-adic valuation of such a count is at most `log₂ (p² + 1)`.
-/

universe u

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve

namespace PointCountBounds

section General

variable {F : Type u} [CommRing F]

/-- The affine points of a Weierstrass curve inject into `Option (F × F)`. -/
def pcb_pointToOption (W : WeierstrassCurve F) : W.toAffine.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

theorem pcb_pointToOption_injective (W : WeierstrassCurve F) :
    Function.Injective (pcb_pointToOption W) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hxy <;> simp_all [pcb_pointToOption]

/-- Over a finite ring, a Weierstrass curve has finitely many points. -/
theorem pcb_finite_point [Finite F] (W : WeierstrassCurve F) : Finite W.toAffine.Point :=
  Finite.of_injective _ (pcb_pointToOption_injective W)

/-- Points are the point at infinity or nonsingular affine points. -/
def pcb_pointEquiv (W : WeierstrassCurve F) :
    W.toAffine.Point ≃ Option {q : F × F // W.toAffine.Nonsingular q.1 q.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun
    | none => .zero
    | some q => .some q.1.1 q.1.2 q.2
  left_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl

end General

section Cusp

variable (p : ℕ) [Fact p.Prime]

/-- Nonsingular points of `y² = x³` over `𝔽_p`: on the curve and `x ≠ 0`. This holds for
every prime `p`, including `p = 2, 3`. -/
theorem pcb_cusp_nonsingular_iff (x y : ZMod p) :
    (WeierstrassCurve.mk (0 : ZMod p) 0 0 0 0).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 ∧ x ≠ 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  constructor
  · rintro ⟨he, hd⟩
    have he' : y ^ 2 = x ^ 3 := by linear_combination he
    refine ⟨he', ?_⟩
    rintro rfl
    have hy : y = 0 := by
      have : y ^ 2 = 0 := by rw [he']; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    subst hy
    simp at hd
  · rintro ⟨he, hx⟩
    refine ⟨by linear_combination he, ?_⟩
    have hy : y ≠ 0 := by
      rintro rfl
      exact hx (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0) |>.mp (by rw [← he]; ring))
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    obtain ⟨h3, h2⟩ := hc
    have h3' : (3 : ZMod p) = 0 := by
      have : (3 : ZMod p) * x ^ 2 = 0 := by linear_combination -h3
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hx)
    have h2' : (2 : ZMod p) = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h2
      exact (mul_eq_zero.mp this).resolve_right hy
    exact one_ne_zero (by linear_combination h3' - h2' : (1 : ZMod p) = 0)

theorem pcb_cusp_ne_zero {x y : ZMod p}
    (h : (WeierstrassCurve.mk (0 : ZMod p) 0 0 0 0).toAffine.Nonsingular x y) :
    x ≠ 0 ∧ y ≠ 0 := by
  obtain ⟨he, hx⟩ := (pcb_cusp_nonsingular_iff p x y).mp h
  refine ⟨hx, ?_⟩
  rintro rfl
  exact hx (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0) |>.mp (by rw [← he]; ring))

/-- The parametrisation `t ↦ (t², t³)` of the nonsingular affine points of the cusp. -/
def pcb_cuspEquiv :
    (ZMod p)ˣ ≃ {q : ZMod p × ZMod p //
      (WeierstrassCurve.mk (0 : ZMod p) 0 0 0 0).toAffine.Nonsingular q.1 q.2} where
  toFun t := ⟨((t : ZMod p) ^ 2, (t : ZMod p) ^ 3),
    (pcb_cusp_nonsingular_iff p _ _).mpr ⟨by ring, pow_ne_zero _ t.ne_zero⟩⟩
  invFun q := Units.mk0 (q.1.2 / q.1.1)
    (div_ne_zero (pcb_cusp_ne_zero p q.2).2 (pcb_cusp_ne_zero p q.2).1)
  left_inv t := by
    ext
    have ht := t.ne_zero
    simp only [Units.val_mk0]
    field_simp
  right_inv q := by
    obtain ⟨⟨x, y⟩, h⟩ := q
    have hx := (pcb_cusp_ne_zero p h).1
    have he := ((pcb_cusp_nonsingular_iff p x y).mp h).1
    simp only [Units.val_mk0, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · field_simp
      linear_combination he
    · field_simp
      linear_combination y * he

end Cusp

end PointCountBounds

open PointCountBounds

/-- The cuspidal cubic `y² = x³` has exactly `p` points over `𝔽_p`. -/
theorem natCard_point_cusp (p : ℕ) [Fact p.Prime] :
    Nat.card (WeierstrassCurve.mk (0 : ZMod p) 0 0 0 0).toAffine.Point = p := by
  have _inst : Finite {q : ZMod p × ZMod p //
      (WeierstrassCurve.mk (0 : ZMod p) 0 0 0 0).toAffine.Nonsingular q.1 q.2} :=
    Subtype.finite
  rw [Nat.card_congr (pcb_pointEquiv _), Finite.card_option, ← Nat.card_congr (pcb_cuspEquiv p),
    Nat.card_units, Nat.card_zmod]
  exact Nat.sub_add_cancel (Fact.out : p.Prime).one_le

/-- Trivial upper bound: at most `p² + 1` points over `𝔽_p`. -/
theorem natCard_point_le (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) :
    Nat.card W.toAffine.Point ≤ p ^ 2 + 1 := by
  have h := Nat.card_le_card_of_injective _ (pcb_pointToOption_injective W)
  rwa [Finite.card_option, Nat.card_prod, Nat.card_zmod, ← sq] at h

/-- At a prime `p ∣ h`, the reduction of the twisted model is the cusp. -/
theorem natCard_point_ecurveTwist_of_dvd (ℓ : ℕ) (h : ℤ) (p : ℕ) [Fact p.Prime]
    (hp : (p : ℤ) ∣ h) :
    Nat.card ((⟨0, 2 * ℓ * h, 0, -3 * ℓ ^ 2 * h ^ 2, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point = p := by
  have hh : ((h : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd h p).mpr hp
  have e : ((⟨0, 2 * ℓ * h, 0, -3 * ℓ ^ 2 * h ^ 2, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))) = WeierstrassCurve.mk 0 0 0 0 0 := by
    ext <;> simp [hh]
  rw [e]
  exact natCard_point_cusp p

/-- A positive integer `n ≤ p² + 1` has `v₂(n) ≤ log₂ (p² + 1)`. -/
theorem padicValNat_two_le_log (n p : ℕ) (hn : 0 < n) (hle : n ≤ p ^ 2 + 1) :
    padicValNat 2 n ≤ Nat.log 2 (p ^ 2 + 1) := by
  have hd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  exact Nat.le_log_of_pow_le (by norm_num) ((Nat.le_of_dvd hn hd).trans hle)

/-- For the reduction of an integral model, `v₂(#W(𝔽_p)) ≤ log₂ (p² + 1)`. -/
theorem padicValNat_two_card_le (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    padicValNat 2 (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point) ≤
      Nat.log 2 (p ^ 2 + 1) := by
  have _inst : Finite (W.map (Int.castRingHom (ZMod p))).toAffine.Point := pcb_finite_point _
  have _inst2 : Nonempty (W.map (Int.castRingHom (ZMod p))).toAffine.Point := ⟨.zero⟩
  exact padicValNat_two_le_log _ p Nat.card_pos (natCard_point_le p _)

end ZInQ.Manuscript.RC.Even
