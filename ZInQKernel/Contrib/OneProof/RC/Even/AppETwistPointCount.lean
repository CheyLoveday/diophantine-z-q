import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Point counts of quadratic twists of `y² = x³ + 2c·x² − 3c²·x` over `𝔽_q`

For a prime `q ∤ 6` and integers `c, h` prime to `q`, the reductions modulo `q` of the
integral Weierstrass models `y² = x³ + 2c·x² − 3c²·x` and of its quadratic twist by `h`
satisfy `#W_{ch}(𝔽_q) = q + 1 − (h/q)·(q + 1 − #W_c(𝔽_q))`.
-/

universe u

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve

section General

variable {F : Type u} [Field F]

/-- The affine points of a Weierstrass curve inject into `Option (F × F)`. -/
def pointToOption (W : WeierstrassCurve F) : W.toAffine.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

theorem pointToOption_injective (W : WeierstrassCurve F) :
    Function.Injective (pointToOption W) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hxy <;> simp_all [pointToOption]

/-- Over a finite field, a Weierstrass curve has finitely many points. -/
theorem finite_point [Finite F] (W : WeierstrassCurve F) : Finite W.toAffine.Point :=
  Finite.of_injective _ (pointToOption_injective W)

/-- For an elliptic curve, points are the point at infinity or affine solutions. -/
def pointEquiv (W : WeierstrassCurve F) [W.IsElliptic] :
    W.toAffine.Point ≃ Option {p : F × F // W.toAffine.Equation p.1 p.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), Affine.equation_iff_nonsingular.mpr h⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 (Affine.equation_iff_nonsingular.mp p.2)
  left_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl

variable [Fintype F] [DecidableEq F]

/-- Number of square roots of `a` in a finite field of odd characteristic. -/
theorem natCard_sqrt (hF : ringChar F ≠ 2) (a : F) :
    (Nat.card {y : F // y ^ 2 = a} : ℤ) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, ← Nat.card_eq_card_toFinset]
  rfl

/-- Point count of an elliptic curve with `a₁ = a₃ = 0` as a character sum. -/
theorem natCard_point_eq_sum (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    (Nat.card W.toAffine.Point : ℤ) =
      1 + ∑ x : F, (quadraticChar F (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) + 1) := by
  have e₁ := Nat.card_congr (pointEquiv W)
  have e₂ : Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} =
      Nat.card {p : F × F // p.2 ^ 2 = p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun p => by
      rw [Affine.equation_iff]; simp [h₁, h₃])
  have e₃ := Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    fun x y : F => y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  rw [e₁, Finite.card_option, e₂, e₃, Nat.card_sigma]
  push_cast
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => natCard_sqrt hF _

/-- Substitution `x = h·u` in a character sum. -/
theorem sum_quadraticChar_twist (f g : F → F) (h : F) (hh : h ≠ 0)
    (hfg : ∀ u, g (h * u) = h ^ 3 * f u) :
    ∑ x : F, quadraticChar F (g x) = quadraticChar F h * ∑ u : F, quadraticChar F (f u) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ h hh), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hsq := quadraticChar_sq_one hh
  show quadraticChar F (g (h * u)) = _
  rw [hfg, map_mul, map_pow]
  linear_combination quadraticChar F h * quadraticChar F (f u) * hsq

end General

section Reduction

variable {q : ℕ} [Fact q.Prime]

theorem zmod_ringChar_ne_two (hq : ¬ q ∣ 6) : ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  rintro rfl
  exact hq (by norm_num)

theorem intCast_ne_zero_of_not_dvd {a : ℤ} (ha : ¬ (q : ℤ) ∣ a) : (a : ZMod q) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem zmod_two_ne_zero (hq : ¬ q ∣ 6) : (2 : ZMod q) ≠ 0 := by
  have : ¬ (q : ℤ) ∣ 2 := fun h =>
    hq (dvd_trans (Int.natCast_dvd_natCast.mp (by exact_mod_cast h)) (by norm_num))
  exact_mod_cast intCast_ne_zero_of_not_dvd this

theorem zmod_three_ne_zero (hq : ¬ q ∣ 6) : (3 : ZMod q) ≠ 0 := by
  have : ¬ (q : ℤ) ∣ 3 := fun h =>
    hq (dvd_trans (Int.natCast_dvd_natCast.mp (by exact_mod_cast h)) (by norm_num))
  exact_mod_cast intCast_ne_zero_of_not_dvd this

/-- The discriminant of `y² = x³ + a₂x² + a₄x`. -/
theorem Δ_model {R : Type u} [CommRing R] (a₂ a₄ : R) :
    (⟨0, a₂, 0, a₄, 0⟩ : WeierstrassCurve R).Δ = 16 * a₄ ^ 2 * (a₂ ^ 2 - 4 * a₄) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The reduction of the model `W_c` is elliptic. -/
theorem isElliptic_model (hq : ¬ q ∣ 6) (c : ℤ) (hc : ¬ (q : ℤ) ∣ c) :
    ((⟨0, 2 * c, 0, -3 * c ^ 2, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod q))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, Δ_model]
  refine IsUnit.mk0 _ ?_
  have h2 := zmod_two_ne_zero hq
  have h3 := zmod_three_ne_zero hq
  have hc' := intCast_ne_zero_of_not_dvd hc
  have : ((16 * (-3 * c ^ 2) ^ 2 * ((2 * c) ^ 2 - 4 * (-3 * c ^ 2)) : ℤ) : ZMod q) =
      (2 : ZMod q) ^ 8 * 3 ^ 2 * (c : ZMod q) ^ 6 := by
    push_cast; ring
  rw [eq_intCast, this]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) (pow_ne_zero _ hc')

/-- Point count of the reduction of `W_c` as a character sum. -/
theorem natCard_point_model (hq : ¬ q ∣ 6) (c : ℤ) (hc : ¬ (q : ℤ) ∣ c) :
    (Nat.card ((⟨0, 2 * c, 0, -3 * c ^ 2, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) =
      1 + ∑ x : ZMod q, (quadraticChar (ZMod q)
        (x ^ 3 + 2 * (c : ZMod q) * x ^ 2 + -3 * (c : ZMod q) ^ 2 * x) + 1) := by
  have hell := isElliptic_model hq c hc
  rw [natCard_point_eq_sum (zmod_ringChar_ne_two hq) _ (by simp) (by simp)]
  simp

theorem natCard_point_twist (hq : ¬ q ∣ 6) (c h : ℤ)
    (hc : ¬ (q : ℤ) ∣ c) (hh : ¬ (q : ℤ) ∣ h) :
    (Nat.card ((⟨0, 2 * (c * h), 0, -3 * (c * h) ^ 2, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) =
      q + 1 - legendreSym q h *
        ((q : ℤ) + 1 - Nat.card ((⟨0, 2 * c, 0, -3 * c ^ 2, 0⟩ : WeierstrassCurve ℤ).map
          (Int.castRingHom (ZMod q))).toAffine.Point) := by
  have hch : ¬ (q : ℤ) ∣ c * h := fun hd =>
    ((Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : q.Prime))).dvd_or_dvd hd).elim
      hc hh
  rw [natCard_point_model hq _ hch, natCard_point_model hq _ hc]
  have hh' := intCast_ne_zero_of_not_dvd hh
  have key := sum_quadraticChar_twist
    (fun u : ZMod q => u ^ 3 + 2 * (c : ZMod q) * u ^ 2 + -3 * (c : ZMod q) ^ 2 * u)
    (fun x : ZMod q => x ^ 3 + 2 * ((c * h : ℤ) : ZMod q) * x ^ 2 +
      -3 * ((c * h : ℤ) : ZMod q) ^ 2 * x) (h : ZMod q) hh' (fun u => by push_cast; ring)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one] at key ⊢
  rw [key]
  simp only [legendreSym]
  ring

theorem natCard_point_ecurveTwist (hq : ¬ q ∣ 6) (ℓ : ℕ) (h : ℤ)
    (hℓ : ¬ q ∣ ℓ) (hh : ¬ (q : ℤ) ∣ h) :
    (Nat.card ((⟨0, 2 * ℓ * h, 0, -3 * (ℓ : ℤ) ^ 2 * h ^ 2, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) =
      q + 1 - legendreSym q h *
        ((q : ℤ) + 1 - Nat.card ((⟨0, 2 * ℓ, 0, -3 * (ℓ : ℤ) ^ 2, 0⟩ : WeierstrassCurve ℤ).map
          (Int.castRingHom (ZMod q))).toAffine.Point) := by
  have e : (⟨0, 2 * ℓ * h, 0, -3 * (ℓ : ℤ) ^ 2 * h ^ 2, 0⟩ : WeierstrassCurve ℤ) =
      ⟨0, 2 * ((ℓ : ℤ) * h), 0, -3 * ((ℓ : ℤ) * h) ^ 2, 0⟩ := by
    congr 1 <;> ring
  rw [e]
  exact natCard_point_twist hq ℓ h (fun hd => hℓ (Int.natCast_dvd_natCast.mp hd)) hh

/-- The reduction of any integral Weierstrass model has a positive number of points. -/
theorem natCard_point_pos (W : WeierstrassCurve ℤ) :
    0 < Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point := by
  have hfin := finite_point (W.map (Int.castRingHom (ZMod q)))
  have hne : Nonempty (W.map (Int.castRingHom (ZMod q))).toAffine.Point := ⟨.zero⟩
  exact Nat.card_pos

end Reduction

end ZInQ.Manuscript.RC.Even
