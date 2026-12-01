import Mathlib

/-!
# A Klein four subgroup of the points of a Weierstrass curve

For a Weierstrass curve `y² = x³ + a₂ x² + a₄ x + a₆` (`a₁ = a₃ = 0`) over a finite field, two
distinct nonsingular points `(e₁, 0)`, `(e₂, 0)` generate a subgroup of order four of the group of
points (each is its own negative, and their sum is not zero). Hence `4` divides the number of
points. This is the elementary input of `a_q ≡ q + 1 (mod 4)` for a curve with full rational
two-torsion: no reduction-of-torsion theorem is needed, since the three roots stay distinct at a
prime not dividing the discriminant.
-/

open WeierstrassCurve

namespace ZInQ.Manuscript.RC.MsO6

variable {K : Type*} [Field K] [DecidableEq K]

/-- The coordinates of a point, `none` at infinity (definition). -/
def toOpt (W : WeierstrassCurve.Affine K) : W.Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

omit [DecidableEq K] in
theorem toOpt_injective (W : WeierstrassCurve.Affine K) : Function.Injective (toOpt W) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e <;> simp_all [toOpt]

omit [DecidableEq K] in
/-- The points of a Weierstrass curve over a finite field form a finite set (PROVED). -/
theorem finite_point [Finite K] (W : WeierstrassCurve.Affine K) : Finite W.Point :=
  Finite.of_injective _ (toOpt_injective W)

omit [DecidableEq K] in
/-- A point `(e, 0)` on a curve with `a₁ = a₃ = 0` is its own negative (PROVED). -/
theorem neg_some_zero (W : WeierstrassCurve.Affine K) (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) {e : K}
    (h : W.Nonsingular e 0) : -(Affine.Point.some e 0 h) = Affine.Point.some e 0 h := by
  rw [Affine.Point.neg_some]
  simp [Affine.negY, h1, h3]

/-- A point `(e, 0)` on a curve with `a₁ = a₃ = 0` has order dividing two (PROVED). -/
theorem two_zsmul_some_zero (W : WeierstrassCurve.Affine K) (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) {e : K}
    (h : W.Nonsingular e 0) : (2 : ℤ) • (Affine.Point.some e 0 h) = 0 := by
  rw [two_zsmul]
  nth_rewrite 1 [← neg_some_zero W h1 h3 h]
  exact neg_add_cancel _

/-- The homomorphism from `ZMod 2` sending `1` to a point of order dividing two. -/
def ofTwo {A : Type*} [AddCommGroup A] (P : A) (hP : (2 : ℤ) • P = 0) : ZMod 2 →+ A :=
  ZMod.lift 2 ⟨zmultiplesHom A P, by simpa using hP⟩

/-- (PROVED) -/
theorem ofTwo_one {A : Type*} [AddCommGroup A] (P : A) (hP : (2 : ℤ) • P = 0) :
    ofTwo P hP 1 = P := by
  have h := ZMod.lift_coe 2 ⟨zmultiplesHom A P, by simpa using hP⟩ (1 : ℤ)
  simpa [ofTwo] using h

/-- Two distinct nonzero self-negative points generate a Klein four subgroup, so `4` divides
the order of any finite abelian group containing them. -/
theorem four_dvd_card_of_two_points {A : Type*} [AddCommGroup A] [Finite A] (P Q : A)
    (hP : (2 : ℤ) • P = 0) (hQ : (2 : ℤ) • Q = 0) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hPQ : P ≠ Q) :
    4 ∣ Nat.card A := by
  let F : ZMod 2 × ZMod 2 →+ A := (ofTwo P hP).coprod (ofTwo Q hQ)
  have hnegQ : -Q = Q := by
    have : Q + Q = 0 := by rw [← two_zsmul]; exact hQ
    exact neg_eq_of_add_eq_zero_right this
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [F, AddMonoidHom.coprod_apply] at h
      change ofTwo P hP 0 + ofTwo Q hQ 1 = 0 at h
      rw [map_zero, ofTwo_one, zero_add] at h
      exact absurd h hQ0
    · simp only [F, AddMonoidHom.coprod_apply] at h
      change ofTwo P hP 1 + ofTwo Q hQ 0 = 0 at h
      rw [map_zero, ofTwo_one, add_zero] at h
      exact absurd h hP0
    · simp only [F, AddMonoidHom.coprod_apply] at h
      change ofTwo P hP 1 + ofTwo Q hQ 1 = 0 at h
      rw [ofTwo_one, ofTwo_one] at h
      have : P = -Q := eq_neg_of_add_eq_zero_left h
      exact absurd (this.trans hnegQ) hPQ
  have hcard : Nat.card F.range = 4 := by
    rw [Nat.card_congr (AddMonoidHom.ofInjective hF).toEquiv.symm]
    simp
  rw [← hcard]
  exact AddSubgroup.card_addSubgroup_dvd_card F.range

/-- **Four divides the number of points** (PROVED): over a finite field, a curve with
`a₁ = a₃ = 0` and two distinct nonsingular points `(e₁, 0)`, `(e₂, 0)` has a number of points
divisible by four. -/
theorem four_dvd_card_point [Finite K] (W : WeierstrassCurve.Affine K) (h1 : W.a₁ = 0)
    (h3 : W.a₃ = 0) {e₁ e₂ : K} (he₁ : W.Nonsingular e₁ 0) (he₂ : W.Nonsingular e₂ 0)
    (hne : e₁ ≠ e₂) : 4 ∣ Nat.card W.Point := by
  have := finite_point W
  refine four_dvd_card_of_two_points (Affine.Point.some e₁ 0 he₁) (Affine.Point.some e₂ 0 he₂)
    (two_zsmul_some_zero W h1 h3 he₁) (two_zsmul_some_zero W h1 h3 he₂)
    (fun h => by cases h) (fun h => by cases h) ?_
  intro h
  exact hne (Affine.Point.some.inj h).1

end ZInQ.Manuscript.RC.MsO6
