import ZInQKernel.Contrib.OneProof.Ms7E13.Descent.Halving

/-!
# Lane E13: the two-primary rational torsion of `y² = x(x − m)(x + 3m)`

For `m ∈ ℚ`, `m ≠ 0`, let `W` be a Weierstrass curve over `ℚ` of split form
`y² = x(x − m)(x + 3m)` (roots `0`, `m`, `−3m`). By the halving criterion (`Descent.Halving`):

* `halvable_two_torsion` (PROVED): of the three rational two-torsion points only `(m, 0)` can be
  a double: `(0, 0)` would make `−m` and `3m` squares, hence `−3` a square; `(−3m, 0)` would make
  `−3m` and `−4m` squares, hence `3` a square;
* `four_smul_of_eight_smul` (PROVED): there is no rational point of order eight: a point `Q`
  with `2Q = (m, 0)` has `x(Q) ∈ {3m, −m}` (duplication formula), and `Q` is not a double,
  since `3m, 6m` squares would make `2` a square and `−2m, 2m` squares would make `−1` one;
* `four_smul_eq_zero_of_mem` (PROVED): the two-primary part `W(ℚ)[2^∞]` is killed by `4`;
* `card_primaryComponent_two_le_eight` (PROVED): `W(ℚ)[2^∞]` is finite of order at most `8`,
  as an extension of a subgroup of `{0, (m, 0)}` by a subgroup of the two-torsion
  `{0, (0, 0), (m, 0), (−3m, 0)}`;
* `padicValNat_card_primaryComponent_two_le_three` (PROVED): its two-adic length is at most `3`.

Kinds: definitions and PROVED. No printed input.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E13.Descent

open WeierstrassCurve WeierstrassCurve.Affine

/-- A rational square is never a prime times a nonzero rational square (`√p ∉ ℚ`).
Kind: PROVED. -/
theorem mul_self_ne_prime_mul_mul_self {p : ℕ} [hp : Fact p.Prime] {a c : ℚ} (ha : a ≠ 0) :
    c * c ≠ (p : ℚ) * (a * a) := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hc : c ≠ 0 := by
    rintro rfl
    have : (p : ℚ) * (a * a) ≠ 0 := mul_ne_zero hp0 (mul_ne_zero ha ha)
    exact this (by rw [← h]; ring)
  have h1 := congrArg (padicValRat p) h
  rw [padicValRat.mul hc hc, padicValRat.mul hp0 (mul_ne_zero ha ha), padicValRat.mul ha ha,
    padicValRat.self hp.out.one_lt] at h1
  omega

variable {W : WeierstrassCurve ℚ} {m : ℚ}

/-- **Only `(m, 0)` is halvable.** If an affine two-torsion point `T = (x, y)` is a double
`Q + Q`, then `x = m` and `y = 0`. Kind: PROVED. -/
theorem halvable_two_torsion (hW : IsSplit W 0 m (-3 * m)) (hm : m ≠ 0) (Q : W.toAffine.Point)
    {x y : ℚ} {h : W.toAffine.Nonsingular x y} (hQ : Q + Q = .some x y h)
    (hT : (Affine.Point.some x y h : W.toAffine.Point) + .some x y h = 0) : x = m ∧ y = 0 := by
  obtain ⟨hy, hroot⟩ := two_torsion_root hW hT
  refine ⟨?_, hy⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := sub_isSquare_of_add_self hW Q hQ
  have hm2 : 0 < m ^ 2 := by positivity
  rcases mul_eq_zero.mp hroot with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · -- `x = 0`: `−m = b²`, `3m = c²`, so `(bc)² = −3m² < 0`.
      have hx : x = 0 := by linarith
      subst hx
      have : (b * b) * (c * c) = -3 * m ^ 2 := by rw [← hb, ← hc]; ring
      nlinarith [mul_self_nonneg (b * c)]
    · linarith
  · -- `x = −3m`: `−3m = a²`, `−4m = b²`, so `a² = 3 (b/2)²`.
    have hx : x = -3 * m := by linarith
    subst hx
    exfalso
    have hb0 : b / 2 ≠ 0 := by
      intro h0
      have : b = 0 := by linarith [div_eq_zero_iff.mp h0 |>.resolve_right two_ne_zero]
      apply hm
      nlinarith [hb, this]
    have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply mul_self_ne_prime_mul_mul_self (p := 3) hb0 (c := a)
    push_cast
    nlinarith [ha, hb]

/-- `4 • R = (R + R) + (R + R)`. Kind: PROVED. -/
theorem four_smul_eq {G : Type*} [AddCommGroup G] (R : G) : 4 • R = (R + R) + (R + R) := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, two_nsmul]

/-- `8 • R = ((R + R) + (R + R)) + ((R + R) + (R + R))`. Kind: PROVED. -/
theorem eight_smul_eq {G : Type*} [AddCommGroup G] (R : G) :
    8 • R = ((R + R) + (R + R)) + ((R + R) + (R + R)) := by
  rw [show (8 : ℕ) = 4 + 4 by rfl, add_nsmul, four_smul_eq]

/-- **No rational point of order eight.** If `8 • R = 0` then `4 • R = 0`. Kind: PROVED. -/
theorem four_smul_of_eight_smul (hW : IsSplit W 0 m (-3 * m)) (hm : m ≠ 0)
    (R : W.toAffine.Point) (h8 : 8 • R = 0) : 4 • R = 0 := by
  by_contra h4
  rw [four_smul_eq] at h4
  rw [eight_smul_eq] at h8
  -- `T = 2Q`, `Q = 2R`.
  rcases hTdef : (R + R) + (R + R) with _ | ⟨xT, yT, hT⟩
  · exact h4 hTdef
  rw [hTdef] at h8
  obtain ⟨hxT, -⟩ := halvable_two_torsion hW hm (R + R) hTdef h8
  rcases hQdef : R + R with _ | ⟨xQ, yQ, hQ⟩
  · rw [hQdef] at hTdef
    exact Affine.Point.some_ne_zero hT (by rw [← hTdef]; rfl)
  rw [hQdef] at hTdef
  by_cases hy : yQ = W.toAffine.negY xQ yQ
  · rw [Affine.Point.add_self_of_Y_eq hy] at hTdef
    exact Affine.Point.some_ne_zero hT hTdef.symm
  rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.some.injEq] at hTdef
  have hdup := x_two_smul_sub hW.swap₁₂ hQ.1 hy
  rw [hTdef.1, hxT, sub_self] at hdup
  have hy0 : yQ ≠ 0 := by
    intro h0
    apply hy
    rw [hW.negY_eq, h0, neg_zero]
  have hN : (xQ - m) ^ 2 - (m - 0) * (m - -3 * m) = 0 := by
    have h2 := (pow_eq_zero_iff two_ne_zero).mp hdup.symm
    rcases div_eq_zero_iff.mp h2 with h | h
    · exact h
    · exact absurd h (mul_ne_zero two_ne_zero hy0)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := sub_isSquare_of_add_self hW R hQdef
  have hm2 : 0 < m ^ 2 := by positivity
  have hfac : (xQ - 3 * m) * (xQ + m) = 0 := by linear_combination hN
  rcases mul_eq_zero.mp hfac with h1 | h2
  · -- `x(Q) = 3m`: `3m = a²`, `6m = c²`, so `c² = 2a²`.
    have hx : xQ = 3 * m := by linarith
    subst hx
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hm
      linarith
    have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply mul_self_ne_prime_mul_mul_self (p := 2) ha0 (c := c)
    push_cast
    linarith
  · -- `x(Q) = −m`: `−2m = b²`, `2m = c²`, so `(bc)² = −4m² < 0`.
    have hx : xQ = -m := by linarith
    subst hx
    have : (b * b) * (c * c) = -4 * m ^ 2 := by rw [← hb, ← hc]; ring
    nlinarith [mul_self_nonneg (b * c)]

/-- **The two-primary part is killed by four.** Kind: PROVED. -/
theorem four_smul_eq_zero_of_mem (hW : IsSplit W 0 m (-3 * m)) (hm : m ≠ 0)
    {P : W.toAffine.Point} (hP : P ∈ AddCommGroup.primaryComponent W.toAffine.Point 2) :
    4 • P = 0 := by
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hP
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk2 : k ≤ 2
    · have h4 : (4 : ℕ) = 2 ^ (2 - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk2]
        rfl
      rw [h4, mul_nsmul', hk, nsmul_zero]
    · have h8 : 8 • (2 ^ (k - 3) • P) = 0 := by
        rw [← mul_nsmul', show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add,
          Nat.add_sub_cancel' (by omega : 3 ≤ k), hk]
      have h4 := four_smul_of_eight_smul hW hm _ h8
      apply ih (k - 1) (by omega)
      rw [← h4, ← mul_nsmul', show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
      congr 2
      omega

/-- The coordinates of a point, `none` at infinity. Kind: definition. -/
def coords : W.toAffine.Point → Option (ℚ × ℚ)
  | .zero => none
  | .some x y _ => some (x, y)

/-- The coordinates determine the point. Kind: PROVED. -/
theorem coords_injective : Function.Injective (coords (W := W)) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) H <;> simp only [coords, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at H
  · rfl
  · obtain ⟨rfl, rfl⟩ := H
    rfl

/-- The doubling endomorphism of a subgroup. Kind: definition. -/
def doubleHom {G : Type*} [AddCommGroup G] (A : AddSubgroup G) : A →+ A where
  toFun a := a + a
  map_zero' := by simp
  map_add' a b := by abel

/-- **The two-primary rational torsion is finite of order at most eight.** Kind: PROVED. -/
theorem card_primaryComponent_two_le_eight (hW : IsSplit W 0 m (-3 * m)) (hm : m ≠ 0) :
    Finite (AddCommGroup.primaryComponent W.toAffine.Point 2) ∧
      0 < Nat.card (AddCommGroup.primaryComponent W.toAffine.Point 2) ∧
        Nat.card (AddCommGroup.primaryComponent W.toAffine.Point 2) ≤ 8 := by
  set A := AddCommGroup.primaryComponent W.toAffine.Point 2
  set f := doubleHom A
  -- The kernel: two-torsion points.
  set S4 : Finset (Option (ℚ × ℚ)) := {none, some (0, 0), some (m, 0), some (-3 * m, 0)}
  have hker : ∀ a : f.ker, coords ((a : A) : W.toAffine.Point) ∈ S4 := by
    rintro ⟨⟨P, hPA⟩, hPk⟩
    have h2 : P + P = 0 := by
      have := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hPk)
      exact this
    rcases P with _ | ⟨x, y, h⟩
    · simp [S4, coords]
    · obtain ⟨hy, hroot⟩ := two_torsion_root hW h2
      subst hy
      have : x = 0 ∨ x = m ∨ x = -3 * m := by
        rcases mul_eq_zero.mp hroot with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · left; linarith
          · right; left; linarith
        · right; right; linarith
      rcases this with rfl | rfl | rfl <;> simp [S4, coords]
  set S2 : Finset (Option (ℚ × ℚ)) := {none, some (m, 0)}
  have hran : ∀ b : f.range, coords ((b : A) : W.toAffine.Point) ∈ S2 := by
    rintro ⟨⟨P, hPA⟩, hPr⟩
    obtain ⟨⟨R, hRA⟩, hR⟩ := AddMonoidHom.mem_range.mp hPr
    have hRR : R + R = P := congrArg Subtype.val hR
    have h4 := four_smul_eq_zero_of_mem hW hm hRA
    rw [four_smul_eq, hRR] at h4
    rcases P with _ | ⟨x, y, h⟩
    · simp [S2, coords]
    · obtain ⟨rfl, rfl⟩ := halvable_two_torsion hW hm R hRR h4
      simp [S2, coords]
  have hinjK : Function.Injective (fun a : f.ker => (⟨_, hker a⟩ : S4)) := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.val_injective (Subtype.val_injective (coords_injective this))
  have hinjR : Function.Injective (fun b : f.range => (⟨_, hran b⟩ : S2)) := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.val_injective (Subtype.val_injective (coords_injective this))
  have hS4 : Nat.card S4 ≤ 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_four
  have hS2 : Nat.card S2 ≤ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_two
  have hK := Nat.card_le_card_of_injective _ hinjK
  have hR := Nat.card_le_card_of_injective _ hinjR
  have : Finite f.ker := Finite.of_injective _ hinjK
  have : Finite f.range := Finite.of_injective _ hinjR
  have hK0 : 0 < Nat.card f.ker := Nat.card_pos
  have hR0 : 0 < Nat.card f.range := Nat.card_pos
  have hcard : Nat.card A = Nat.card f.range * Nat.card f.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
  have hpos : 0 < Nat.card A := by rw [hcard]; positivity
  refine ⟨Nat.finite_of_card_ne_zero hpos.ne', hpos, ?_⟩
  rw [hcard]
  calc Nat.card f.range * Nat.card f.ker ≤ 2 * 4 := Nat.mul_le_mul (hR.trans hS2) (hK.trans hS4)
    _ = 8 := rfl

/-- **The two-adic length of `W(ℚ)[2^∞]` is at most three.** Kind: PROVED. -/
theorem padicValNat_card_primaryComponent_two_le_three (hW : IsSplit W 0 m (-3 * m))
    (hm : m ≠ 0) :
    Finite (AddCommGroup.primaryComponent W.toAffine.Point 2) ∧
      padicValNat 2 (Nat.card (AddCommGroup.primaryComponent W.toAffine.Point 2)) ≤ 3 := by
  obtain ⟨hfin, hpos, h8⟩ := card_primaryComponent_two_le_eight hW hm
  refine ⟨hfin, ?_⟩
  have h1 : 2 ^ padicValNat 2 (Nat.card (AddCommGroup.primaryComponent W.toAffine.Point 2)) ≤
      8 := le_trans (Nat.le_of_dvd hpos pow_padicValNat_dvd) h8
  by_contra hc
  have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (not_le.mp hc)
  have h16 : (2 : ℕ) ^ (3 + 1) = 16 := by norm_num
  omega

end ZInQ.Contrib.OneProof.Ms7E13.Descent
