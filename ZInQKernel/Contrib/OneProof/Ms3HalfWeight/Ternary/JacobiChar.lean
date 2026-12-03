import Mathlib

/-!
# The Jacobi symbol `(a/·)` as an even Dirichlet character modulo `4a`

For `a ≥ 1`, `n ↦ (a/n)` on residues prime to `4a` is a Dirichlet character modulo `4a`
(`jacobiChar`, `jacobiChar_natCast`): it is multiplicative in `n` and depends only on `n mod 4a`
for odd `n` (`jacobiSym.mod_right'`). It is even (`jacobiChar_neg_one`):
`(a / 4a - 1) = 1`, by the supplementary law at `2` and quadratic reciprocity
(`jacobiSym_four_mul_sub_one`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

theorem odd_of_coprime_four_mul {a n : ℕ} (h : Nat.Coprime n (4 * a)) : Odd n := by
  rw [Nat.odd_iff]
  by_contra h2
  have h2' : 2 ∣ n := by omega
  have := Nat.dvd_gcd h2' (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) a)
  rw [Nat.Coprime.gcd_eq_one h] at this
  omega

theorem jacobiSym_ne_zero_of_coprime {a n : ℕ} (h : Nat.Coprime n (4 * a)) :
    jacobiSym a n ≠ 0 := by
  intro h0
  rw [jacobiSym.eq_zero_iff] at h0
  apply h0.2
  rw [Int.gcd_natCast_natCast]
  exact Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (dvd_mul_left a 4) h)

/-- **`(a / 4a - 1) = 1` for `a ≥ 1`.** -/
theorem jacobiSym_four_mul_sub_one {a : ℕ} (ha : 0 < a) : jacobiSym a (4 * a - 1) = 1 := by
  obtain ⟨k, a', ha', rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hpos : 0 < 2 ^ k * a' := ha
  set b := 4 * (2 ^ k * a') - 1 with hbdef
  have hb : Odd b := by rw [Nat.odd_iff]; omega
  have hb4 : b % 4 = 3 := by omega
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left]
  have h2 : jacobiSym 2 b ^ k = 1 := by
    rcases k with _ | k
    · rw [pow_zero]
    · rw [jacobiSym.at_two hb, ZMod.χ₈_nat_eq_if_mod_eight]
      have hc : 0 < 2 ^ k * a' := by
        have : 2 ^ (k + 1) * a' = 2 * (2 ^ k * a') := by ring
        omega
      have h8 : b % 8 = 7 := by
        have : 4 * (2 ^ (k + 1) * a') = 8 * (2 ^ k * a') := by ring
        omega
      have h2' : b % 2 ≠ 0 := by omega
      simp [h8, h2']
  have h3 : jacobiSym a' b = 1 := by
    rw [jacobiSym.quadratic_reciprocity' ha' hb]
    have hq : qrSign b a' = ZMod.χ₄ a' := by
      unfold qrSign
      rw [ZMod.χ₄_nat_three_mod_four hb4]
      exact jacobiSym.at_neg_one ha'
    have hJ : jacobiSym b a' = ZMod.χ₄ a' := by
      rw [← jacobiSym.at_neg_one ha']
      apply jacobiSym.mod_left'
      apply Int.ModEq.eq
      apply (Int.modEq_iff_dvd).2
      refine ⟨-(4 * 2 ^ k), ?_⟩
      have : ((b : ℕ) : ℤ) = 4 * (2 ^ k * a') - 1 := by
        rw [hbdef]; push_cast [Nat.one_le_iff_ne_zero.2 (by omega : 4 * (2 ^ k * a') ≠ 0)]; ring
      rw [this]; ring
    rw [hq, hJ]
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    have ho : a' % 2 = 1 := Nat.odd_iff.1 ha'
    simp only [ho, one_ne_zero, ↓reduceIte]
    split_ifs <;> norm_num
  rw [h2, h3, one_mul]

variable (a : ℕ) [NeZero a]

omit [NeZero a] in
theorem coprime_val_of_unit (u : (ZMod (4 * a))ˣ) : Nat.Coprime (u : ZMod (4 * a)).val (4 * a) :=
  ZMod.val_coe_unit_coprime u

/-- The Jacobi symbol `(a/·)` on `(ℤ/4a)ˣ`. -/
def jacobiUnitChar : (ZMod (4 * a))ˣ →* ℂˣ where
  toFun u := Units.mk0 ((jacobiSym a (u : ZMod (4 * a)).val : ℤ) : ℂ)
    (by exact_mod_cast jacobiSym_ne_zero_of_coprime (coprime_val_of_unit a u))
  map_one' := by
    have _ : Fact (1 < 4 * a) := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne a); omega⟩
    ext
    simp [ZMod.val_one, jacobiSym.one_right]
  map_mul' u v := by
    ext
    simp only [Units.val_mul, Units.val_mk0, ZMod.val_mul]
    have hu := odd_of_coprime_four_mul (coprime_val_of_unit a u)
    have hv := odd_of_coprime_four_mul (coprime_val_of_unit a v)
    have _ : NeZero (u : ZMod (4 * a)).val := ⟨hu.pos.ne'⟩
    have _ : NeZero (v : ZMod (4 * a)).val := ⟨hv.pos.ne'⟩
    rw [← jacobiSym.mod_right' a (hu.mul hv), jacobiSym.mul_right]
    push_cast
    ring

/-- **The Jacobi symbol `(a/·)` as a Dirichlet character modulo `4a`.** -/
def jacobiChar : DirichletCharacter ℂ (4 * a) := MulChar.ofUnitHom (jacobiUnitChar a)

theorem jacobiChar_natCast (n : ℕ) (hn : Nat.Coprime n (4 * a)) :
    jacobiChar a (n : ZMod (4 * a)) = ((jacobiSym a n : ℤ) : ℂ) := by
  have h := MulChar.ofUnitHom_coe (jacobiUnitChar a) (ZMod.unitOfCoprime n hn)
  rw [ZMod.coe_unitOfCoprime] at h
  unfold jacobiChar
  rw [h]
  simp only [jacobiUnitChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
    ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  rw [← jacobiSym.mod_right' a (odd_of_coprime_four_mul hn)]

/-- **`(a/·)` is even.** -/
theorem jacobiChar_neg_one : jacobiChar a (-1) = 1 := by
  have h := MulChar.ofUnitHom_coe (jacobiUnitChar a) (-1)
  rw [Units.val_neg, Units.val_one] at h
  unfold jacobiChar
  rw [h]
  simp only [jacobiUnitChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_neg,
    Units.val_one]
  have _ : Fact (1 < 4 * a) := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne a); omega⟩
  have hval : (-1 : ZMod (4 * a)).val = 4 * a - 1 := by
    have h4 : 4 * a = (4 * a - 1) + 1 := by have := Nat.pos_of_ne_zero (NeZero.ne a); omega
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]
  rw [hval, jacobiSym_four_mul_sub_one (Nat.pos_of_ne_zero (NeZero.ne a))]
  simp

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
