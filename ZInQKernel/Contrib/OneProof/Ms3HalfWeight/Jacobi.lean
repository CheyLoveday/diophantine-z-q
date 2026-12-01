import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Multiplier

/-!
# The quadratic characters `(t/·)` modulo `4t`

Manuscript tex 9506–9511: "The quotient of its arithmetic factor by that of `γ` is
`(c/p / d)/(c/d) = (p/d)`." The character `d ↦ (t/d)` (Jacobi symbol in the upper entry, `d > 0`
odd) is periodic modulo `4t` (`jacobiSym.mod_right`), multiplicative, and even.

PROVED here: `jacChar t` as a Dirichlet character modulo `4t`; its values at positive integers
(`jacChar_apply`); evenness (`jacChar_neg_one`); triviality on `u ≡ 1 mod 4t`
(`jacChar_one_mod`); the Legendre value `(u/p)` at `u ≡ 1 mod 4s` for `t = p s`
(`jacChar_quad`, quadratic reciprocity).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

theorem jac_unit_odd {t : ℕ} (u : ZMod (4 * t)) (hu : IsUnit u) : Odd u.val := by
  have hc := ZMod.val_coe_unit_coprime hu.unit
  rw [IsUnit.unit_spec] at hc
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  have h2 : 2 ∣ Nat.gcd u.val (4 * t) := Nat.dvd_gcd (even_iff_two_dvd.mp h)
    (Dvd.dvd.mul_right (by norm_num) _)
  rw [hc] at h2; omega

open Classical in
/-- The character `d ↦ (t/d)` modulo `4t`. -/
def jacChar (t : ℕ) : DirichletCharacter ℂ (4 * t) where
  toFun x := if IsUnit x then ((jacobiSym t x.val : ℤ) : ℂ) else 0
  map_one' := by
    have h1 : ((1 : ZMod (4 * t)).val) = 1 := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rfl
      · have : Fact (1 < 4 * t) := ⟨by omega⟩
        exact ZMod.val_one _
    simp [h1, jacobiSym.one_right]
  map_mul' := by
    intro x y
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · have hxy : IsUnit (x * y) := hx.mul hy
        simp only [hxy, hx, hy, ite_true]
        have ox := jac_unit_odd x hx
        have oy := jac_unit_odd y hy
        rw [ZMod.val_mul, ← jacobiSym.mod_right' _ (ox.mul oy),
          jacobiSym.mul_right' _ (by rintro h; simp [h] at ox) (by rintro h; simp [h] at oy)]
        push_cast; ring
      · have : ¬ IsUnit (x * y) := fun h => hy (isUnit_of_mul_isUnit_right h)
        simp [this, hy]
    · have : ¬ IsUnit (x * y) := fun h => hx (isUnit_of_mul_isUnit_left h)
      simp [this, hx]
  map_nonunit' := by
    intro x hx
    simp [hx]

theorem jacChar_of_isUnit (t : ℕ) (x : ZMod (4 * t)) (hx : IsUnit x) :
    jacChar t x = ((jacobiSym t x.val : ℤ) : ℂ) := by
  simp [jacChar, hx]

theorem jacChar_apply (t : ℕ) [NeZero t] (d : ℤ) (hd : 0 < d) (hcop : IsCoprime d (4 * t : ℤ)) :
    jacChar t (d : ZMod (4 * t)) = ((jacobiSym t d.toNat : ℤ) : ℂ) := by
  have hdn : (d : ZMod (4*t)) = ((d.toNat : ℕ) : ZMod (4 * t)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hd.le]
  have hu : IsUnit (d : ZMod (4 * t)) := by
    rw [hdn, ZMod.isUnit_iff_coprime]
    rw [← Int.toNat_of_nonneg hd.le] at hcop
    exact Nat.isCoprime_iff_coprime.mp (by exact_mod_cast hcop)
  have hodd : Odd d.toNat := by
    have := jac_unit_odd _ hu
    rw [hdn, ZMod.val_natCast] at this
    rw [Nat.odd_iff] at *
    rw [← Nat.mod_mod_of_dvd _ (show 2 ∣ 4 * t from Dvd.dvd.mul_right (by norm_num) _)]
    exact this
  rw [jacChar_of_isUnit _ _ hu, hdn, ZMod.val_natCast, ← jacobiSym.mod_right' _ hodd]

theorem jac_t_pred (t : ℕ) (ht : 0 < t) : jacobiSym t (4 * t - 1) = 1 := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ht.ne'
  have hb : Odd (4 * (2 ^ k * m) - 1) := by
    have : 0 < 2 ^ k * m := ht
    rw [Nat.odd_iff]; omega
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left]
  have h2 : jacobiSym 2 (4 * (2 ^ k * m) - 1) ^ k = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [jacobiSym.at_two hb]
      have h8 : (4 * (2 ^ k * m) - 1) % 8 = 7 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have e : 4 * (2 ^ (j + 1) * m) = 8 * (2 ^ j * m) := by rw [pow_succ]; ring
        have : 0 < 2 ^ j * m := Nat.mul_pos (by positivity) hm.pos
        rw [e]; omega
      have hb2 := Nat.odd_iff.mp hb
      rw [ZMod.χ₈_nat_eq_if_mod_eight, h8]
      simp [hb2]
  rw [h2, one_mul]
  -- odd part
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by
    rcases hm with ⟨j, rfl⟩; omega
  have hbm : jacobiSym (↑(4 * (2 ^ k * m) - 1)) m = jacobiSym (-1) m := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left (-1)]
    congr 1
    have : 0 < 2 ^ k * m := ht
    have h1 : ((4 * (2 ^ k * m) - 1 : ℕ) : ℤ) = -1 + (m : ℤ) * (4 * 2 ^ k) := by
      push_cast [show 1 ≤ 4 * (2 ^ k * m) by omega]; ring
    rw [h1, Int.add_mul_emod_self_left]
  rcases hm4 with h | h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h hb, hbm, jacobiSym.at_neg_one hm,
      ZMod.χ₄_nat_one_mod_four h]
  · have hb4 : (4 * (2 ^ k * m) - 1) % 4 = 3 := by
      have : 0 < 2 ^ k * m := ht
      omega
    rw [jacobiSym.quadratic_reciprocity_three_mod_four h hb4, hbm, jacobiSym.at_neg_one hm,
      ZMod.χ₄_nat_three_mod_four h]
    norm_num

theorem jacChar_neg_one (t : ℕ) [NeZero t] : jacChar t (-1) = 1 := by
  have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have h := jacChar_apply t (4 * t - 1) (by omega) ⟨-1, 1, by ring⟩
  have e : (((4 * t - 1 : ℤ)) : ZMod (4 * t)) = -1 := by
    push_cast
    rw [show ((4 : ZMod (4 * t)) * (t : ZMod (4 * t))) =
        ((4 * t : ℕ) : ZMod (4 * t)) by push_cast; ring,
      ZMod.natCast_self, zero_sub]
  rw [e] at h
  rw [h, show (4 * (t : ℤ) - 1).toNat = 4 * t - 1 by omega, jac_t_pred t ht]
  simp

/-- `(t/u) = 1` for `u ≡ 1 mod 4t`. -/
theorem jacChar_one_mod (t : ℕ) [NeZero t] (u : ZMod (4 * t)) (hu : u = 1) : jacChar t u = 1 := by
  subst hu; exact MulChar.map_one _

/-- For `t = p s` with `p` an odd prime, `p ∤ s`, and a unit `u` modulo `4t` with `u ≡ 1` modulo
`4s`: `(t/u) = (u/p)`. -/
theorem jacChar_quad (p s : ℕ) [NeZero s] (hp : p.Prime) (hp2 : p ≠ 2) (_hps : ¬ p ∣ s)
    (u : (ZMod (4 * (p * s)))ˣ)
    (hu : ((u : ZMod (4 * (p * s))).cast : ZMod (4 * s)) = 1) :
    haveI : NeZero (p * s) := ⟨Nat.mul_ne_zero hp.ne_zero (NeZero.ne s)⟩
    jacChar (p * s) u = ((jacobiSym ((u : ZMod (4 * (p * s))).val : ℤ) p : ℤ) : ℂ) := by
  have : NeZero (p * s) := ⟨Nat.mul_ne_zero hp.ne_zero (NeZero.ne s)⟩
  clear _hps
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  set b := (u : ZMod (4 * (p * s))).val with hbdef
  have hb : Odd b := jac_unit_odd _ u.isUnit
  have hb1 : b % (4 * s) = 1 := by
    rw [ZMod.cast_eq_val] at hu
    have hv := congrArg ZMod.val hu
    have : Fact (1 < 4 * s) := ⟨by omega⟩
    rwa [ZMod.val_natCast, ZMod.val_one] at hv
  rw [jacChar_of_isUnit _ _ u.isUnit, ← hbdef]
  push_cast
  rw [jacobiSym.mul_left]
  have hs1 : jacobiSym (s : ℤ) b = 1 := by
    rw [jacobiSym.mod_right' _ hb, hb1, jacobiSym.one_right]
  rw [hs1, mul_one, jacobiSym.quadratic_reciprocity_one_mod_four
    (by rw [← Nat.mod_mod_of_dvd b (Dvd.intro s rfl), hb1]) (hp.odd_of_ne_two hp2)]

end ZInQ.Contrib.OneProof.Ms3HalfWeight
