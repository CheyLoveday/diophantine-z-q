import Mathlib

/-! Infinitely many primes at which a negative integer is not a square: the Jacobi symbol of `-m`
at `4m - 1` is `-1`, and Dirichlet's theorem gives primes in that class modulo `4m`. -/

namespace ZInQ.Manuscript.RC.CMBranch

theorem chi4_eq_neg_one_pow {n : ℕ} (hn : Odd n) : ZMod.χ₄ (n : ZMod 4) = (-1) ^ (n / 2) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have hn2 := Nat.odd_iff.mp hn
  split_ifs with h0 h1
  · omega
  · have : n / 2 % 2 = 0 := by omega
    rw [← Nat.div_add_mod (n / 2) 2, this, add_zero, pow_mul]
    simp
  · have : n / 2 % 2 = 1 := by omega
    rw [← Nat.div_add_mod (n / 2) 2, this, pow_add, pow_mul]
    simp

/-- **The Jacobi symbol of `-m` at `4m - 1` is `-1`.** -/
theorem jacobiSym_neg_at_four_mul_sub_one {m : ℕ} (hm : 0 < m) :
    jacobiSym (-(m : ℤ)) (4 * m - 1) = -1 := by
  set b := 4 * m - 1 with hb
  have hbodd : Odd b := by rw [Nat.odd_iff]; omega
  have hb4 : b % 4 = 3 := by omega
  obtain ⟨k, m₁, hm₁, hmk⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hχ : ZMod.χ₄ (b : ZMod 4) = -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  rw [jacobiSym.neg _ hbodd, hχ]
  have hcast : (m : ℤ) = 2 ^ k * m₁ := by rw [hmk]; push_cast; ring
  rw [hcast, jacobiSym.mul_left, jacobiSym.pow_left]
  -- the power of two
  have h2 : jacobiSym 2 b ^ k = 1 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, pow_zero]
    · have hm2 : 2 ∣ m := by
        rw [hmk]
        exact Dvd.dvd.mul_right (dvd_pow_self 2 hk.ne') _
      have hb8 : b % 8 = 7 := by omega
      have hχ8 : ZMod.χ₈ (b : ZMod 8) = 1 := by
        rw [ZMod.χ₈_nat_eq_if_mod_eight]
        split_ifs <;> omega
      rw [jacobiSym.at_two hbodd, hχ8, one_pow]
  -- the odd part, by reciprocity
  have hodd : jacobiSym (m₁ : ℤ) b = 1 := by
    rw [jacobiSym.quadratic_reciprocity' hm₁ hbodd]
    have hmod : (b : ℤ) % m₁ = (-1) % m₁ := by
      have hdvd : (m₁ : ℤ) ∣ (b : ℤ) - (-1) := by
        have : ((b : ℕ) : ℤ) = 4 * m - 1 := by rw [hb]; push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * m)]; ring
        rw [this, hcast]
        exact ⟨4 * 2 ^ k, by ring⟩
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hm₁, qrSign.neg_one_pow hbodd hm₁,
      chi4_eq_neg_one_pow hm₁]
    have hb2 : Odd (b / 2) := Nat.odd_iff.mpr (by omega)
    rw [pow_mul, hb2.neg_one_pow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [h2, hodd]
  norm_num

/-- **Supply of auxiliary primes.** A negative integer is a nonsquare modulo infinitely many odd
primes. -/
theorem exists_prime_nonsquare {d : ℤ} (hd : d < 0) (n : ℕ) :
    ∃ ℓ > n, ℓ.Prime ∧ ℓ ≠ 2 ∧ ∀ x : ZMod ℓ, x ^ 2 ≠ (d : ZMod ℓ) := by
  set m := d.natAbs with hm
  have hm0 : 0 < m := Int.natAbs_pos.mpr hd.ne
  have hdm : d = -(m : ℤ) := by
    rw [hm, Int.natCast_natAbs, abs_of_neg hd, neg_neg]
  have : NeZero (4 * m) := ⟨by omega⟩
  have hunit : IsUnit ((4 * m - 1 : ℕ) : ZMod (4 * m)) := by
    rw [ZMod.isUnit_iff_coprime]
    have h : Nat.Coprime (4 * m - 1) (4 * m - 1 + 1) := by
      rw [Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    rwa [show 4 * m - 1 + 1 = 4 * m by omega] at h
  obtain ⟨ℓ, hℓn, hℓp, hℓmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (max n 2)
  have hℓ2 : ℓ ≠ 2 := by
    intro h
    rw [h] at hℓn
    exact absurd hℓn (by simp)
  have : Fact ℓ.Prime := ⟨hℓp⟩
  refine ⟨ℓ, lt_of_le_of_lt (le_max_left _ _) hℓn, hℓp, hℓ2, ?_⟩
  have hℓodd : Odd ℓ := hℓp.odd_of_ne_two hℓ2
  have hbodd : Odd (4 * m - 1) := by rw [Nat.odd_iff]; omega
  have hmodeq : ℓ % (4 * m) = (4 * m - 1) % (4 * m) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hℓmod
  have hJ : jacobiSym d ℓ = -1 := by
    rw [jacobiSym.mod_right d hℓodd, ← hm, hmodeq, ← jacobiSym.mod_right d hbodd, hdm]
    exact jacobiSym_neg_at_four_mul_sub_one hm0
  have hL : legendreSym ℓ d = -1 := by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ
  have hns := (legendreSym.eq_neg_one_iff ℓ).mp hL
  intro x hx
  exact hns ⟨x, by rw [← hx]; ring⟩

end ZInQ.Manuscript.RC.CMBranch
