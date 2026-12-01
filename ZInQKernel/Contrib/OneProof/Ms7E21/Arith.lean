import ZInQKernel.Contrib.OneProof.Ms7E19.Arith

/-!
# The auxiliary even twist for Waldspurger's theorem: elementary steps

Waldspurger's Théorème 5 (Compositio Math. 54 (1985), p. 236) allows the trivial character. To
obtain a nontrivial quadratic twist one first twists by an auxiliary real quadratic character
`χ_{D₁}` that is trivial at every prime of `S` and of the level `N`, so that the root number is
unchanged, and then composes. This file proves the arithmetic of that step.

* `exists_pos_splitting_character`: for a finite set `T` of primes put `x = 8 ∏_{p ∈ T, p ≠ 2} p`
  and write `x² + 1 = u² m` with `m` squarefree. Then `m > 1` (as `x² + 1` is not a square),
  `m ≡ 1 (mod 8)`, and every prime of `T` splits in `ℚ(√m)` (at odd `p ∈ T`, `m u² ≡ 1 (mod p)`).
* `isFundamentalDiscriminant_of_mod_eight`: such an `m` is a fundamental discriminant.
* `kroneckerNegOne_mul_kronecker_eq_one`: if `d > 0` and every prime of `N` splits in `ℚ(√d)`,
  then `χ_d(-N) = sgn(d) χ_d(N) = 1`.

Everything here is PROVED.
-/

namespace ZInQ.Manuscript.RC.Ms7E21

open ZInQ.Manuscript ZInQ.Manuscript.RC.PrintsAnalytic ZInQ.Manuscript.RC.Ms7E19

/-- Residues modulo `8`: `u² m ≡ 1` forces `m ≡ 1`. -/
theorem mod_eight_one_aux : ∀ a < 8, ∀ b < 8, a ^ 2 % 8 * b % 8 = 1 → b = 1 := by decide

/-- `x² + 1` is not a perfect square for `x > 0`. -/
theorem not_sq_succ {x u : ℕ} (hx : 0 < x) (h : u ^ 2 = x ^ 2 + 1) : False := by
  have h1 : x < u := by
    by_contra hc
    push Not at hc
    have : u ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  have h2 : (x + 1) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left h1 2
  nlinarith

/-- **The positive splitting character** (PROVED). For a finite set `T` of primes put
`x = 8 ∏_{p ∈ T, p ≠ 2} p` and write `x² + 1 = u² m` with `m` squarefree; then `m > 1`,
`m ≡ 1 (mod 8)`, `m` squarefree, and every prime of `T` splits in `ℚ(√m)`. -/
theorem exists_pos_splitting_character (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∃ d : ℤ, 1 < d ∧ d % 8 = 1 ∧ Squarefree d ∧ ∀ p ∈ T, Nonvanishing.SplitsIn d p := by
  set P : ℕ := ∏ p ∈ T.filter (· ≠ 2), p with hPdef
  have hP : 0 < P := Finset.prod_pos fun p hp => (hT p (Finset.mem_filter.mp hp).1).pos
  set x : ℕ := 8 * P with hxdef
  have hx : 0 < x := by omega
  obtain ⟨m, u, hm0, hu0, hmu, hsf⟩ := Nat.sq_mul_squarefree_of_pos (n := x ^ 2 + 1) (by omega)
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact not_sq_succ hx (by simpa using hmu)
  have hmuZ : ((u : ℤ) ^ 2 * m) = (8 * (P : ℤ)) ^ 2 + 1 := by
    have h1 : ((u ^ 2 * m : ℕ) : ℤ) = ((x ^ 2 + 1 : ℕ) : ℤ) := by rw [hmu]
    push_cast [hxdef] at h1
    exact h1
  have hm8 : m % 8 = 1 := by
    have h8 : u ^ 2 * m % 8 = 1 := by
      rw [hmu, hxdef]
      have : (8 * P) ^ 2 = 8 * (8 * P ^ 2) := by ring
      omega
    rw [Nat.mul_mod, Nat.pow_mod] at h8
    exact mod_eight_one_aux (u % 8) (Nat.mod_lt _ (by norm_num)) (m % 8) (Nat.mod_lt _ (by norm_num))
      h8
  refine ⟨(m : ℤ), by omega, by omega, ?_, fun p hp => ⟨fun _ => by omega, fun hp2 => ?_⟩⟩
  · rw [← Int.squarefree_natAbs]
    simpa using hsf
  · have hpr := hT p hp
    have : Fact p.Prime := ⟨hpr⟩
    have hpP : p ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp2⟩)
    have hP0 : ((P : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff P p).mpr hpP
    have hkey : (((m : ℤ) : ℤ) : ZMod p) * ((u : ℤ) : ZMod p) ^ 2 = 1 := by
      have h := congrArg (fun z : ℤ => (z : ZMod p)) hmuZ
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_ofNat, Int.cast_one, hP0,
        mul_zero, zero_pow two_ne_zero, zero_add] at h
      rw [mul_comm, h]
    have hd0 : (((m : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hkey
      exact zero_ne_one hkey
    refine ⟨fun hdvd => hd0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd), ?_⟩
    refine ⟨((u : ℤ) : ZMod p)⁻¹, ?_⟩
    have hinv : (((m : ℤ) : ℤ) : ZMod p) = (((u : ℤ) : ZMod p) ^ 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left hkey
    rw [hinv, ← inv_pow, sq]

/-- A squarefree `d ≡ 1 (mod 8)` with `d ≠ 1` is a fundamental discriminant (PROVED). -/
theorem isFundamentalDiscriminant_of_mod_eight {d : ℤ} (hd1 : d ≠ 1) (hd8 : d % 8 = 1)
    (hsf : Squarefree d) : Nonvanishing.IsFundamentalDiscriminant d :=
  ⟨hd1, Or.inl ⟨by omega, hsf⟩⟩

/-- **`χ_d(-N) = 1`** (PROVED): if `d > 0` and every prime of `N ≠ 0` splits in `ℚ(√d)`, then
`χ_d(-N) = sgn(d) χ_d(N) = 1`. -/
theorem kroneckerNegOne_mul_kronecker_eq_one {d : ℤ} (hd : 0 < d) {N : ℕ} (hN : N ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ N → Nonvanishing.SplitsIn d p) :
    kroneckerNegOne d * kronecker d N = 1 := by
  rw [kronecker_eq_one_of_forall_prime_dvd hN fun p hp hpN =>
    kronecker_eq_one_of_splitsIn hp (h p hp hpN), kroneckerNegOne, Int.sign_eq_one_of_pos hd]
  norm_num

end ZInQ.Manuscript.RC.Ms7E21
