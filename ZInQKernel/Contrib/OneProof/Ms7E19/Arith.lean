import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Basic
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Bridges

/-!
# The odd twisting character for the negative case of BFH clause (ii): elementary steps

Bump–Friedberg–Hoffstein prove clause (ii) of their Theorem only for root number `+1`; for root
number `-1` they twist by "an odd quadratic character whose ramification is outside of `S`" and
cite Atkin–Li. This file proves the elementary arithmetic of that reduction.

* `kronecker_eq_one_of_splitsIn`: splitting (`SplitsIn`) gives `χ_D(p) = 1`.
* `exists_splitting_character`: for a finite set `T` of primes, `B = 8 ∏_{odd p ∈ T} p`,
  `B - 1 = m u²` with `m` squarefree and `d = -m` give `d < 0`, `d ≡ 1 (mod 8)`, `d` squarefree,
  and every prime of `T` split in `ℚ(√d)` (at odd `p`, `d u² ≡ 1 (mod p)`).
* `kroneckerNegOne_mul_kronecker_eq_neg_one`: if `d < 0` and every prime of `N` splits in
  `ℚ(√d)`, then `χ_d(-N) = sgn(d) χ_d(N) = -1`. With `χ_d(n) = (d/n)` (Kronecker symbol in the
  lower argument) this needs splitting only, not quadratic reciprocity.
* `fundamental_mul`: `d ≡ 1 (mod 4)` squarefree and `D'` fundamental, coprime, give a fundamental
  `d D'`; `not_fundamental_neg147` shows that coprimality cannot be dropped (`-7 · 21 = -147`).
* `splitsIn_mul`: splitting is multiplicative.
* `weak_character_fails`: the counterexample `N = 37`, `S = {2, 37}`, `d = -3` to the weaker
  requirement "unramified at `S`": `χ_{-3}(-37) = -1`, yet `2` does not split in `ℚ(√(-3 D'))`
  for any `D'` split at `2`.

Everything here is PROVED.
-/

namespace ZInQ.Manuscript.RC.Ms7E19

open ZInQ.Manuscript ZInQ.Manuscript.RC.PrintsAnalytic

/-- `(D/2) = 1` when `D ≡ 1 (mod 8)`. -/
theorem kronecker_two_of_mod_eight {D : ℤ} (h : D % 8 = 1) : kronecker D 2 = 1 := by
  have h2 : D % 2 ≠ 0 := by omega
  simp only [kronecker, Nat.Prime.factorization_self Nat.prime_two, pow_one,
    Nat.div_self (show 0 < 2 by norm_num), jacobiSym.one_right, mul_one, kroneckerTwo, h2, h,
    true_or, ite_true, ite_false]

/-- `(D/p) = J(D | p)` at an odd prime. -/
theorem kronecker_odd_prime {D : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    kronecker D p = jacobiSym D p := by
  have hf : p.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2 =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm
  simp only [kronecker, hf, pow_zero, one_mul, Nat.div_one]

/-- **Splitting gives `χ_D(p) = 1`** (PROVED). -/
theorem kronecker_eq_one_of_splitsIn {D : ℤ} {p : ℕ} (hp : p.Prime)
    (h : Nonvanishing.SplitsIn D p) : kronecker D p = 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    exact kronecker_two_of_mod_eight h.two
  · rw [kronecker_odd_prime hp hp2]
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hnd, hsq⟩ := h.2 hp2
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_one_iff p fun h0 =>
      hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0)).mpr hsq

/-- Residues modulo `8`: an odd square is `1`, so `u² m ≡ 7` forces `m ≡ 7`. -/
theorem mod_eight_aux : ∀ a < 8, ∀ b < 8, a ^ 2 % 8 * b % 8 = 7 → b = 7 := by decide

/-- **The splitting character** (PROVED). For a finite set `T` of primes put
`B = 8 ∏_{p ∈ T, p ≠ 2} p` and write `B - 1 = u² m` with `m` squarefree; then `d = -m` satisfies
`d < 0`, `d ≡ 1 (mod 8)`, `d` squarefree, and every prime of `T` splits in `ℚ(√d)`: at `2`
because `d ≡ 1 (mod 8)`, at odd `p ∈ T` because `p ∣ B` gives `d u² ≡ 1 (mod p)`. -/
theorem exists_splitting_character (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∃ d : ℤ, d < 0 ∧ d % 8 = 1 ∧ Squarefree d ∧ ∀ p ∈ T, Nonvanishing.SplitsIn d p := by
  set P : ℕ := ∏ p ∈ T.filter (· ≠ 2), p with hPdef
  have hP : 0 < P := Finset.prod_pos fun p hp => (hT p (Finset.mem_filter.mp hp).1).pos
  obtain ⟨m, u, hm0, hu0, hmu, hsf⟩ := Nat.sq_mul_squarefree_of_pos (n := 8 * P - 1) (by omega)
  have hmuZ : ((u : ℤ) ^ 2 * m) = 8 * (P : ℤ) - 1 := by
    have h1 : ((u ^ 2 * m : ℕ) : ℤ) = ((8 * P - 1 : ℕ) : ℤ) := by rw [hmu]
    push_cast [show 1 ≤ 8 * P by omega] at h1
    exact h1
  have hm7 : m % 8 = 7 := by
    have h7 : u ^ 2 * m % 8 = 7 := by rw [hmu]; omega
    rw [Nat.mul_mod, Nat.pow_mod] at h7
    exact mod_eight_aux (u % 8) (Nat.mod_lt _ (by norm_num)) (m % 8) (Nat.mod_lt _ (by norm_num)) h7
  refine ⟨-(m : ℤ), by omega, by omega, ?_, fun p hp => ⟨fun h2 => by omega, fun hp2 => ?_⟩⟩
  · rw [← Int.squarefree_natAbs]
    simpa using hsf
  · have hpr := hT p hp
    have : Fact p.Prime := ⟨hpr⟩
    have hpP : p ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp2⟩)
    have hP0 : ((P : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff P p).mpr hpP
    have hkey : ((-(m : ℤ) : ℤ) : ZMod p) * ((u : ℤ) : ZMod p) ^ 2 = 1 := by
      have h := congrArg (fun z : ℤ => (z : ZMod p)) hmuZ
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat, Int.cast_one, hP0,
        mul_zero, zero_sub] at h
      rw [Int.cast_neg, neg_mul, mul_comm, h, neg_neg]
    have hd0 : ((-(m : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hkey
      exact zero_ne_one hkey
    refine ⟨fun hdvd => hd0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd), ?_⟩
    have hu : ((u : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at hkey
      exact zero_ne_one hkey
    refine ⟨((u : ℤ) : ZMod p)⁻¹, ?_⟩
    have hinv : ((-(m : ℤ) : ℤ) : ZMod p) = (((u : ℤ) : ZMod p) ^ 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left hkey
    rw [hinv, ← inv_pow, sq]

/-- **`χ_d(-N) = -1`** (PROVED): if `d < 0` and every prime of `N ≠ 0` splits in `ℚ(√d)`, then
`χ_d(-N) = sgn(d) χ_d(N) = -1`. -/
theorem kroneckerNegOne_mul_kronecker_eq_neg_one {d : ℤ} (hd : d < 0) {N : ℕ} (hN : N ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ N → Nonvanishing.SplitsIn d p) :
    kroneckerNegOne d * kronecker d N = -1 := by
  rw [kronecker_eq_one_of_forall_prime_dvd hN fun p hp hpN =>
    kronecker_eq_one_of_splitsIn hp (h p hp hpN), kroneckerNegOne, Int.sign_eq_neg_one_of_neg hd]
  norm_num

/-- `IsCoprime` of integers as coprimality of absolute values. -/
theorem natAbs_coprime_of_isCoprime {a b : ℤ} (h : IsCoprime a b) : a.natAbs.Coprime b.natAbs :=
  Int.isCoprime_iff_gcd_eq_one.mp h

/-- Squarefree product of coprime squarefree integers (PROVED). -/
theorem squarefree_mul_of_isCoprime {a b : ℤ} (h : IsCoprime a b) (ha : Squarefree a)
    (hb : Squarefree b) : Squarefree (a * b) := by
  rw [← Int.squarefree_natAbs, Int.natAbs_mul]
  exact Nat.squarefree_mul_iff.mpr ⟨natAbs_coprime_of_isCoprime h,
    Int.squarefree_natAbs.mpr ha, Int.squarefree_natAbs.mpr hb⟩

/-- **Composition of discriminants** (PROVED): if `d ≡ 1 (mod 4)` is squarefree, `D'` is a
fundamental discriminant, `gcd(d, D') = 1` and `d D' ≠ 1`, then `d D'` is a fundamental
discriminant. -/
theorem fundamental_mul {d D' : ℤ} (hd4 : d % 4 = 1) (hdsf : Squarefree d)
    (hD' : Nonvanishing.IsFundamentalDiscriminant D') (hcop : IsCoprime d D') (hne : d * D' ≠ 1) :
    Nonvanishing.IsFundamentalDiscriminant (d * D') := by
  refine ⟨hne, ?_⟩
  rcases hD'.2 with ⟨h1, hsf⟩ | ⟨m, rfl, hm4, hmsf⟩
  · refine Or.inl ⟨?_, squarefree_mul_of_isCoprime hcop hdsf hsf⟩
    rw [Int.mul_emod, hd4, h1]
    norm_num
  · refine Or.inr ⟨d * m, by ring, ?_, ?_⟩
    · rw [Int.mul_emod, hd4, one_mul, Int.emod_emod_of_dvd _ (by norm_num)]
      exact hm4
    · exact squarefree_mul_of_isCoprime (hcop.of_mul_right_right) hdsf hmsf

/-- **Splitting is multiplicative** (PROVED). -/
theorem splitsIn_mul {a b : ℤ} {p : ℕ} (hp : p.Prime) (ha : Nonvanishing.SplitsIn a p)
    (hb : Nonvanishing.SplitsIn b p) : Nonvanishing.SplitsIn (a * b) p := by
  refine ⟨fun h2 => ?_, fun hp2 => ⟨?_, ?_⟩⟩
  · rw [Int.mul_emod, ha.1 h2, hb.1 h2]
    norm_num
  · have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    intro hdvd
    rcases hpZ.dvd_or_dvd hdvd with h | h
    · exact (ha.2 hp2).1 h
    · exact (hb.2 hp2).1 h
  · rw [Int.cast_mul]
    exact (ha.2 hp2).2.mul (hb.2 hp2).2

/-! ### Counterexamples to the weaker versions -/

theorem squarefree_neg_seven : Squarefree (-7 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  exact (by norm_num : Nat.Prime 7).squarefree

theorem squarefree_twentyone : Squarefree (21 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  show Squarefree (3 * 7)
  exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree,
    (by norm_num : Nat.Prime 7).squarefree⟩

/-- `-7` and `21` are fundamental discriminants. -/
theorem fundamental_neg_seven : Nonvanishing.IsFundamentalDiscriminant (-7) :=
  ⟨by norm_num, Or.inl ⟨by norm_num, squarefree_neg_seven⟩⟩

theorem fundamental_twentyone : Nonvanishing.IsFundamentalDiscriminant 21 :=
  ⟨by norm_num, Or.inl ⟨by norm_num, squarefree_twentyone⟩⟩

/-- **Coprimality cannot be dropped** (PROVED): `(-7) · 21 = -147 = -3 · 7²` is not a fundamental
discriminant. -/
theorem not_fundamental_neg147 : ¬ Nonvanishing.IsFundamentalDiscriminant ((-7) * 21) := by
  rintro ⟨-, ⟨-, hsf⟩ | ⟨m, hm, -, -⟩⟩
  · have h := hsf 7 ⟨-3, by norm_num⟩
    rw [Int.isUnit_iff] at h
    omega
  · omega

/-- `χ_{-3}(37) = 1`: `-3 ≡ 16² (mod 37)`. -/
theorem kronecker_neg_three_thirtyseven : kronecker (-3) 37 = 1 := by
  have hsq : ((-3 : ℤ) : ZMod 37) = 16 * 16 := by decide
  have hne : ((-3 : ℤ) : ZMod 37) ≠ 0 := by decide
  have hp : Nat.Prime 37 := by norm_num
  have : Fact (Nat.Prime 37) := ⟨hp⟩
  rw [kronecker_odd_prime hp (by norm_num), ← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_iff 37 hne).mpr ⟨16, hsq⟩

/-- **The weaker requirement fails** (PROVED; `N = 37`, `S = {2, 37}`, `d = -3`): `χ_{-3}` is
unramified at every prime of `S` (`3 ∉ S`) and `χ_{-3}(-37) = -1`, as the sign change needs; but
`2` does not split in `ℚ(√(-3))`, and for every `D'` in which `2` splits, `2` does not split in
`ℚ(√(-3 D'))`. So the composed discriminant cannot meet the splitting condition at `2 ∈ S`. -/
theorem weak_character_fails :
    (∀ p ∈ ({2, 37} : Finset ℕ), ¬ (p : ℤ) ∣ -3) ∧
    kroneckerNegOne (-3) * kronecker (-3) 37 = -1 ∧
    ¬ Nonvanishing.SplitsIn (-3) 2 ∧
    ∀ D' : ℤ, Nonvanishing.SplitsIn D' 2 → ¬ Nonvanishing.SplitsIn (-3 * D') 2 := by
  refine ⟨?_, ?_, fun h => absurd h.two (by norm_num), fun D' hD' h => ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · rw [kronecker_neg_three_thirtyseven, kroneckerNegOne]
    norm_num
  · have h1 := hD'.two
    have h2 := h.two
    rw [Int.mul_emod, h1] at h2
    norm_num at h2

end ZInQ.Manuscript.RC.Ms7E19
