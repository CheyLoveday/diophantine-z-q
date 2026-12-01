import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Prime
import ZInQKernel.Contrib.OneProof.RC.Skeleton.Steps

/-!
# The final companion `k` of the genus instance exists

The last five fields of `GenusOddInstance` ask the final `k` to be negative, squarefree,
`≡ 1 (mod 4)`, a unit square at every prime of `2N` and prime to `h_*` (tex 2595–2603). Such a
`k` exists for every level `N > 0` and every `h_* ≠ 0`: by Dirichlet's theorem there is a prime
`q > M = 8 N |h_*|` with `q ≡ −1 (mod M)`, and `k = −q` has all five properties (`−q ≡ 1` modulo
`8` and modulo every odd prime of `N`, so it is a unit square there).

This is a kernel statement (Mathlib's Dirichlet theorem); it is not the text's construction of
`k` in Branch 2, only the existence of a value with the fields' properties.
-/

namespace ZInQ.Manuscript.RC.GenusData

open ZInQ.Manuscript.RC

/-- The five properties of the final `k` asked by `GenusOddInstance`. -/
def FinalKSpec (N : ℕ) (hstar k : ℤ) : Prop :=
  k < 0 ∧ Squarefree k ∧ k % 4 = 1 ∧
    (∀ p : ℕ, p.Prime → p ∣ 2 * N → UnitSquareAt p k) ∧ IsCoprime k hstar

/-- **A final `k` exists, with `|k|` a prime above any bound** (PROVED, Dirichlet's theorem): for
`N > 0`, `h_* ≠ 0` and `n : ℕ`, some `k = −q`, `q > n` a prime `≡ −1 (mod 8 N |h_*|)`, has the five
properties. The bound lets `k` avoid any finite set of primes (for instance a unit support). -/
theorem exists_finalK_gt {N : ℕ} (hN : 0 < N) {hstar : ℤ} (h0 : hstar ≠ 0) (n : ℕ) :
    ∃ k : ℤ, FinalKSpec N hstar k ∧ n < k.natAbs ∧ k.natAbs.Prime := by
  set M : ℕ := 8 * N * hstar.natAbs with hM
  have hMpos : 0 < M := by
    have := Int.natAbs_pos.mpr h0
    positivity
  obtain ⟨q, hqM, hq, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max M n) (q := M) (a := -1) hMpos.ne' (by
      exact isCoprime_one_left.neg_left)
  have hq2 : 2 ≤ q := hq.two_le
  have h8M : (8 : ℤ) ∣ (M : ℤ) := ⟨(N * hstar.natAbs : ℕ), by push_cast [hM]; ring⟩
  have hmod8 : (q : ℤ) ≡ -1 [ZMOD 8] := Int.ModEq.of_dvd h8M hmod
  have hq8 : (q : ℤ) % 8 = 7 := by
    have := hmod8
    unfold Int.ModEq at this
    omega
  have hhM : hstar.natAbs ≤ M := by
    have : 1 ≤ 8 * N := by omega
    calc hstar.natAbs = 1 * hstar.natAbs := (one_mul _).symm
      _ ≤ 8 * N * hstar.natAbs := Nat.mul_le_mul_right _ this
  have hqM' : M < q := lt_of_le_of_lt (le_max_left _ _) hqM
  have hqn : n < q := lt_of_le_of_lt (le_max_right _ _) hqM
  refine ⟨-(q : ℤ), ⟨by omega, ?_, by omega, fun p hp hpN => ?_, ?_⟩, by simpa using hqn,
    by simpa using hq⟩
  · exact (Nat.prime_iff_prime_int.mp hq).neg.squarefree
  · have hpM : p ∣ M := by
      refine hpN.trans ⟨4 * hstar.natAbs, ?_⟩
      rw [hM]
      ring
    have hpq : p < q := lt_of_le_of_lt (Nat.le_of_dvd hMpos hpM) hqM'
    refine ⟨fun hd => ?_, fun h2 => by omega, fun _ => ?_⟩
    · have hd' : (p : ℤ) ∣ (q : ℤ) := (dvd_neg).mp hd
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp hd')
      omega
    · have hmodp : (q : ℤ) ≡ -1 [ZMOD p] :=
        Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpM) hmod
      have hcast : ((-(q : ℤ) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
        rw [ZMod.intCast_eq_intCast_iff]
        have := hmodp.neg
        simpa using this
      rw [hcast]
      exact ⟨1, by simp⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    change (-(q : ℤ)).natAbs.gcd hstar.natAbs = 1
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    refine (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => ?_
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) hd
    omega

/-- **A final `k` exists** (PROVED). -/
theorem exists_finalK {N : ℕ} (hN : 0 < N) {hstar : ℤ} (h0 : hstar ≠ 0) :
    ∃ k : ℤ, FinalKSpec N hstar k :=
  (exists_finalK_gt hN h0 0).imp fun _ hk => hk.1

end ZInQ.Manuscript.RC.GenusData
