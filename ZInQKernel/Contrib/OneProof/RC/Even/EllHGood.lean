import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll

/-!
# Theorem 5.3, Lane RC11-even: primes of `F` away from a constituent are good for `E_ℓ`

`ell_hgood` (PROVED): under the conductor pin `EllPinnedN ℓ N`, a prime `p ∣ F` with
`p ∤ h_x` does not divide `6ℓ`. Such a `p` is an unused prime of `x`, so `p ∤ 2N` by
`unused_disjoint_fixed` (the local squareclass condition of the family), and every prime of `6ℓ`
other than `2` divides `N` (`3 ∣ N`, `prime(ℓ) ⊆ prime(N)`). This is the `hgood` input of the
`E_ℓ` place matching.
-/

namespace ZInQ.Manuscript.RC.Even

/-- A prime dividing `F` divides some `|h_y|` (PROVED). -/
theorem exists_dvd_of_dvd_familyF {N : ℕ} (fam : BinaryFamily N) {p : ℕ} (hp : p.Prime)
    (hpF : p ∣ familyF fam) : ∃ y, p ∣ (fam.h y).natAbs := by
  have hprod : familyF fam ∣ ∏ y, (fam.h y).natAbs := Finset.lcm_dvd_prod _ _
  exact (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp (hpF.trans hprod) |>.imp
    fun y ⟨_, h⟩ => h

/-- **`hgood`** (PROVED): a prime of `F` not dividing `h_x` does not divide `6ℓ`. -/
theorem ell_hgood {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) :
    ∀ p ∈ (familyF fam).primeFactors, ¬ (p : ℤ) ∣ fam.h x → ¬ p ∣ 6 * ℓ := by
  intro p hp hpx
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨y, hy⟩ := exists_dvd_of_dvd_familyF fam hpp (Nat.mem_primeFactors.mp hp).2.1
  have hpu : p ∈ unusedPrimes fam.support (fam.h x) := by
    simp only [unusedPrimes, BinaryFamily.support, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Nat.mem_primeFactors]
    exact ⟨⟨y, hpp, hy, Int.natAbs_ne_zero.mpr (fam.sqfree y).ne_zero⟩, hpx⟩
  have hfix : p ∉ (2 * N).primeFactors :=
    Finset.disjoint_left.mp (unused_disjoint_fixed fam x) hpu
  have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN.ne_zero
  have hp2N : ¬ p ∣ 2 * N := fun hd => hfix (Nat.mem_primeFactors.mpr ⟨hpp, hd, h2N⟩)
  exact ellPlaceGood_of_not_dvd hℓ hN hpp hp2N

end ZInQ.Manuscript.RC.Even
