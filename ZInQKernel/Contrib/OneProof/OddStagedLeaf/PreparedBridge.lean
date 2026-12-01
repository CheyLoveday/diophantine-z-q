import ZInQKernel.Contrib.OneProof.OddStagedLeaf.OddSign
import ZInQKernel.Contrib.OneProof.RC.Wiring.StageDataNonVacuity

/-!
# The separated prepared filter and the genus filter

Two inclusions used when the genus data and the witness are built over the separated prepared
filter `preparedSeparated Sunit S` (unit tests at `Sunit`, prime exclusions at `S ⊇ Sunit`):

* `preparedSeparated_of_positivePrepared`: a parameter prepared at the whole support `S` is in the
  separated filter;
* `prepared_of_preparedSeparated`: a parameter of the separated filter is prepared in the genus
  sense (`GenusOdd.Prepared`: positive, squarefree, a unit square at the primes of `2N`, prime to
  `h_*`) when `Sunit` contains the primes of `2N` and of `h_*`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.OddStagedLeaf

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Nonvanishing ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd

/-- Prepared at the whole support implies the separated filter. -/
theorem preparedSeparated_of_positivePrepared {Sunit S : Finset ℕ} (hunit : Sunit ⊆ S)
    {D : ℤ} (hD : positivePrepared S D) : preparedSeparated Sunit S D :=
  ⟨⟨hD.1, hD.2.1, fun p hp => hD.2.2 p (hunit hp)⟩, fun p hp => (hD.2.2 p hp).1⟩

/-- An integer with no prime of `h ≠ 0` dividing it is coprime to `h`. -/
theorem isCoprime_of_primeFactors_subset {D h : ℤ} (h0 : h ≠ 0) {S : Finset ℕ}
    (hS : h.natAbs.primeFactors ⊆ S) (hD : ∀ p ∈ S, ¬ (p : ℤ) ∣ D) : IsCoprime D h := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpD : (p : ℤ) ∣ D := (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left D h)
  have hph : (p : ℤ) ∣ h := (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right D h)
  exact hD p (hS (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hph,
    Int.natAbs_ne_zero.mpr h0⟩)) hpD

/-- A unit square at an odd prime, or `≡ 1 (mod 8)` at `2`, in the genus sense. -/
theorem squareAt_of_isSquareAt {p : ℕ} (hp : p.Prime) {D : ℤ} (hd : ¬ (p : ℤ) ∣ D)
    (h : IsSquareAt p (D : ℚ)) : SquareAt p D := by
  have hs := splitsIn_of_isSquareAt hp hd h
  exact ⟨hd, hs.1, fun h2 => (hs.2 h2).2⟩

/-- **The separated filter lies in the genus filter** (PROVED): when the unit support contains
the primes of `2N` and of `h_* ≠ 0`. -/
theorem prepared_of_preparedSeparated {E : WeierstrassCurve ℚ} {hstar : ℤ} (h0 : hstar ≠ 0)
    {Sunit S : Finset ℕ}
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel E → p ∈ Sunit)
    (hh : hstar.natAbs.primeFactors ⊆ Sunit) {D : ℤ} (hD : preparedSeparated Sunit S D) :
    Prepared E hstar D := by
  obtain ⟨⟨hpos, hsf, hloc⟩, -⟩ := hD
  refine ⟨hpos, hsf, fun p hp hpN => ?_, ?_⟩
  · obtain ⟨hnd, hsq⟩ := hloc p (hlevel p hp hpN)
    exact squareAt_of_isSquareAt hp hnd hsq
  · exact isCoprime_of_primeFactors_subset h0 hh fun p hp => (hloc p hp).1

end ZInQ.Manuscript.RC.OddStagedLeaf
