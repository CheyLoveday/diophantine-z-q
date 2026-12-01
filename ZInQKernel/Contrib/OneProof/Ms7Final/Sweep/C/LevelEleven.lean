import ZInQKernel.Contrib.OneProof.Ms7E1.BadPrimes
import ZInQKernel.Contrib.OneProof.Ms7Final.Sweep.A.TwistZero

/-!
# Core-side sweep at the fixed datum `ℓ = 11`: the level-support input

Manuscript `diophantine_zq.tex`, the curve `E_ℓ` (tex 1761–1767: `Δ = 2304 ℓ⁶`) and its conductor
(tex 1780–1786).

The interface input `Ms7E1.MinimalBadDividesLevel` of the final edition, read at the admissible
`ℓ = 11`, is EXACTLY the statement that `2`, `3` and `11` divide the level `N₀ 11`: the primes at
which the integral model of `E_11` (`Δ = 2304 · 11⁶ = 2⁸ · 3² · 11⁶`) has `0 < v_p(Δ) < 12`
are exactly `2, 3, 11`. So at this datum the input is neither vacuous nor refuted: it asks the three
divisibilities that hold for the conductor of `E_11` (bad reduction at `2, 3, 11`).

* `ecurveDeltaNat_eleven`, `prime_dvd_ecurveDeltaNat_eleven`, `padicValNat_two_ecurveDeltaNat_eleven`
  (PROVED);
* **`minimalBad_at_eleven_iff`** (PROVED): the input at `ℓ = 11` ⟺ `2 ∣ N₀ 11 ∧ 3 ∣ N₀ 11 ∧
  11 ∣ N₀ 11`;
* `minimalBad_eleven` (PROVED): the input gives the three divisibilities.

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepC

open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)
open ZInQ.Contrib.OneProof.Ms7E1

/-- `Δ(E_11) = 2⁸ · 3² · 11⁶` as a natural number (PROVED). -/
theorem ecurveDeltaNat_eleven : ecurveDeltaNat 11 = 2 ^ 8 * (3 ^ 2 * 11 ^ 6) := by
  norm_num [ecurveDeltaNat]

/-- The primes dividing `Δ(E_11)` are `2`, `3`, `11` (PROVED). -/
theorem prime_dvd_ecurveDeltaNat_eleven {p : ℕ} (hp : p.Prime) (h : p ∣ ecurveDeltaNat 11) :
    p = 2 ∨ p = 3 ∨ p = 11 := by
  rw [ecurveDeltaNat_eleven] at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h1))
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
        (hp.dvd_of_dvd_pow h2)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1
        (hp.dvd_of_dvd_pow h2)))

/-- `v₂(Δ(E_11)) = 8` (PROVED). -/
theorem padicValNat_two_ecurveDeltaNat_eleven : padicValNat 2 (ecurveDeltaNat 11) = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [ecurveDeltaNat_eleven, padicValNat.mul (by positivity) (by positivity),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

/-- **The level-support input at `ℓ = 11` is exactly `2, 3, 11 ∣ N₀ 11`** (PROVED). -/
theorem minimalBad_at_eleven_iff :
    (∀ p : ℕ, p.Prime → 0 < padicValRat p (Ecurve 11).Δ → padicValRat p (Ecurve 11).Δ < 12 →
      p ∣ ZInQ.Manuscript.RC.EvenUpperText.N₀ 11) ↔
    (2 ∣ ZInQ.Manuscript.RC.EvenUpperText.N₀ 11 ∧ 3 ∣ ZInQ.Manuscript.RC.EvenUpperText.N₀ 11 ∧
      11 ∣ ZInQ.Manuscript.RC.EvenUpperText.N₀ 11) := by
  constructor
  · intro H
    have hadm := ZInQ.Contrib.OneProof.Ms7Final.SweepA.adm_eleven
    have h3 := padicValNat_ecurveDeltaNat_of_dvd hadm Nat.prime_three (by norm_num)
    have h11 := padicValNat_ecurveDeltaNat_of_dvd hadm (p := 11) (by norm_num) (by norm_num)
    refine ⟨H 2 Nat.prime_two ?_ ?_, H 3 Nat.prime_three ?_ ?_, H 11 (by norm_num) ?_ ?_⟩
    · rw [padicValRat_ecurve_Δ, padicValNat_two_ecurveDeltaNat_eleven]; norm_num
    · rw [padicValRat_ecurve_Δ, padicValNat_two_ecurveDeltaNat_eleven]; norm_num
    · rw [padicValRat_ecurve_Δ]; exact_mod_cast h3.1
    · rw [padicValRat_ecurve_Δ]; exact_mod_cast h3.2
    · rw [padicValRat_ecurve_Δ]; exact_mod_cast h11.1
    · rw [padicValRat_ecurve_Δ]; exact_mod_cast h11.2
  · rintro ⟨h2, h3, h11⟩ p hp h0 _
    rw [padicValRat_ecurve_Δ] at h0
    have hpos : 1 ≤ padicValNat p (ecurveDeltaNat 11) := by exact_mod_cast h0
    have : Fact p.Prime := ⟨hp⟩
    rcases prime_dvd_ecurveDeltaNat_eleven hp (dvd_of_one_le_padicValNat hpos) with rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h11

/-- **The level-support input gives `2, 3, 11 ∣ N₀ 11`** (PROVED). -/
theorem minimalBad_eleven (H : MinimalBadDividesLevel) :
    2 ∣ ZInQ.Manuscript.RC.EvenUpperText.N₀ 11 ∧ 3 ∣ ZInQ.Manuscript.RC.EvenUpperText.N₀ 11 ∧
      11 ∣ ZInQ.Manuscript.RC.EvenUpperText.N₀ 11 :=
  minimalBad_at_eleven_iff.1 (H 11 ZInQ.Contrib.OneProof.Ms7Final.SweepA.adm_eleven)

end ZInQ.Contrib.OneProof.Ms7Final.SweepC
