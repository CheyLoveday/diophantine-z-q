import ZInQKernel.Contrib.OneProof.K16KatoModularLevel2
import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the level of the newform of `E_ℓ`

The uniform Kato structure `EllKatoUniform` (lane (d) checkpoint 7) carries two facts about the level
`W.N` of the newform of `E_ℓ`: `hWN0 : W.N ≠ 0` and `hWN : prime(W.N) ⊆ prime(2N)`. Both follow from
lane (a)'s level-support statement `KatoLevelBCDT W` (`p ∣ W.N ↔ E_ℓ` has bad reduction at `p`, the
transcription of the level in BCDT's modularity theorem), together with the good reduction of `E_ℓ`
away from `6ℓ` (`ecurve_goodAt_of_not_dvd`) and the conductor pin `EllPinnedN ℓ N`:

* `mem_fix_of_dvd_six_mul` (PROVED): under the pin, a prime dividing `6ℓ` is a fixed place.
* `katoLevel_ne_zero` (PROVED): `W.N ≠ 0` (otherwise every prime would be bad, but `E_ℓ` is good at
  any prime not dividing `6ℓ`).
* `katoLevel_primeFactors_subset` (PROVED): `prime(W.N) ⊆ prime(2N)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.K16KatoTwist

/-- **Under the conductor pin, a prime dividing `6ℓ` is a fixed place** (PROVED). -/
theorem mem_fix_of_dvd_six_mul {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N) {p : ℕ} (hp : p.Prime)
    (hpd : p ∣ 6 * ℓ) : p ∈ (2 * N).primeFactors := by
  have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN.ne_zero
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, h2N⟩
  have h6 : 6 * ℓ = 2 * (3 * ℓ) := by ring
  rw [h6] at hpd
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h2 | h3ℓ
  · exact h2.trans (dvd_mul_right 2 N)
  · rcases (Nat.Prime.dvd_mul hp).mp h3ℓ with h3 | hpℓ
    · exact (h3.trans hN.three_dvd).trans (dvd_mul_left N 2)
    · have hmem : p ∈ ℓ.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpℓ, hℓ⟩
      exact (Nat.dvd_of_mem_primeFactors (hN.primeFactors_subset hmem)).trans (dvd_mul_left N 2)

/-- **The level of the newform of `E_ℓ` is nonzero** (PROVED from the level support). -/
theorem katoLevel_ne_zero {ℓ : ℕ} (hℓ : ℓ ≠ 0) (W : KatoNewformRep (Ecurve ℓ))
    (hW : KatoLevelBCDT W) : W.N ≠ 0 := by
  intro h0
  obtain ⟨p, hp6, hp⟩ := Nat.exists_infinite_primes (6 * ℓ + 1)
  have hpd : ¬ p ∣ 6 * ℓ := by
    intro hd
    have hpos : 0 < 6 * ℓ := Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hℓ)
    have := Nat.le_of_dvd hpos hd
    omega
  have hpN : p ∣ W.N := by rw [h0]; exact dvd_zero p
  exact (hW p hp).mp hpN (ecurve_goodAt_of_not_dvd ℓ hp hpd)

/-- **The primes of the level are fixed places** (PROVED from the level support and the pin). -/
theorem katoLevel_primeFactors_subset {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N)
    (W : KatoNewformRep (Ecurve ℓ)) (hW : KatoLevelBCDT W) :
    W.N.primeFactors ⊆ (2 * N).primeFactors := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact mem_fix_of_dvd_six_mul hℓ hN hpp
    (katoLevel_ecurve_dvd ℓ W hW hpp (Nat.dvd_of_mem_primeFactors hp))

end ZInQ.Manuscript.RC.Even.ExpStar
