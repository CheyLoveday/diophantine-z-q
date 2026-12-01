import ZInQKernel.Contrib.OneProof.RC.CompanionUnit.Provider
import ZInQKernel.Contrib.OneProof.RC.KSplitOldUnit.Transport

/-!
# The old-source input of the `K`-split seed at the selected companion

`kSplitSeed_of_packets` takes the transported lower bound `hlow`:
`ω(n) ≤ v₂(G.r n)` at every retained nonzero coefficient of the transported source `G`.
`transported_lower_of_old_unit` gives it from an old source, a reference value and the five old
comparisons, and `old_transport_inputs` supplies those from `CompanionOldUnit O k`.

The companion here is the one chosen by `CompanionUnit.Selection`: its field `k` reads one on
its own old source `old` (`oldUnit`). The data's companion `W.kfin` is required to BE that
choice (`W.kfin = A.k`); no other choice of companion is used.

* `hlow_of_selection` (PROVED): `hlow` for a transported source of the selected companion, on
  any support containing the level primes, the initial exclusions and the companion's primes.
  The normalization of the selection and of the source need only share `L_*`.
* `levelPrimes_subset_S0` (PROVED from `LevelSupport`, `ModularNewform` and the sign): the
  level primes of the selection lie in `S₀(ℓ)`.
* `finalSupport_subset` (PROVED): a support containing `finalSupport` contains the three sets.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KSplitSeedDischarge

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenReading
open ZInQ.Manuscript.RC.KSplitOldUnit ZInQ.Manuscript.RC.KSplitSeed
open ZInQ.Manuscript.RC.CompanionUnit PrintsAnalytic

variable {ℓ : ℕ} {C₀ C : CentralNormalization (Ecurve ℓ)} {Sold T : Finset ℕ} {hstar : ℤ}

/-- **The transported lower bound at the selected companion** (PROVED). For the companion
`k = A.k` of a selection `A` and a transported source `G` for `k` on a support `S` containing
the level primes, the initial exclusions and the primes of `k`, the bound `hlow` of
`kSplitSeed_of_packets` holds. The two normalizations only need the same `L_*`. -/
theorem hlow_of_selection (A : Selection C₀ Sold T hstar) {k : ℤ} (hk : k < 0)
    (hkA : k = A.k) {S : Finset ℕ} (G : GenuineEvenSource C hk S)
    (hC : C.Lstar = C₀.Lstar) (hL : levelPrimes ℓ ⊆ S)
    (hX : exclusions Sold T hstar ⊆ S) (hkS : k.natAbs.primeFactors ⊆ S) :
    ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n) := by
  subst hkA
  obtain ⟨hLk, hOldk, hUnit, hOld, hOldLow⟩ :=
    old_transport_inputs A.old hk A.oldUnit G.P.hS₀ hL hX hkS
  rw [← hC] at hLk hOldk hOld
  exact transported_lower_of_old_unit G hkS A.old.r (C.Lstar (-(A.D₀ : ℤ))) A.old.depth
    (by rw [hC]; exact A.old.ref_ne) hLk hOldk hUnit hOld hOldLow

/-- A support containing `finalSupport` contains the level primes, the exclusions and the
primes of the companion (PROVED). -/
theorem finalSupport_subset {k : ℤ} {S : Finset ℕ} (h : finalSupport ℓ Sold T hstar k ⊆ S) :
    levelPrimes ℓ ⊆ S ∧ exclusions Sold T hstar ⊆ S ∧ k.natAbs.primeFactors ⊆ S :=
  ⟨fun _ hp => h (Finset.mem_union_left _ (Finset.mem_union_left _ hp)),
    fun _ hp => h (Finset.mem_union_left _ (Finset.mem_union_right _ hp)),
    fun _ hp => h (Finset.mem_union_right _ hp)⟩

/-- **`hlow` from a selection and a support containing its final support** (PROVED). -/
theorem hlow_of_selection_final (A : Selection C₀ Sold T hstar) {k : ℤ} (hk : k < 0)
    (hkA : k = A.k) {S : Finset ℕ} (G : GenuineEvenSource C hk S)
    (hC : C.Lstar = C₀.Lstar) (hS : finalSupport ℓ Sold T hstar A.k ⊆ S) :
    ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n) := by
  obtain ⟨hL, hX, hkS⟩ := finalSupport_subset (k := A.k) hS
  exact hlow_of_selection A hk hkA G hC hL hX (by rw [hkA]; exact hkS)

/-- **The level primes lie in `S₀(ℓ)`** (PROVED): a prime of `2 N`, `N` the least level of
`E_ℓ`, is two or a prime of bad reduction (`LevelSupport` at the level of the functional
equation, which is the least level by `ModularNewform`), hence divides `6ℓ`. -/
theorem levelPrimes_subset_S0 (hℓ : 0 < ℓ) (hLS : Nonvanishing.FromRC8.LevelSupport)
    (hM : ModularNewform) {w : ℤ} (hw : RootNumber (Ecurve ℓ) w) :
    levelPrimes ℓ ⊆ Wiring.S0 ℓ := by
  let hE : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hℓ
  have hN := rootNumberAt_newformLevel hw hM
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp) with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h]
    simp [Wiring.S0]
  · have hbad := hLS _ hE _ w hN p hpp h
    refine Nonvanishing.bad_curve_mem (m := (ℓ : ℤ)) (by simp [Wiring.S0])
      (by simp [Wiring.S0]) ?_ p hpp ?_
    · intro q hq hd
      simp [Wiring.S0, Nat.mem_primeFactors, hq, hℓ.ne', (show q ∣ ℓ by exact_mod_cast hd)]
    · simpa [Ecurve] using hbad

end ZInQ.Manuscript.RC.KSplitSeedDischarge
