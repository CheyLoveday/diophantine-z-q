import ZInQKernel.Contrib.OneProof.KSplitSeed.OldUnit
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_CompanionUnit_Provider
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_KSplitSeed_Sieve

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.KSplitSeed.OldUnit` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.KSplitSeedDischarge

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenReading
open ZInQ.Manuscript.RC.KSplitOldUnit ZInQ.Manuscript.RC.KSplitSeed
open ZInQ.Manuscript.RC.CompanionUnit PrintsAnalytic
variable {ℓ : ℕ} {C₀ C : CentralNormalizationNC (Ecurve ℓ)} {Sold T : Finset ℕ} {hstar : ℤ}
/-- **The transported lower bound at the selected companion** (PROVED). For the companion
`k = A.k` of a selection `A` and a transported source `G` for `k` on a support `S` containing
the level primes, the initial exclusions and the primes of `k`, the bound `hlow` of
`kSplitSeed_of_packets` holds. The two normalizations only need the same `L_*`. -/
theorem hlow_of_selectionNC (A : SelectionNC C₀ Sold T hstar) {k : ℤ} (hk : k < 0)
    (hkA : k = A.k) {S : Finset ℕ} (G : GenuineEvenSourceNC C hk S)
    (hC : C.Lstar = C₀.Lstar) (hL : levelPrimes ℓ ⊆ S)
    (hX : exclusions Sold T hstar ⊆ S) (hkS : k.natAbs.primeFactors ⊆ S) :
    ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n) := by
  subst hkA
  obtain ⟨hLk, hOldk, hUnit, hOld, hOldLow⟩ :=
    old_transport_inputsNC A.old hk A.oldUnit G.P.hS₀ hL hX hkS
  rw [← hC] at hLk hOldk hOld
  exact transported_lower_of_old_unitNC G hkS A.old.r (C.Lstar (-(A.D₀ : ℤ))) A.old.depth
    (by rw [hC]; exact A.old.ref_ne) hLk hOldk hUnit hOld hOldLow

/-- **`hlow` from a selection and a support containing its final support** (PROVED). -/
theorem hlow_of_selection_finalNC (A : SelectionNC C₀ Sold T hstar) {k : ℤ} (hk : k < 0)
    (hkA : k = A.k) {S : Finset ℕ} (G : GenuineEvenSourceNC C hk S)
    (hC : C.Lstar = C₀.Lstar) (hS : finalSupport ℓ Sold T hstar A.k ⊆ S) :
    ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n) := by
  obtain ⟨hL, hX, hkS⟩ := finalSupport_subset (k := A.k) hS
  exact hlow_of_selectionNC A hk hkA G hC hL hX (by rw [hkA]; exact hkS)

end ZInQ.Manuscript.RC.KSplitSeedDischarge
