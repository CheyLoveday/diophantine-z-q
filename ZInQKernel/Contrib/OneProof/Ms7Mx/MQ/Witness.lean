import ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN

/-!
# Theorem 5.3, the manuscript rows: the torsion-ramification exclusion `T` and `hTa`

The binders `T : ℕ → ℤ → Finset ℕ` and `hTa : ∀ ℓ h, T ℓ h ⊆ avoidSet ℓ h` of the headlines
`Ms78Final.restrictedConverseGenuine_of_leavesMS78N` and `restrictedConverseGenuine_of_leavesMS78`,
witnessed. When the companion unit is chosen the manuscript excludes "the fixed odd support, the
ramification support of `E[8]`, and the exceptional imaginary fields" (tex 2596–2599); the
ramification support of `ℚ(E[8])` lies in the primes of `2N`. The witness is the set of primes of
`2N` (`CompanionUnit.levelPrimes`, which contains that support); it lies in the avoidance set
`S₀ ∪ primes(h) ∪ primes(N)` because `2 ∈ S₀` (tex 2343–2347). Under `hTa` the binder is inert:
the exclusions `Sold ∪ T ∪ primes(h)` are the same set for every admissible `T`.

* `torsionExclusion` (definition), `torsionExclusion_subset_avoidSet` (PROVED);
* fit `example`s at the two headlines.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields (avoidSet S0_subset_avoidSet)

/-- **The torsion-ramification exclusion** (tex 2596–2599): the primes of `2N`, `N` the level of
`E_ℓ`. Kind: definition. -/
def torsionExclusion (ℓ : ℕ) (_h : ℤ) : Finset ℕ :=
  CompanionUnit.levelPrimes ℓ

/-- **It lies in the avoidance set** (tex 2343–2347, 2596–2599): a prime of `2N` is `2`, which
lies in `S₀`, or divides `N`. Kind: PROVED. -/
theorem torsionExclusion_subset_avoidSet (ℓ : ℕ) (h : ℤ) :
    torsionExclusion ℓ h ⊆ avoidSet ℓ h := by
  intro p hp
  rw [torsionExclusion, CompanionUnit.levelPrimes, Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpd, h0⟩ := hp
  rcases (Nat.Prime.dvd_mul hpp).1 hpd with h2 | hN
  · rw [(Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 h2]
    exact S0_subset_avoidSet ℓ h (by simp [S0])
  · unfold avoidSet
    refine Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hpp, hN, ?_⟩)
    rintro hz
    exact h0 (by rw [hz, mul_zero])

/-- **Fit with the headline `restrictedConverseGenuine_of_leavesMS78N`** (PROVED): the binders
`T` and `hTa` filled by the witnesses. -/
example := Ms78Final.restrictedConverseGenuine_of_leavesMS78N (T := torsionExclusion)
  (hTa := torsionExclusion_subset_avoidSet)

/-- **Fit with the headline `restrictedConverseGenuine_of_leavesMS78`** (PROVED). -/
example := Ms78Final.restrictedConverseGenuine_of_leavesMS78 (T := torsionExclusion)
  (hTa := torsionExclusion_subset_avoidSet)

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
