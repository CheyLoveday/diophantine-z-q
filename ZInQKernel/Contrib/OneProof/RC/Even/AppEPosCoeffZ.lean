import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainScalars

/-!
# NSW (8.6.10)(ii) over abelian groups, and the coefficient-ring form derived from it

* `NSW8610iiZ S`: **PRINTED** (NSW, authors electronic edition 2.3),
  Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.6.10)(ii),
  p. 489, in NSW's own setting: `A` a finite `G_S`-module (an abelian group with a continuous
  action) of order `#A ∈ ℕ(S)`, i.e. every prime factor of `#A` lies in `S`; for `i ≥ 3`,
  restriction `H^i(G_S, A) → ⊕_{𝔭 ∈ S_ℝ} H^i(k_𝔭, A)` is an isomorphism. Here `k = ℚ`, the one
  real place has decomposition group `HrealS S`, and `2 ∈ S`. Readings: (a) `GS S` is
  `G_{S ∪ {∞}}` (definitional: `KS S` imposes no condition at `∞`); (b) `HrealS S` is the
  decomposition group at `∞`, isomorphic to `G(ℂ/ℝ)` (`nswGalCREquivHrealS`, PROVED), and
  `H^i(ℝ, A)` is NSW's notation for its cohomology; (c) NSW's cohomology and restriction are
  continuous cohomology with discrete coefficients and its functoriality along the inclusion
  (Mathlib's `continuousCohomology` / `ContinuousCohomology.map`, definitional). The statement is
  over `ℤ`, so the former TRANSCRIPTION reading (d) on the coefficient ring is not needed.
* `nsw8610ii_of_Z` (PROVED): the leaf gives `NSW8610ii S`, the form with a discrete coefficient
  ring `R` and a module killed by a power of two consumed downstream: a finite abelian group
  killed by `2 ^ k` has order a power of two (Cauchy), and bijectivity of restriction does not
  depend on the scalars (`injective_resCohomology_iff_int`, `surjective_resCohomology_iff_int`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Contrib.GaloisPT

/-- **NSW (8.6.10)(ii)** over abelian groups (PRINTED, NSW, authors electronic edition 2.3;
2nd ed., p. 489): "For `i ⩾ 3`, the restriction map
`H^i(G_S, A) —∼→ ⊕_{𝔭∈S_ℝ} H^i(k_𝔭, A)` is an isomorphism", for a finite `G_S`-module `A` with
`#A ∈ ℕ(S)`. Here `k = ℚ` and `2 ∈ S`; the sum is over the one real place, whose decomposition
group is `HrealS S`; `H^i` is continuous cohomology with discrete coefficients (smooth action:
`ContinuousSMul (GS S) M`). -/
def NSW8610iiZ (S : Finset ℕ) : Prop :=
  2 ∈ S → ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GS S) M] [ContinuousSMul (GS S) M] [Finite M],
    (∀ p ∈ (Nat.card M).primeFactors, p ∈ S) → ∀ i : ℕ, 3 ≤ i →
      Function.Bijective (resCohomology (TauCeti.ofDiscreteModule ℤ (GS S) M) (HrealS S) i).hom

/-- A finite abelian group killed by `2 ^ k` has order a power of two: every prime factor of
its order is `2` (Cauchy's theorem). -/
theorem nswZ_primeFactors_card_subset {M : Type} [AddCommGroup M] [Finite M] {k : ℕ}
    (hM : ∀ m : M, (2 ^ k : ℕ) • m = 0) : ∀ p ∈ (Nat.card M).primeFactors, p = 2 := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ Nat.card M := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := M) p hdvd
  have h2k : p ∣ 2 ^ k := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hM x)
  exact (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h2k)

/-- **The coefficient-ring form** (PROVED from the leaf): `NSW8610iiZ S` gives `NSW8610ii S`. -/
theorem nsw8610ii_of_Z {S : Finset ℕ} (h : NSW8610iiZ S) : NSW8610ii S := by
  intro hS R _ _ _ M _ _ _ _ _ _ _ _ _ hM i hi
  obtain ⟨k, hk⟩ := hM
  have hS' : ∀ p ∈ (Nat.card M).primeFactors, p ∈ S := fun p hp => by
    rw [nswZ_primeFactors_card_subset hk p hp]
    exact hS
  have hb := h hS M hS' i hi
  exact ⟨(injective_resCohomology_iff_int (R := R) M (HrealS S) i).2 hb.1,
    (surjective_resCohomology_iff_int (R := R) M (HrealS S) i).2 hb.2⟩

end ZInQ.Manuscript.RC.Even.AppE

end
