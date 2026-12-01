import ZInQKernel.Contrib.OneProof.AppEK1.KatoIwasawaPrint
import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
import ZInQKernel.Contrib.OneProof.AppEK1.CentralKummerTwo

/-!
# The partition of the places of `S = prime(2NF)` used in (E.8)

Manuscript App. E, tex 7755–7771: for a constituent `x` of a binary family, the places of
`S = prime(2NF)` split into the unused good primes of `h(x)`, the active good primes of `h(x)`,
and the fixed places `prime(2N)`.

* `placesOf fam s`: the places of `S` whose rational prime lies in `s`;
* `UPl`, `ActPl`, `RmPl`: the unused, active and fixed places;
* `famPlaceSet_partition` and the three disjointness statements: the partition;
* `sum_UPl`, `card_ActPl`: the natural generator is a bijection from `UPl` onto the unused
  primes and from `ActPl` onto the active primes;
* `placeTwo_mem_famPlaceSet`: the place above `2` lies in `S`.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.AppEK1
open Rat.HeightOneSpectrum

/-! ### Places of `ℚ` and their natural generators -/

/-- Membership in a place of `ℚ` is read off after the identification `𝓞 ℚ ≃ ℤ`. -/
theorem mem_iff_mem_map_intEquiv (v : HeightOneSpectrum (𝓞 ℚ)) (a : 𝓞 ℚ) :
    a ∈ v.asIdeal ↔
      Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) a ∈
        v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
  constructor
  · exact Ideal.mem_map_of_mem _
  · intro h
    obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_of_equiv _ _).1 h
    rwa [← (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective hba]

/-- A natural number lies in a place `v` of `ℚ` iff the natural generator of `v` divides it. -/
theorem natCast_mem_iff_natGenerator_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ natGenerator v ∣ n := by
  rw [natGenerator_dvd_iff, mem_iff_mem_map_intEquiv, map_natCast]

/-- A rational prime in a place `v` is the natural generator of `v`. -/
theorem natGenerator_eq_of_mem {v : HeightOneSpectrum (𝓞 ℚ)} {p : ℕ} (hp : p.Prime)
    (h : (p : 𝓞 ℚ) ∈ v.asIdeal) : natGenerator v = p :=
  (Nat.prime_dvd_prime_iff_eq (prime_natGenerator v) hp).1
    ((natCast_mem_iff_natGenerator_dvd v p).1 h)

/-- A place of `ℚ` is determined by its natural generator. -/
theorem natGenerator_injective :
    Function.Injective (natGenerator : HeightOneSpectrum (𝓞 ℚ) → ℕ) := by
  intro v w h
  have hvw := span_natGenerator v
  rw [h, span_natGenerator w] at hvw
  refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
  rw [mem_iff_mem_map_intEquiv v, mem_iff_mem_map_intEquiv w, hvw]

/-- Every rational prime is the natural generator of a place of `ℚ`. -/
theorem exists_natGenerator_eq {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), natGenerator v = p := by
  have hne : Ideal.span {(p : 𝓞 ℚ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have hu' := hu.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    rw [map_natCast, Int.isUnit_iff] at hu'
    rcases hu' with h1 | h1
    · exact hp.one_lt.ne' (by exact_mod_cast h1)
    · omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hpM : (p : 𝓞 ℚ) ∈ M := hle (Ideal.mem_span_singleton_self _)
  have hbot : M ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.mem_bot] at hpM
    exact hp.ne_zero (by exact_mod_cast hpM)
  exact ⟨⟨M, hM.isPrime, hbot⟩, natGenerator_eq_of_mem hp hpM⟩

/-! ### The places of `S` -/

variable {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)

/-- A place lies in `S` iff its natural generator is a prime factor of `2·N·F`. -/
theorem mem_famPlaceSet_iff (v : HeightOneSpectrum (𝓞 ℚ)) :
    v ∈ famPlaceSet fam ↔ natGenerator v ∈ (2 * N * supportProduct fam).primeFactors := by
  rw [mem_famPlaceSet]
  constructor
  · rintro ⟨p, hp, hpv⟩
    rwa [natGenerator_eq_of_mem (Nat.prime_of_mem_primeFactors hp) hpv]
  · intro h
    exact ⟨natGenerator v, h, (natCast_mem_iff_natGenerator_dvd v _).2 dvd_rfl⟩

/-- The places of `S` whose rational prime lies in `s`. -/
def placesOf (s : Finset ℕ) : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :=
  (famPlaceSet fam).filter (fun v => Rat.HeightOneSpectrum.natGenerator v ∈ s)

/-- The unused good places of the constituent `x`. -/
def UPl := placesOf fam (unusedPrimes fam.support (fam.h x))

/-- The active good places of the constituent `x`. -/
def ActPl := placesOf fam (activePrimes (fam.h x) N)

/-- The fixed places `prime(2N)`. -/
def RmPl := placesOf fam (2 * N).primeFactors

theorem disjoint_placesOf {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (placesOf fam s) (placesOf fam t) := by
  rw [Finset.disjoint_left]
  intro v hs ht
  exact Finset.disjoint_left.1 h (Finset.mem_filter.1 hs).2 (Finset.mem_filter.1 ht).2

/-- If the primes of `s` are prime factors of `2·N·F`, the natural generator maps
`placesOf fam s` onto `s`. -/
theorem image_placesOf {s : Finset ℕ} (hs : s ⊆ (2 * N * supportProduct fam).primeFactors) :
    (placesOf fam s).image natGenerator = s := by
  ext q
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.1 hv).2
  · intro hq
    obtain ⟨v, hv⟩ := exists_natGenerator_eq (Nat.prime_of_mem_primeFactors (hs hq))
    refine ⟨v, Finset.mem_filter.2 ⟨(mem_famPlaceSet_iff fam v).2 ?_, ?_⟩, hv⟩
    · rw [hv]; exact hs hq
    · rw [hv]; exact hq

theorem two_mul_ne_zero (hN : N ≠ 0) : 2 * N * supportProduct fam ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero hN) (supportProduct_ne_zero fam)

/-- The support primes are prime factors of `2·N·F`. -/
theorem support_subset_primeFactors (hN : N ≠ 0) :
    fam.support ⊆ (2 * N * supportProduct fam).primeFactors := by
  intro q hq
  obtain ⟨x', -, hqx⟩ := Finset.mem_biUnion.1 hq
  exact Nat.primeFactors_mono ((Nat.dvd_of_mem_primeFactors hqx).trans
    ((oddConductor_dvd_supportProduct fam x').trans (dvd_mul_left _ _))) (two_mul_ne_zero fam hN)
    (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hqx, dvd_rfl,
      (Nat.prime_of_mem_primeFactors hqx).ne_zero⟩)

theorem unusedPrimes_subset (hN : N ≠ 0) :
    unusedPrimes fam.support (fam.h x) ⊆ (2 * N * supportProduct fam).primeFactors :=
  (Finset.filter_subset _ _).trans (support_subset_primeFactors fam hN)

theorem activePrimes_subset (hN : N ≠ 0) :
    activePrimes (fam.h x) N ⊆ (2 * N * supportProduct fam).primeFactors :=
  (Finset.filter_subset _ _).trans (Nat.primeFactors_mono
    ((oddConductor_dvd_supportProduct fam x).trans (dvd_mul_left _ _)) (two_mul_ne_zero fam hN))

/-! ### The partition -/

open scoped Classical in
theorem famPlaceSet_partition (hN : N ≠ 0) : famPlaceSet fam = UPl fam x ∪ ActPl fam x ∪ RmPl fam := by
  ext v
  simp only [Finset.mem_union, UPl, ActPl, RmPl, placesOf, Finset.mem_filter]
  constructor
  · intro hv
    have hg := (mem_famPlaceSet_iff fam v).1 hv
    set g := natGenerator v with hgdef
    have hgp : g.Prime := prime_natGenerator v
    have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN
    by_cases hgf : g ∈ (2 * N).primeFactors
    · exact Or.inr ⟨hv, hgf⟩
    have hgF : g ∣ supportProduct fam := by
      rcases (Nat.Prime.dvd_mul hgp).1 (Nat.dvd_of_mem_primeFactors hg) with h | h
      · exact absurd (Nat.mem_primeFactors.2 ⟨hgp, h, h2N⟩) hgf
      · exact h
    have hgS : g ∈ fam.support := by
      obtain ⟨q, hq, hgq⟩ := (Prime.dvd_finsetProd_iff hgp.prime _).1 hgF
      obtain ⟨x', -, hqx⟩ := Finset.mem_biUnion.1 hq
      rwa [(Nat.prime_dvd_prime_iff_eq hgp (Nat.prime_of_mem_primeFactors hqx)).1 hgq]
    by_cases hgh : (g : ℤ) ∣ fam.h x
    · refine Or.inl (Or.inr ⟨hv, ?_⟩)
      simp only [activePrimes, Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨hgp, Int.natCast_dvd.1 hgh, Int.natAbs_ne_zero.2 (fam.sqfree x).ne_zero⟩, ?_⟩
      intro hgN
      exact hgf (Nat.mem_primeFactors.2 ⟨hgp, hgN.mul_left 2, h2N⟩)
    · exact Or.inl (Or.inl ⟨hv, Finset.mem_filter.2 ⟨hgS, hgh⟩⟩)
  · rintro ((⟨hv, -⟩ | ⟨hv, -⟩) | ⟨hv, -⟩) <;> exact hv

theorem disjoint_UPl_ActPl : Disjoint (UPl fam x) (ActPl fam x) :=
  disjoint_placesOf fam (active_unused_disjoint N fam.support (fam.h x)).symm

theorem disjoint_UPl_RmPl : Disjoint (UPl fam x) (RmPl fam) :=
  disjoint_placesOf fam (unused_disjoint_fixed fam x)

theorem disjoint_ActPl_RmPl : Disjoint (ActPl fam x) (RmPl fam) :=
  disjoint_placesOf fam (active_fixed_disjoint N (fam.odd x))

/-! ### The natural generator as a bijection -/

theorem sum_UPl (hN : N ≠ 0) (f : ℕ → ℤ) :
    ∑ v ∈ UPl fam x, f (Rat.HeightOneSpectrum.natGenerator v) = ∑ q ∈ unusedPrimes fam.support (fam.h x), f q := by
  conv_rhs => rw [← image_placesOf fam (unusedPrimes_subset fam x hN)]
  rw [Finset.sum_image natGenerator_injective.injOn]
  rfl

theorem card_ActPl (hN : N ≠ 0) : (ActPl fam x).card = (activePrimes (fam.h x) N).card := by
  conv_rhs => rw [← image_placesOf fam (activePrimes_subset fam x hN)]
  rw [Finset.card_image_of_injOn natGenerator_injective.injOn]
  rfl

/-! ### The place above `2` -/

/-- The natural generator of the place above `2` is `2`. -/
theorem natGenerator_placeTwo_eq : natGenerator placeTwo = 2 :=
  natGenerator_eq_of_mem Nat.prime_two (by exact_mod_cast two_mem_placeTwo)

theorem placeTwo_mem_famPlaceSet (hN : N ≠ 0) : placeTwo ∈ famPlaceSet fam := by
  rw [mem_famPlaceSet_iff, natGenerator_placeTwo_eq]
  exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, (dvd_mul_right 2 N).mul_right _,
    two_mul_ne_zero fam hN⟩

end ZInQ.Manuscript.Ms2AppE

end
