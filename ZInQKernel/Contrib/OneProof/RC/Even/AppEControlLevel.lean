import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlSkeleton

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): Kato's tower level of a family

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, (K1): Kato's place set is `S = prime(2NF)`. For
the étale–Galois comparison, Kato's tower level `M` must satisfy `prime(h) ⊆ prime(2M)` (the twisted
coefficients are unramified outside `prime(2M)`) and `prime(2M) ⊆ act ∪ unused ∪ fix` (inflation into the
six-term group). Both hold with `M = N · ∏_{p ∈ support} p`, one level for the whole family:

* `famS_eq_primeFactors` (PROVED): the six-term place set of every constituent is
  `prime(2 · N · ∏_{p ∈ support} p)`.
* `primes_h_subset_famS` (PROVED): `prime(h) ⊆ act ∪ unused ∪ fix`.
* `EllKatoUniform.withMk` (a definition) replaces the tower level in the uniform data; the uniform
  constants `CE`, `Ce` do not involve it (`withMk_CE`, `withMk_Ce`, by `rfl`), so the assembly can use one
  tower level per family with the same constants.
-/

universe u v w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53

/-- The primes of the family support are prime (PROVED). -/
theorem prime_of_mem_support {N : ℕ} (fam : BinaryFamily N) {p : ℕ} (hp : p ∈ fam.support) :
    p.Prime := by
  simp only [BinaryFamily.support, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Nat.mem_primeFactors] at hp
  obtain ⟨_, hp, -, -⟩ := hp
  exact hp

/-- The primes of a constituent lie in the family support (PROVED). -/
theorem mem_support_of_dvd {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) {p : ℕ}
    (hp : p.Prime) (hph : (p : ℤ) ∣ fam.h x) : p ∈ fam.support := by
  simp only [BinaryFamily.support, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Nat.mem_primeFactors]
  refine ⟨x, hp, Int.natCast_dvd.mp hph, ?_⟩
  intro h0
  have hx := (fam.odd x)
  rw [Int.natAbs_eq_zero.mp h0] at hx
  exact absurd hx (by decide)

/-- **The six-term place set of a constituent is `prime(2 · N · ∏_{p ∈ support} p)`**, the same for
every constituent of the family (PROVED). -/
theorem famS_eq_primeFactors {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    famS N fam x = (2 * (N * ∏ p ∈ fam.support, p)).primeFactors := by
  have hprod0 : (∏ p ∈ fam.support, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hr => (prime_of_mem_support fam hr).ne_zero
  have hpf : (∏ p ∈ fam.support, p).primeFactors = fam.support :=
    Nat.primeFactors_prod fun _ hr => prime_of_mem_support fam hr
  rw [← mul_assoc, Nat.primeFactors_mul (mul_ne_zero two_ne_zero hN) hprod0, hpf]
  ext q
  simp only [famS, ellS, activePrimes, unusedPrimes, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((⟨hq, -⟩ | ⟨hq, -⟩) | hq)
    · have hq' := Nat.mem_primeFactors.mp hq
      exact Or.inr (mem_support_of_dvd fam x hq'.1 (Int.natCast_dvd.mpr hq'.2.1))
    · exact Or.inr hq
    · exact Or.inl hq
  · rintro (hq | hq)
    · exact Or.inr hq
    · by_cases hqh : (q : ℤ) ∣ fam.h x
      · have hqp := prime_of_mem_support fam hq
        by_cases hqN : q ∣ N
        · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hqp, dvd_mul_of_dvd_right hqN 2,
            mul_ne_zero two_ne_zero hN⟩)
        · refine Or.inl (Or.inl ⟨Nat.mem_primeFactors.mpr ⟨hqp, Int.natCast_dvd.mp hqh, ?_⟩, hqN⟩)
          intro h0
          have hx := (fam.odd x)
          rw [Int.natAbs_eq_zero.mp h0] at hx
          exact absurd hx (by decide)
      · exact Or.inl (Or.inr ⟨hq, hqh⟩)

/-- **The primes of `h` lie in the six-term place set** (PROVED). -/
theorem primes_h_subset_famS {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    (fam.h x).natAbs.primeFactors ⊆ famS N fam x := by
  intro p hp
  rw [famS_eq_primeFactors hN fam x]
  have hp' := Nat.mem_primeFactors.mp hp
  have hprod0 : (∏ p ∈ fam.support, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hr => (prime_of_mem_support fam hr).ne_zero
  have hmem : p ∈ fam.support := mem_support_of_dvd fam x hp'.1 (Int.natCast_dvd.mpr hp'.2.1)
  refine Nat.mem_primeFactors.mpr ⟨hp'.1, ?_, mul_ne_zero two_ne_zero (mul_ne_zero hN hprod0)⟩
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) N) 2

/-- The family tower level `N · ∏_{p ∈ support} p` is nonzero (PROVED). -/
theorem famLevel_ne_zero {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N) :
    N * ∏ p ∈ fam.support, p ≠ 0 :=
  mul_ne_zero hN (Finset.prod_ne_zero_iff.mpr fun _ hr => (prime_of_mem_support fam hr).ne_zero)

section WithMk

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **The uniform data with Kato's tower level replaced** (a definition). -/
def EllKatoUniform.withMk (K : EllKatoUniform ℓ N hℓ hNp L cE) (M : ℕ) [NeZero M] :
    EllKatoUniform ℓ N hℓ hNp L cE :=
  { K with Mk := M, hMk := inferInstance }

/-- The tower level of `withMk` (by definition). -/
theorem EllKatoUniform.withMk_Mk (K : EllKatoUniform ℓ N hℓ hNp L cE) (M : ℕ) [NeZero M] :
    (K.withMk M).Mk = M :=
  rfl

/-- `CE` does not involve the tower level (by definition). -/
theorem EllKatoUniform.withMk_CE (K : EllKatoUniform ℓ N hℓ hNp L cE) (M : ℕ) [NeZero M] :
    (K.withMk M).CE = K.CE :=
  rfl

/-- `Ce` does not involve the tower level (by definition). -/
theorem EllKatoUniform.withMk_Ce (K : EllKatoUniform ℓ N hℓ hNp L cE) (M : ℕ) [NeZero M] :
    (K.withMk M).Ce = K.Ce :=
  rfl

end WithMk

end ZInQ.Manuscript.RC.Even.ExpStar
