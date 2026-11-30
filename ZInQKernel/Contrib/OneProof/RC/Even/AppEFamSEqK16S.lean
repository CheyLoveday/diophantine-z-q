import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituent
import ZInQKernel.Contrib.OneProof.MilneADTII29Printed
import ZInQKernel.Contrib.OneProof.RC.Even.EllPlaces

/-!
# Theorem 5.3, App E for `E_ℓ`: the six-term place set is the cone's place set

The six-term construction for a constituent `x` of a binary family works over the place set `famS N fam x`, and the
Kato cone of the family works over `k16S (ellFamilyM ℓ fam)`, the primes dividing `2M` with `M = 3ℓF`. For a pinned
`N` whose primes lie among those of `6ℓ`, the two sets coincide: both are `{2, 3} ∪ prime(ℓ) ∪ prime(F)`. So the
whole argument can be instantiated at one set of places.
-/

namespace ZInQ.Manuscript.RC.Even.AssembledV2

open ZInQ.Manuscript.RC.Even

/-- A prime dividing a finite `lcm` divides one of its terms. -/
theorem prime_dvd_finset_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ} (hp : p.Prime)
    (h : p ∣ s.lcm f) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h; exact absurd h hp.ne_one
  | insert a s ha ih =>
    rw [Finset.lcm_insert] at h
    have h' : p ∣ f a * s.lcm f := h.trans (by
      show Nat.lcm (f a) (s.lcm f) ∣ f a * s.lcm f
      exact Nat.lcm_dvd_mul (f a) (s.lcm f))
    rcases (Nat.Prime.dvd_mul hp).1 h' with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h1
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- **The six-term place set of a constituent is the family's cone place set** (PROVED):
`famS N fam x = k16S (ellFamilyM ℓ fam)` for every `x`, when `N` is pinned and `prime(N) ⊆ prime(6ℓ)`. -/
theorem famS_eq_k16S {ℓ N : ℕ} (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (hℓ : ℓ ≠ 0) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ExpStar.famS N fam x = ZInQ.Contrib.MilneII29Printed.k16S (ellFamilyM ℓ fam) := by
  classical
  have hh0 : ∀ y, fam.h y ≠ 0 := fun y h0 => by
    have := fam.odd y
    rw [h0] at this
    exact absurd (Int.odd_iff.1 this) (by decide)
  have hF0 : familyF fam ≠ 0 := by
    intro h0
    unfold familyF at h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨y, -, hy⟩ := h0
    exact hh0 y (Int.natAbs_eq_zero.1 hy)
  have hM0 : 2 * (3 * ℓ * familyF fam) ≠ 0 :=
    Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero three_ne_zero hℓ) hF0)
  have h2N0 : 2 * N ≠ 0 := Nat.mul_ne_zero two_ne_zero hN.ne_zero
  -- prime divisors of `2N`
  have h2N : ∀ p : ℕ, p.Prime → (p ∣ 2 * N ↔ p = 2 ∨ p = 3 ∨ p ∣ ℓ) := by
    intro p hp
    constructor
    · intro hpd
      rcases (Nat.Prime.dvd_mul hp).1 hpd with h2 | hNd
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
      · have hmem : p ∈ (6 * ℓ).primeFactors :=
          hN6 (Nat.mem_primeFactors.2 ⟨hp, hNd, hN.ne_zero⟩)
        have h6 : p ∣ 6 * ℓ := (Nat.mem_primeFactors.1 hmem).2.1
        rcases (Nat.Prime.dvd_mul hp).1 h6 with h6' | hl
        · have : p ∣ 2 * 3 := by simpa using h6'
          rcases (Nat.Prime.dvd_mul hp).1 this with h2 | h3
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h3))
        · exact Or.inr (Or.inr hl)
    · rintro (rfl | rfl | hl)
      · exact dvd_mul_right 2 N
      · exact dvd_mul_of_dvd_right hN.three_dvd 2
      · have hmem : p ∈ N.primeFactors :=
          hN.primeFactors_subset (Nat.mem_primeFactors.2 ⟨hp, hl, hℓ⟩)
        exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.1 hmem).2.1 2
  -- prime divisors of `F`
  have hFd : ∀ p : ℕ, p.Prime → (p ∣ familyF fam ↔ ∃ y, p ∣ (fam.h y).natAbs) := by
    intro p hp
    constructor
    · intro hpd
      obtain ⟨y, -, hy⟩ := prime_dvd_finset_lcm Finset.univ (fun y => (fam.h y).natAbs) hp hpd
      exact ⟨y, hy⟩
    · rintro ⟨y, hy⟩
      exact hy.trans (Finset.dvd_lcm (Finset.mem_univ y))
  ext p
  simp only [ExpStar.famS, ZInQ.Contrib.GaloisPT.ellS, activePrimes, unusedPrimes,
    ZInQ.Contrib.MilneII29Printed.k16S, ellFamilyM, BinaryFamily.support, Finset.mem_union,
    Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Nat.mem_primeFactors]
  constructor
  · rintro ((⟨⟨hp, hpd, -⟩, -⟩ | ⟨⟨y, hp, hpd, -⟩, -⟩) | ⟨hp, hpd, -⟩)
    · exact ⟨hp, dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((hFd p hp).2 ⟨x, hpd⟩) _) 2, hM0⟩
    · exact ⟨hp, dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((hFd p hp).2 ⟨y, hpd⟩) _) 2, hM0⟩
    · refine ⟨hp, ?_, hM0⟩
      rcases (h2N p hp).1 hpd with rfl | rfl | hl
      · exact dvd_mul_right 2 _
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right 3 ℓ) _) 2
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hl 3) _) 2
  · rintro ⟨hp, hpd, -⟩
    have hcases : p = 2 ∨ p = 3 ∨ p ∣ ℓ ∨ p ∣ familyF fam := by
      rcases (Nat.Prime.dvd_mul hp).1 hpd with h2 | h3lF
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
      · rcases (Nat.Prime.dvd_mul hp).1 h3lF with h3l | hF
        · rcases (Nat.Prime.dvd_mul hp).1 h3l with h3 | hl
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h3))
          · exact Or.inr (Or.inr (Or.inl hl))
        · exact Or.inr (Or.inr (Or.inr hF))
    rcases hcases with h | h | h | hF
    · exact Or.inr ⟨hp, (h2N p hp).2 (Or.inl h), h2N0⟩
    · exact Or.inr ⟨hp, (h2N p hp).2 (Or.inr (Or.inl h)), h2N0⟩
    · exact Or.inr ⟨hp, (h2N p hp).2 (Or.inr (Or.inr h)), h2N0⟩
    · obtain ⟨y, hy⟩ := (hFd p hp).1 hF
      by_cases hx : (p : ℤ) ∣ fam.h x
      · by_cases hpN : p ∣ N
        · exact Or.inr ⟨hp, dvd_mul_of_dvd_right hpN 2, h2N0⟩
        · exact Or.inl (Or.inl ⟨⟨hp, Int.ofNat_dvd_left.1 hx, Int.natAbs_ne_zero.2 (hh0 x)⟩, hpN⟩)
      · exact Or.inl (Or.inr ⟨⟨y, hp, hy, Int.natAbs_ne_zero.2 (hh0 y)⟩, hx⟩)

end ZInQ.Manuscript.RC.Even.AssembledV2
