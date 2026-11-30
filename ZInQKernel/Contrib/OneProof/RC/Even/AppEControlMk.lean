import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlLevel

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the Kato level of a family and the six-term place set

The étale–Galois comparison is stated at `G_{prime(2M)}`, the six-term module of a constituent at
`famS N fam x = prime(2·N·∏ support)`. A per-family Kato level `M` with `prime(2M) = famS` is needed:

* `primeFactors_familyF` (PROVED): `prime(F) = support` for `F = familyF fam = lcm_x |h x|`;
* `primeFactors_two_mul_N_familyF` (PROVED): `prime(2·(N·F)) = famS N fam x` (unconditional);
* `primeFactors_two_mul_ellFamilyM` (PROVED): `prime(2·ellFamilyM ℓ fam) = prime(2·(3ℓ·F)) = famS N fam x`
  when, in addition to the pin `EllPinnedN ℓ N` (`3 ∣ N`, `prime(ℓ) ⊆ prime(N)`), `prime(N) ⊆ prime(6ℓ)`.
  Without that extra condition the equality can fail (a prime of `N` outside `{2, 3} ∪ prime(ℓ) ∪ support`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.GaloisPT

/-- **The primes of `familyF` are the support** (PROVED). -/
theorem primeFactors_familyF {N : ℕ} (fam : BinaryFamily N) :
    (familyF fam).primeFactors = fam.support := by
  ext q
  constructor
  · intro hq
    obtain ⟨hqp, hqF, -⟩ := Nat.mem_primeFactors.mp hq
    have hdvd : familyF fam ∣ ∏ x, (fam.h x).natAbs :=
      Finset.lcm_dvd fun x _ => Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
    obtain ⟨x, -, hx⟩ := (Nat.Prime.prime hqp).exists_mem_finset_dvd (hqF.trans hdvd)
    have hx0 : (fam.h x).natAbs ≠ 0 := by
      intro h0
      have ho := fam.odd x
      rw [Int.natAbs_eq_zero.mp h0] at ho
      exact absurd ho (by decide)
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, Nat.mem_primeFactors.mpr ⟨hqp, hx, hx0⟩⟩
  · intro hq
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqx, -⟩ := Nat.mem_primeFactors.mp hx
    exact Nat.mem_primeFactors.mpr ⟨hqp, hqx.trans (natAbs_dvd_familyF fam x), familyF_ne_zero fam⟩

/-- **`prime(2·(N·familyF)) = famS`** (PROVED, unconditional). -/
theorem primeFactors_two_mul_N_familyF {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) : (2 * (N * familyF fam)).primeFactors = famS N fam x := by
  have hprod0 : (∏ p ∈ fam.support, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hr => (prime_of_mem_support fam hr).ne_zero
  have hpf : (∏ p ∈ fam.support, p).primeFactors = fam.support :=
    Nat.primeFactors_prod fun _ hr => prime_of_mem_support fam hr
  rw [famS_eq_primeFactors hN fam x, ← mul_assoc, ← mul_assoc,
    Nat.primeFactors_mul (mul_ne_zero two_ne_zero hN) (familyF_ne_zero fam),
    Nat.primeFactors_mul (mul_ne_zero two_ne_zero hN) hprod0, primeFactors_familyF, hpf]

/-- **`prime(2·ellFamilyM ℓ fam) = famS`** (PROVED) under the pin and `prime(N) ⊆ prime(6ℓ)`. -/
theorem primeFactors_two_mul_ellFamilyM {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N)
    (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    (2 * ellFamilyM ℓ fam).primeFactors = famS N fam x := by
  rw [← primeFactors_two_mul_N_familyF hNp.ne_zero fam x]
  have h6 : (2 * ellFamilyM ℓ fam) = (6 * ℓ) * familyF fam := by
    simp only [ellFamilyM]
    ring
  have h2N : 2 * (N * familyF fam) = (2 * N) * familyF fam := by ring
  rw [h6, h2N, Nat.primeFactors_mul (by positivity) (familyF_ne_zero fam),
    Nat.primeFactors_mul (mul_ne_zero two_ne_zero hNp.ne_zero) (familyF_ne_zero fam)]
  congr 1
  ext q
  constructor
  · intro hq
    obtain ⟨hqp, hq6, -⟩ := Nat.mem_primeFactors.mp hq
    refine Nat.mem_primeFactors.mpr ⟨hqp, ?_, mul_ne_zero two_ne_zero hNp.ne_zero⟩
    rcases (Nat.Prime.dvd_mul hqp).mp hq6 with h6' | hqℓ
    · have h6'' : q ∣ 2 * 3 := h6'
      rcases (Nat.Prime.dvd_mul hqp).mp h6'' with hq2 | hq3
      · exact dvd_mul_of_dvd_left hq2 N
      · exact dvd_mul_of_dvd_right (hq3.trans hNp.three_dvd) 2
    · have hqN := hNp.primeFactors_subset (Nat.mem_primeFactors.mpr ⟨hqp, hqℓ, hℓ⟩)
      exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hqN).2.1 2
  · intro hq
    obtain ⟨hqp, hq2N, -⟩ := Nat.mem_primeFactors.mp hq
    refine Nat.mem_primeFactors.mpr ⟨hqp, ?_, by positivity⟩
    rcases (Nat.Prime.dvd_mul hqp).mp hq2N with hq2 | hqN
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq2 3) ℓ
    · exact (Nat.mem_primeFactors.mp (hN6 (Nat.mem_primeFactors.mpr ⟨hqp, hqN, hNp.ne_zero⟩))).2.1

end ZInQ.Manuscript.RC.Even.ExpStar
