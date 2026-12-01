import ZInQKernel.Contrib.OneProof.Ms2Final.Final

/-!
# The support of the coefficient datum

Manuscript `diophantine_zq.tex`, the coefficient conventions (tex 2747–2781: one finite
elementary abelian two-group, common local squareclasses at `2N`, the varying character trivial
at `2N`), the finite support of a coefficient source containing two (tex 2016), and the places
of `K` above the support (tex 4469).

The post leaves took the support `S` of the coefficient datum over `K = ℚ(√k)` as free data with
the condition `hS6` that the places above `6ℓ` lie in `S` (it gives the full two-torsion,
`pkg2_full`). Here `S` is pinned: it is the set of places of `K` above the rational support of the
datum (`placesAboveSupport`), and `hS6` is PROVED from the support construction, which contains
`S₀(ℓ) = {2, 3} ∪ primes(ℓ)` (`placesAboveSupport_six`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Interface

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53

/-- **The places of `K` above a finite set of rational primes** (definition). -/
def placesAboveSupport (K : Type*) [Field K] [NumberField K] (S : Finset ℕ) :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ p ∈ S, ((p : ℕ) : 𝓞 K) ∈ v.asIdeal}

/-- A prime ideal containing a positive integer contains one of its prime factors (PROVED). -/
theorem exists_primeFactor_mem {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : n ≠ 0) (h : ((n : ℕ) : 𝓞 K) ∈ v.asIdeal) :
    ∃ p ∈ n.primeFactors, ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [Nat.cast_one] at h
      exact absurd ((Ideal.eq_top_iff_one _).mpr h) v.isPrime.ne_top
    · have hp := Nat.minFac_prime h1
      obtain ⟨m, hmn⟩ := Nat.minFac_dvd n
      have hm : m ≠ 0 := by
        rintro rfl
        exact hn (by rw [hmn, mul_zero])
      have h' : ((n.minFac : ℕ) : 𝓞 K) * ((m : ℕ) : 𝓞 K) ∈ v.asIdeal := by
        rw [← Nat.cast_mul, ← hmn]
        exact h
      rcases v.isPrime.mem_or_mem h' with h2 | h2
      · exact ⟨_, Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn⟩, h2⟩
      · have hlt : m < n := by
          rw [hmn]
          exact lt_mul_left (Nat.pos_of_ne_zero hm) hp.one_lt
        obtain ⟨q, hq, hq'⟩ := ih m hlt hm h2
        have hq2 := Nat.mem_primeFactors.mp hq
        exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq2.1, hmn ▸ dvd_mul_of_dvd_right hq2.2.1 _, hn⟩,
          hq'⟩

/-- **The places above `6ℓ` lie above the support** (PROVED) whenever the support contains
`S₀(ℓ)` and `ℓ > 0`. -/
theorem placesAboveSupport_six {K : Type*} [Field K] [NumberField K] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {S : Finset ℕ} (hS : S0 ℓ ⊆ S) :
    ∀ v : HeightOneSpectrum (𝓞 K), ((6 * ℓ : ℕ) : 𝓞 K) ∈ v.asIdeal →
      v ∈ placesAboveSupport K S := by
  intro v hv
  obtain ⟨p, hp, hmem⟩ := exists_primeFactor_mem v (by positivity) hv
  refine ⟨p, hS ?_, hmem⟩
  have hp' := Nat.mem_primeFactors.mp hp
  have h6 : (6 * ℓ).primeFactors = ({2, 3} : Finset ℕ) ∪ ℓ.primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) hℓ.ne']
    congr 1
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  rw [h6] at hp
  simp only [S0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  tauto

end ZInQ.Contrib.OneProof.Ms3Interface
