import Mathlib

/-!
# The two primes above a split rational prime in a quadratic field

Elementary algebraic number theory used for the chain places of the staged presentation
(manuscript `diophantine_zq.tex`, tex 4142–4146: the two places of a step are the two primes above
the unused prime, swapped by conjugation). Mathlib only.

* `splitPair_of_mul` (PROVED): in a quadratic number field `K`, if `(p) = v w` with `v ≠ w`, then
  every prime containing `p` is `v` or `w`, both have norm `p`, and the nontrivial automorphism
  `κ` maps `v` to `w` (Galois transitivity on the primes above `p`).

Kind: PROVED.
-/

namespace ZInQ.Manuscript.Ms4Address.SplitPairAux

open NumberField IsDedekindDomain

/-- A nonzero prime ideal of `ℤ` containing a prime `p` is `(p)`. PROVED. -/
theorem under_eq_span {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K)) (hpv : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal) :
    Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  refine (hmax.eq_of_le ?_ ?_).symm
  · intro h
    apply v.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : ℤ) ∈ Ideal.under ℤ v.asIdeal := by rw [h]; trivial
    simpa [Ideal.under, Ideal.mem_comap] using this
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change (algebraMap ℤ (𝓞 K) (p : ℤ)) ∈ v.asIdeal
    simpa using hpv

theorem splitPair_of_mul {K : Type} [Field K] [NumberField K]
    (h2 : Module.finrank ℚ K = 2) (κ : K ≃+* K) (hκ : κ ≠ RingEquiv.refl K)
    {p : ℕ} (hp : p.Prime)
    (v w : HeightOneSpectrum (𝓞 K))
    (hmul : v.asIdeal * w.asIdeal = Ideal.span {(((p : ℤ) : 𝓞 K))})
    (hne : v ≠ w) :
    w.asIdeal = Ideal.map (↑(NumberField.RingOfIntegers.mapRingEquiv κ)) v.asIdeal ∧
    (∀ I : Ideal (𝓞 K), I.IsPrime → ((p : ℕ) : 𝓞 K) ∈ I → I = v.asIdeal ∨ I = w.asIdeal) ∧
    Nat.card (𝓞 K ⧸ v.asIdeal) = p ∧ Nat.card (𝓞 K ⧸ w.asIdeal) = p := by
  have hp0 : (((p : ℤ) : 𝓞 K)) = ((p : ℕ) : 𝓞 K) := Int.cast_natCast p
  rw [hp0] at hmul
  have hpvw : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal * w.asIdeal := by
    rw [hmul]; exact Ideal.mem_span_singleton_self _
  have hpv : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := Ideal.mul_le_left hpvw
  have hpw : ((p : ℕ) : 𝓞 K) ∈ w.asIdeal := Ideal.mul_le_right hpvw
  -- the primes above `p`
  have habove : ∀ I : Ideal (𝓞 K), I.IsPrime → ((p : ℕ) : 𝓞 K) ∈ I →
      I = v.asIdeal ∨ I = w.asIdeal := by
    intro I hI hpI
    have hle : v.asIdeal * w.asIdeal ≤ I := by
      rw [hmul, Ideal.span_le, Set.singleton_subset_iff]; exact hpI
    rcases (hI.mul_le).mp hle with h | h
    · exact Or.inl (v.isMaximal.eq_of_le hI.ne_top h).symm
    · exact Or.inr (w.isMaximal.eq_of_le hI.ne_top h).symm
  -- the norms
  have hnorm : Ideal.absNorm v.asIdeal * Ideal.absNorm w.asIdeal = p ^ 2 := by
    rw [← map_mul, hmul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, h2]
  have hv1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h =>
    v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hw1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h =>
    w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hvp : Ideal.absNorm v.asIdeal = p := by
    obtain ⟨k, hk, hkv⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hnorm)
    interval_cases k
    · exact absurd (by simpa using hkv) hv1
    · simpa using hkv
    · exfalso
      rw [hkv] at hnorm
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      exact hw1 (by nlinarith [Nat.eq_of_mul_eq_mul_left hp2 (hnorm.trans (mul_one _).symm)])
  have hwp : Ideal.absNorm w.asIdeal = p := by
    rw [hvp, sq] at hnorm
    exact Nat.eq_of_mul_eq_mul_left hp.pos hnorm
  have hcard : ∀ I : Ideal (𝓞 K), Nat.card (𝓞 K ⧸ I) = Ideal.absNorm I := fun I => by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨?_, habove, by rw [hcard, hvp], by rw [hcard, hwp]⟩
  -- the conjugate of `v`
  set κ' : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv κ with hκ'
  have : (Ideal.map κ' v.asIdeal).IsPrime := Ideal.map_isPrime_of_equiv κ'
  have hpmem : ((p : ℕ) : 𝓞 K) ∈ Ideal.map κ' v.asIdeal := by
    rw [Ideal.mem_map_of_equiv]
    exact ⟨(p : 𝓞 K), hpv, map_natCast κ' p⟩
  rcases habove _ inferInstance hpmem with hv' | hw'
  · exfalso
    have : Algebra.IsQuadraticExtension ℚ K := ⟨h2⟩
    have : IsGalois ℚ K := Algebra.IsQuadraticExtension.isGalois ℚ K
    have hund : Ideal.under ℤ v.asIdeal = Ideal.under ℤ w.asIdeal := by
      rw [under_eq_span hp v hpv, under_eq_span hp w hpw]
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 K) Gal(K/ℚ)
      v.asIdeal w.asIdeal hund
    -- `κ` as an element of the Galois group
    let κa : Gal(K/ℚ) := AlgEquiv.ofRingEquiv (f := κ) (fun q => map_ratCast κ q)
    have hκa : κa ≠ 1 := by
      intro h
      apply hκ
      ext y
      have := congrArg (fun σ : Gal(K/ℚ) => σ y) h
      simpa [κa] using this
    -- every element of the Galois group is `1` or `κa`
    have hcard2 : Nat.card Gal(K/ℚ) = 2 := by
      rw [IsGalois.card_aut_eq_finrank, h2]
    have hg' : g = 1 ∨ g = κa := by
      by_contra hc
      push Not at hc
      have h3 : 3 ≤ Nat.card Gal(K/ℚ) := by
        classical
        have : Fintype Gal(K/ℚ) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        have hs : ({1, κa, g} : Finset Gal(K/ℚ)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hc.2)]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hκa, Ne.symm hc.1⟩
        rw [← hs]
        exact Finset.card_le_univ _
      omega
    apply hne
    rcases hg' with rfl | rfl
    · ext1
      rw [hg, one_smul]
    · ext1
      rw [hg, Ideal.pointwise_smul_def]
      have hhom : (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) κa) = (κ' : 𝓞 K →+* 𝓞 K) := by
        ext y
        rfl
      rw [hhom]
      exact hv'.symm
  · exact hw'.symm

end ZInQ.Manuscript.Ms4Address.SplitPairAux
