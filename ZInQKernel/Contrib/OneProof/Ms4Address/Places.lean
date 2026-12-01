import ZInQKernel.Contrib.OneProof.Ms2Final.Final

/-!
# Places above integers: the pinned support and the chain places

Manuscript `diophantine_zq.tex`, the support comparisons (tex 3455–3498), Lemma
`ex:arith-common-coordinate` (tex 4142–4146: the chain places lie above the unused primes) and
Lemma `ex:limits-residual-bound` (tex 4489–4490: the support `S₀` is a set of places above
rational integers).

Elementary facts used by the staged presentation of `Ms4Address.Presentation`:

* `placesOf_conj_iff`, `placesTwoN_conj_iff` (PROVED): the places above a rational integer are
  stable under every ring automorphism of `K`;
* `not_mem_of_not_dvd` (PROVED): a place above a rational prime `q` is not above an integer prime
  to `q`;
* `prime_eq_of_mem` (PROVED): a place lies above at most one rational prime;
* `mem_of_mul_eq` (PROVED): the two factors of `(q) = 𝔭 𝔭̄` lie above `q`.

Kind: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Address

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

variable {K : Type} [Field K]

/-- **The places above an integer are stable under every automorphism** (tex 2778, 3455–3463).
PROVED. -/
theorem placesOf_conj_iff (κ : K ≃+* K) (n : ℤ) (v w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ placesOf K n ↔ w ∈ placesOf K n := by
  change ((n : ℤ) : 𝓞 K) ∈ v.asIdeal ↔ ((n : ℤ) : 𝓞 K) ∈ w.asIdeal
  rw [hw, Ideal.mem_map_of_equiv]
  constructor
  · intro h
    exact ⟨_, h, map_intCast _ n⟩
  · rintro ⟨y, hy, hyn⟩
    have : y = ((n : ℤ) : 𝓞 K) := (RingOfIntegers.mapRingEquiv κ).injective
      (by rw [hyn, map_intCast])
    rwa [this] at hy

/-- **The places above `2N` are stable under every automorphism** (tex 2743–2760). PROVED. -/
theorem placesTwoN_conj_iff (ℓ : ℕ) (κ : K ≃+* K) (v w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ placesTwoN K ℓ ↔ w ∈ placesTwoN K ℓ := by
  have h := placesOf_conj_iff κ ((2 * newformLevel (Ecurve ℓ) : ℕ) : ℤ) v w hw
  simpa [placesOf, placesTwoN, Int.cast_natCast] using h

/-- **A place above a prime `q` is not above an integer prime to `q`**. PROVED. -/
theorem not_mem_of_not_dvd {v : HeightOneSpectrum (𝓞 K)} {q : ℕ} (hq : q.Prime)
    (hv : ((q : ℤ) : 𝓞 K) ∈ v.asIdeal) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    ((n : ℤ) : 𝓞 K) ∉ v.asIdeal := by
  intro hnv
  have hcop : IsCoprime (q : ℤ) n :=
    (Int.isCoprime_iff_gcd_eq_one).mpr (by
      have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      rcases Int.gcd_dvd_left (a := (q : ℤ)) (b := n) with ⟨c, hc⟩
      have hg : Int.gcd (q : ℤ) n ∣ q := by
        have := Int.gcd_dvd_left (a := (q : ℤ)) (b := n)
        exact Int.natCast_dvd_natCast.mp (by simpa using this)
      rcases (Nat.dvd_prime hq).mp hg with h1 | hqg
      · exact h1
      · exfalso
        apply hn
        have := Int.gcd_dvd_right (a := (q : ℤ)) (b := n)
        rw [hqg] at this
        exact this)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : ((a * (q : ℤ) + b * n : ℤ) : 𝓞 K) ∈ v.asIdeal := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hv) (v.asIdeal.mul_mem_left _ hnv)
  rw [hab] at h1
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h1))

/-- **A place lies above at most one rational prime**. PROVED. -/
theorem prime_eq_of_mem {v : HeightOneSpectrum (𝓞 K)} {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime)
    (hv : ((q : ℤ) : 𝓞 K) ∈ v.asIdeal) (hv' : ((q' : ℤ) : 𝓞 K) ∈ v.asIdeal) : q = q' := by
  have hd : (q : ℤ) ∣ (q' : ℤ) := by
    by_contra hnd
    exact not_mem_of_not_dvd hq hv hnd hv'
  exact (Nat.prime_dvd_prime_iff_eq hq hq').mp (Int.natCast_dvd_natCast.mp hd)

/-- **The factors of `(q) = 𝔭 𝔭̄` lie above `q`**. PROVED. -/
theorem mem_of_mul_eq [NumberField K] {v w : HeightOneSpectrum (𝓞 K)} {q : ℕ}
    (h : v.asIdeal * w.asIdeal = Ideal.span {(((q : ℤ) : 𝓞 K))}) :
    ((q : ℤ) : 𝓞 K) ∈ v.asIdeal ∧ ((q : ℤ) : 𝓞 K) ∈ w.asIdeal := by
  have hmem : ((q : ℤ) : 𝓞 K) ∈ v.asIdeal * w.asIdeal := by
    rw [h]; exact Ideal.mem_span_singleton_self _
  exact ⟨Ideal.mul_le_left hmem, Ideal.mul_le_right hmem⟩

end ZInQ.Contrib.OneProof.Ms4Address
