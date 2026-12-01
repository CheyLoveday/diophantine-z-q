import ZInQKernel.Contrib.OneProof.Ms7E19.Leaves
import ZInQKernel.Contrib.OneProof.RC.TwistDictionary.Dictionary

/-!
# The negative case of BFH clause (ii) from the two printed leaves

* `liTwistNewformSign_of_print` (PROVED): the curve form `LiTwistNewformSign` from the newform
  print `LiNewformTwist`, with `ModularNewform` and `HasseConvergence` (the tree's inputs, both in
  scope at the use site) and the tree's proved twist dictionary.
* `bfhNonvanishingNeg_of_printed` (PROVED): `BFHNonvanishingPos → LiTwistNewformSign →
  BFHNonvanishingNeg`. Let `A` have root number `-1` at level `N`, and `S` contain every prime at
  which the model is not good.
  1. Choose `d < 0`, `d ≡ 1 (mod 8)` squarefree with every prime of `S` and of `N` split in
     `ℚ(√d)` (`exists_splitting_character`). Then `χ_d(-N) = -1`
     (`kroneckerNegOne_mul_kronecker_eq_neg_one`), and `d` is prime to `N`.
  2. By `LiTwistNewformSign`, `A^{(d)}` is modular with root number `(-1)(-1) = +1`.
  3. Apply `BFHNonvanishingPos` to `A^{(d)}` with `S' = S ∪ {2} ∪ {p ∣ d}`, which contains every
     prime where the model of `A^{(d)}` is not good (`goodAt_twist` at odd `p ∤ d`). It gives
     `D' > 0` fundamental, split at `S'`, with `L(A^{(d)(D')}, 1) ≠ 0`.
  4. `D = d D'`: `gcd(d, D') = 1` because the primes of `d` split in `ℚ(√D')`, so `D` is a
     fundamental discriminant (`fundamental_mul`); `D < 0`; every prime of `S` splits in `ℚ(√D)`
     (`splitsIn_mul`; at `2`, `d ≡ D' ≡ 1 (mod 8)`); and `A^{(d)(D')} = A^{(D)}` as Weierstrass
     curves (`qtwist_qtwist`), so `L(A^{(D)}, 1) ≠ 0`.
* `bfhNonvanishing_of_printed` (PROVED): the full `BFHNonvanishing` from the two leaves and
  `ModularNewform` (which makes every root number `±1`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms7E19

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Nonvanishing
  HeckeRing.GL2

/-- **The curve form of Li's theorem from the newform print** (PROVED). -/
theorem liTwistNewformSign_of_print (hLi : LiNewformTwist) (hM : PrintsAnalytic.ModularNewform)
    (hH : PrintsAnalytic.HasseConvergence) : LiTwistNewformSign := by
  intro A hA _ N w hAw D hD hDN
  obtain ⟨M, _, f, hf⟩ := hM A hA
  obtain ⟨hNM, hw⟩ := PrintsAnalytic.eq_level_and_sign_of_rootNumberAt hf hAw
  subst hNM
  obtain ⟨_, g, hg, hcoef, hsign⟩ := hLi N f hf.1 D hD hDN
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast PrintsAnalytic.IsFundamentalDiscriminant.ne_zero hD
  have : (qtwist A D).IsElliptic := PrintsAnalytic.qtwist_isElliptic (hE := hA) hD0
  have hgA : PrintsAnalytic.IsNewformOf (qtwist A D) g := by
    refine ⟨hg, fun n hn => ?_⟩
    rw [hcoef n hn, TwistDictionary.twistDictionary A hA N f hf D hD hDN n hn]
    simp only [PrintsAnalytic.twistCoeff, hf.2 n hn]
  refine ⟨⟨inferInstance, g, hgA⟩, ?_⟩
  obtain ⟨w', hw', hroot⟩ := PrintsAnalytic.rootNumberAt_of_isNewformOf hH hgA
  have hww : w' = w * (PrintsAnalytic.kroneckerNegOne D * PrintsAnalytic.kronecker D N) := by
    have h : (w' : ℂ) =
        ((w * (PrintsAnalytic.kroneckerNegOne D * PrintsAnalytic.kronecker D N) : ℤ) : ℂ) := by
      rw [hw', hsign, ← hw]
      push_cast
      ring
    exact_mod_cast h
  rwa [hww] at hroot

/-- **The negative case of BFH clause (ii) from the two printed leaves** (PROVED). -/
theorem bfhNonvanishingNeg_of_printed (hPos : BFHNonvanishingPos) (hLi : LiTwistNewformSign) :
    BFHNonvanishingNeg := by
  intro A hA hMod hw S hS hbad
  obtain ⟨N, hAN⟩ := PrintsAnalytic.rootNumber_iff_exists_rootNumberAt.mp hw
  have hN0 : N ≠ 0 := hAN.1.ne'
  have hT : ∀ p ∈ S ∪ N.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS p hp
    · exact Nat.prime_of_mem_primeFactors hp
  obtain ⟨d, hd0, hd8, hdsf, hdsplit⟩ := exists_splitting_character (S ∪ N.primeFactors) hT
  have hsplitN : ∀ p : ℕ, p.Prime → p ∣ N → SplitsIn d p := fun p hp hpN =>
    hdsplit p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩))
  have hdfund : PrintsAnalytic.IsFundamentalDiscriminant d :=
    ⟨by omega, Or.inl ⟨by omega, hdsf⟩⟩
  have hdN : IsCoprime d (N : ℤ) := PrintsAnalytic.isCoprime_of_forall_kronecker_eq_one
    fun p hp hpN => kronecker_eq_one_of_splitsIn hp (hsplitN p hp hpN)
  obtain ⟨⟨_, g, hg⟩, hroot⟩ := hLi A hA hMod N (-1) hAN d hdfund hdN
  rw [kroneckerNegOne_mul_kronecker_eq_neg_one hd0 hN0 hsplitN] at hroot
  have hroot1 : RootNumber (qtwist A d) 1 :=
    PrintsAnalytic.rootNumber_iff_exists_rootNumberAt.mpr ⟨_, by simpa using hroot⟩
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hA' : (qtwist A d).IsElliptic := qtwist_isElliptic hA hdQ
  set S' : Finset ℕ := S ∪ {2} ∪ d.natAbs.primeFactors with hS'def
  have hdabs : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have h2S' : 2 ∈ S' := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self 2))
  have hSS' : ∀ p ∈ S, p ∈ S' := fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hdS' : ∀ p : ℕ, p.Prime → p ∣ d.natAbs → p ∈ S' := fun p hp hpd =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, hdabs⟩)
  have hS'p : ∀ p ∈ S', p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact hS p hp
      · rw [Finset.mem_singleton.mp hp]; exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp
  have hbad' : ∀ p : ℕ, p.Prime → ¬ GoodAt (qtwist A d) p → p ∈ S' := by
    intro p hp hng
    by_cases hp2 : p = 2
    · rw [hp2]; exact h2S'
    by_cases hpd : (p : ℤ) ∣ d
    · exact hdS' p hp (Int.natCast_dvd.mp hpd)
    by_cases hpS : p ∈ S
    · exact hSS' p hpS
    · exfalso
      have hgood : GoodAt A p := by
        by_contra hn
        exact hpS (hbad p hp hn)
      exact hng (goodAt_twist hp hp2 hgood hpd)
  obtain ⟨D', hD'f, hD'pos, hD'split, hD'L⟩ :=
    hPos _ hA' (PrintsAnalytic.isModular_of_isNewformOf hg) hroot1 S' hS'p hbad'
  have hD'8 : D' % 8 = 1 := (hD'split 2 h2S').two
  obtain ⟨-, -⟩ := hD'f.squarefree_of_odd (Int.odd_iff.mpr (by omega))
  have hcop : IsCoprime d D' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd d.natAbs D'.natAbs = 1
    refine Nat.coprime_of_dvd fun k hk hkd hkD => ?_
    exact SplitsIn.not_dvd hk (hD'split k (hdS' k hk hkd)) (Int.natCast_dvd.mpr hkD)
  have hneg : d * D' < 0 := by nlinarith
  refine ⟨d * D', fundamental_mul (by omega) hdsf hD'f hcop (ne_of_lt (hneg.trans one_pos)),
    by linarith, fun p hp => ?_, ?_⟩
  · exact splitsIn_mul (hS p hp) (hdsplit p (Finset.mem_union_left _ hp)) (hD'split p (hSS' p hp))
  · rw [qtwist_qtwist] at hD'L
    rw [Int.cast_mul, mul_comm]
    exact hD'L

/-- **The full consumed form** (PROVED): `BFHNonvanishing` from the two printed leaves and
`ModularNewform`, which makes every root number `±1` (`rootNumber_eq_one_or_neg_one`). -/
theorem bfhNonvanishing_of_printed (hPos : BFHNonvanishingPos) (hLi : LiTwistNewformSign)
    (hM : PrintsAnalytic.ModularNewform) : BFHNonvanishing := by
  intro A hA hMod w hw
  rcases PrintsAnalytic.rootNumber_eq_one_or_neg_one hM hA hw with rfl | rfl
  · exact hPos A hA hMod hw
  · exact bfhNonvanishingNeg_of_printed hPos hLi A hA hMod hw

end ZInQ.Manuscript.RC.Ms7E19
