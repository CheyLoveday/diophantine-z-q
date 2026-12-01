import ZInQKernel.Contrib.OneProof.Ms7Mx.E26.Coefficients
import ZInQKernel.Contrib.OneProof.Ms7E21.All

/-!
# BFH clause (ii) at sign `+1` from Waldspurger's Théorème 5, without Li's Theorem 3

The Waldspurger dictionary uses Li's Theorem 3 at two places: the Euler product of a newform
(Theorem 3 (i), now the proved `Ms7E21.liEulerProduct`) and `a_p ∈ {0, ±1}` at the primes of the
level (Theorem 3 (iii), the row `Ms7E21.AtkinLehnerLi`, through `NewformBadCoefficient`). Every use
of the second is at a newform `f` with `IsNewformOf A f` for a Weierstrass curve `A` (the newform of
`A`, or of a quadratic twist of `A`), where `newformBadCoefficient_of_comparison` proves it.

This file repeats the dictionary's chain with that curve-level statement in place of
`NewformBadCoefficient`; the proofs are those of the dictionary, with the bad-coefficient input
supplied by `newformBadCoefficient_of_comparison`:

* `newform_euler_split_curve`, `twist_euler_split_curve`: the split classical Euler products;
* `partialMatch_curve`, `twistPartialMatch_curve`: the partial matches;
* `epsHalf_mul_newformSign_curve` (R2), `epsHalf_twist_mul_curve` (twisted R2);
* `waldspurgerW_of_dictionaryE26`, `bfhNonvanishingPos_of_dictionaryE26`:
  `WaldspurgerThm5 → PiOfNewform → ModularNewform → HasseConvergence → BFHNonvanishingPos`.

All results here are PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E26

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
  ZInQ.Manuscript.RC.Nonvanishing ZInQ.Manuscript.RC.Ms7E19 ZInQ.Manuscript.RC.Ms7E21 HeckeRing.GL2

/-- **The split Euler product of the newform of a curve** (PROVED): on `Re s > 2`,
`L(f, s) ∏_{p ∣ N} (1 - a_p p^{-s}) = ∏_{p ∤ N} (1 - a_p p^{-s} + p^{1-2s})⁻¹`. -/
theorem newform_euler_split_curve (hH : PrintsAnalytic.HasseConvergence)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N]
    {f : Newform N 2} (hf : PrintsAnalytic.IsNewformOf A f) :
    ∀ s : ℂ, 2 < s.re →
      LSeries (PrintsAnalytic.nfCoeff f) s * badEuler (PrintsAnalytic.nfCoeff f) N.primeFactors s =
        ∏' p : {p : ℕ // p.Prime ∧ p ∉ N.primeFactors},
          classicalFactor (PrintsAnalytic.nfCoeff f) (levelSq N) p s := by
  intro s hs
  have hsum : LSeriesSummable (PrintsAnalytic.nfCoeff f) s :=
    (LSeriesSummable_congr s fun {n} hn => hf.2 n (Nat.pos_of_ne_zero hn)).mpr
      (hH A hA s (by linarith))
  refine classical_split (fun p hp => Nat.prime_of_mem_primeFactors hp) hs hsum (norm_levelSq_le N)
    (fun p hp => by simp [levelSq, Nat.dvd_of_mem_primeFactors hp])
    (fun p hp => norm_le_one_of_bad (newformBadCoefficient_of_comparison A N f hf p hp)) ?_
  exact fun _ => liEulerProduct N f.toCuspForm (isLiNewform_of_newform f hf.1) s hsum

/-- **The split Euler product of the twist** (PROVED): on `Re s > 2`,
`L(s, f, χ_D) ∏_{p ∣ N D} (1 - χ_D(p) a_p p^{-s}) =
∏_{p ∤ N D} (1 - χ_D(p) a_p p^{-s} + χ_D(p)² p^{1-2s})⁻¹`. -/
theorem twist_euler_split_curve (hH : PrintsAnalytic.HasseConvergence)
    (hM : PrintsAnalytic.ModularNewform)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf A f) {w : ℤ} (hAw : PrintsAnalytic.RootNumberAt A N w)
    {D : ℤ} (hD : IsFundamentalDiscriminant D) (hDN : IsCoprime D (N : ℤ)) :
    ∀ s : ℂ, 2 < s.re →
      LSeries (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D) s *
          badEuler (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
            (N * D.natAbs).primeFactors s =
        ∏' p : {p : ℕ // p.Prime ∧ p ∉ (N * D.natAbs).primeFactors},
          classicalFactor (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
            (twistSq N D) p s := by
  intro s hs
  have hD' : PrintsAnalytic.IsFundamentalDiscriminant D := hD
  obtain ⟨⟨_, g, hg⟩, -⟩ := liTwistNewformSign_proved hM hH A hA
    (PrintsAnalytic.isModular_of_isNewformOf hf) N w hAw D hD' hDN
  have hAD : (qtwist A D).IsElliptic := qtwist_isElliptic hA (by exact_mod_cast hD'.ne_zero)
  have h := newform_euler_split_curve hH hAD hg s hs
  have hcoef : ∀ n : ℕ, 0 < n →
      PrintsAnalytic.nfCoeff g n = PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D n := by
    intro n hn
    rw [hg.2 n hn, TwistDictionary.twistDictionary A hA N f hf D hD' hDN n hn]
    simp only [PrintsAnalytic.twistCoeff, hf.2 n hn]
  have hD0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD'.ne_zero
  have hBeq : (D.natAbs ^ 2 * N).primeFactors = (N * D.natAbs).primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero 2 hD0) (NeZero.ne N),
      Nat.primeFactors_pow _ two_ne_zero, Nat.primeFactors_mul (NeZero.ne N) hD0,
      Finset.union_comm]
  rw [hBeq] at h
  have hL : LSeries (PrintsAnalytic.nfCoeff g) s =
      LSeries (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D) s :=
    LSeries_congr (fun {n} hn => hcoef n (Nat.pos_of_ne_zero hn)) s
  have hE : badEuler (PrintsAnalytic.nfCoeff g) (N * D.natAbs).primeFactors s =
      badEuler (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
        (N * D.natAbs).primeFactors s :=
    Finset.prod_congr rfl fun p hp => by rw [hcoef p (Nat.prime_of_mem_primeFactors hp).pos]
  have hP : (∏' p : {p : ℕ // p.Prime ∧ p ∉ (N * D.natAbs).primeFactors},
        classicalFactor (PrintsAnalytic.nfCoeff g) (levelSq (D.natAbs ^ 2 * N)) p s) =
      ∏' p : {p : ℕ // p.Prime ∧ p ∉ (N * D.natAbs).primeFactors},
        classicalFactor (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
          (twistSq N D) p s := by
    refine tprod_congr fun p => ?_
    have hpr := p.2.1
    have hpND : ¬ p.1 ∣ N * D.natAbs := fun h =>
      p.2.2 (Nat.mem_primeFactors.mpr ⟨hpr, h, mul_ne_zero (NeZero.ne N) hD0⟩)
    have hpM : ¬ p.1 ∣ D.natAbs ^ 2 * N := by
      intro h
      rcases (Nat.Prime.dvd_mul hpr).mp h with h1 | h1
      · exact hpND (Dvd.dvd.mul_left (hpr.dvd_of_dvd_pow h1) N)
      · exact hpND (Dvd.dvd.mul_right h1 _)
    have hpD : ¬ (p.1 : ℤ) ∣ D := fun h => hpND (Dvd.dvd.mul_left (Int.natCast_dvd.mp h) N)
    have hd : levelSq (D.natAbs ^ 2 * N) p.1 = twistSq N D p.1 := by
      simp only [levelSq, twistSq, hpM, hpND, ite_false]
      rw [← Int.cast_pow, kronecker_sq_eq_one hpr hpD, Int.cast_one]
    simp only [classicalFactor]
    rw [hcoef p.1 hpr.pos, hd]
  rw [← hL, ← hE, ← hP]
  exact h

namespace AutomorphicGL2Curve

variable {𝒜 : AutomorphicGL2}

/-- **The partial match of the representation of the newform of a curve** (PROVED). -/
theorem partialMatch_curve (hH : PrintsAnalytic.HasseConvergence)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N]
    {f : Newform N 2} (hf : PrintsAnalytic.IsNewformOf A f) {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π) :
    𝒜.PartialMatch π (PrintsAnalytic.nfCoeff f) N.primeFactors :=
  AutomorphicGL2.partialMatch_of_rows hπ.rows
    (fun p hp hpB s => hπ.localMatch p hp
      (fun h => hpB (Nat.mem_primeFactors.mpr ⟨hp, h, NeZero.ne N⟩)) s)
    (newform_euler_split_curve hH hA hf)

/-- **The partial match of its fundamental twists** (PROVED). -/
theorem twistPartialMatch_curve (hH : PrintsAnalytic.HasseConvergence)
    (hM : PrintsAnalytic.ModularNewform)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf A f) {w : ℤ} (hAw : PrintsAnalytic.RootNumberAt A N w)
    {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π) {D : ℤ}
    (hD : IsFundamentalDiscriminant D) (hDpos : 0 < D) (hDN : IsCoprime D (N : ℤ)) :
    𝒜.PartialMatch (𝒜.twist π D) (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
      (N * D.natAbs).primeFactors :=
  AutomorphicGL2.partialMatch_of_rows (hπ.twistRows D hD hDpos hDN)
    (AutomorphicGL2.twist_localMatch hπ hD hDpos hDN)
    (twist_euler_split_curve hH hM hA hf hAw hD hDN)

/-- **R2: `ε(π_f, 1/2) w(f) = 1`** for the newform `f` of a curve (PROVED). -/
theorem epsHalf_mul_newformSign_curve (hH : PrintsAnalytic.HasseConvergence)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N]
    {f : Newform N 2} (hf : PrintsAnalytic.IsNewformOf A f) {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π) :
    𝒜.eps π (1 / 2) * PrintsAnalytic.newformSign f hf.1 = 1 := by
  have hB : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hL := PrintsAnalytic.isEntireContinuation_L (two_pos : (0 : ℤ) < 2) f
  have hσ : (((2 : ℤ) : ℝ) / 2 + 1) = 2 := by norm_num
  have hcl : badEuler (PrintsAnalytic.nfCoeff f) N.primeFactors 1 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => AutomorphicGL2.one_sub_coeff_ne_zero (hB p hp)
      (newformBadCoefficient_of_comparison A N f hf p hp)
  exact AutomorphicGL2.epsHalf_mul_eq_one hB hπ.rows (partialMatch_curve hH hA hf hπ) hcl hL.1
    (f.L_ne_zero two_pos) (fun s hs => hL.2 s (by rw [hσ]; exact hs)) (NeZero.pos N)
    (fun s hs0 hs2 => PrintsAnalytic.newform_functional_equation_two f hf.1 s hs0 hs2)

/-- **The twisted sign** `ε(π ⊗ χ_D, 1/2) · w χ_D(-N) = 1` (PROVED). -/
theorem epsHalf_twist_mul_curve (hH : PrintsAnalytic.HasseConvergence)
    (hM : PrintsAnalytic.ModularNewform)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf A f) {w : ℤ} (hAw : PrintsAnalytic.RootNumberAt A N w)
    {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π)
    {D : ℤ} (hD : IsFundamentalDiscriminant D) (hDpos : 0 < D) (hDN : IsCoprime D (N : ℤ)) :
    𝒜.eps (𝒜.twist π D) (1 / 2) *
      (((w * (PrintsAnalytic.kroneckerNegOne D * PrintsAnalytic.kronecker D N) : ℤ)) : ℂ) = 1 := by
  have hD' : PrintsAnalytic.IsFundamentalDiscriminant D := hD
  obtain ⟨⟨_, g, hg⟩, hroot⟩ := liTwistNewformSign_proved hM hH A hA
    (PrintsAnalytic.isModular_of_isNewformOf hf) N w hAw D hD' hDN
  obtain ⟨hpos, F, hF, hFFE⟩ := hroot
  have hρ := hπ.twistRows D hD hDpos hDN
  have hm := twistPartialMatch_curve hH hM hA hf hAw hπ hD hDpos hDN
  have hcoef : ∀ n : ℕ, 0 < n → PrintsAnalytic.lcoeff (qtwist A D) n =
      PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D n := by
    intro n hn
    rw [TwistDictionary.twistDictionary A hA N f hf D hD' hDN n hn]
    simp only [PrintsAnalytic.twistCoeff, hf.2 n hn]
  have hFa : ∀ s : ℂ, 2 < s.re →
      F s = LSeries (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D) s := fun s hs =>
    (hF.2 s (by linarith)).trans
      (LSeries_congr (fun {n} hn => hcoef n (Nat.pos_of_ne_zero hn)) s)
  have hF0 : F ≠ 0 := AutomorphicGL2.ne_zero_of_eq_newform_L g hF.1 fun s hs =>
    (hF.2 s (by linarith)).trans
      (LSeries_congr (fun {n} hn => (hg.2 n (Nat.pos_of_ne_zero hn)).symm) s)
  have hB : ∀ p ∈ (N * D.natAbs).primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hD0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hcl : badEuler (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
      (N * D.natAbs).primeFactors 1 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hpr := hB p hp
    have hpd : p ∣ N * D.natAbs := Nat.dvd_of_mem_primeFactors hp
    have hp' : p ∈ (D.natAbs ^ 2 * N).primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans ⟨D.natAbs, by ring⟩, ?_⟩
      exact mul_ne_zero (pow_ne_zero 2 hD0) (NeZero.ne N)
    have hval := newformBadCoefficient_of_comparison _ _ g hg p hp'
    rw [hg.2 p hpr.pos, hcoef p hpr.pos] at hval
    exact AutomorphicGL2.one_sub_coeff_ne_zero hpr hval
  exact AutomorphicGL2.epsHalf_mul_eq_one hB hρ hm hcl hF.1 hF0 hFa hpos hFFE

end AutomorphicGL2Curve

open AutomorphicGL2Curve

/-- **Waldspurger's theorem in the curve form, from the print and the dictionary, without Li's
Theorem 3** (PROVED). -/
theorem waldspurgerW_of_dictionaryE26 (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5)
    (hπ : 𝒜.PiOfNewform) (hM : PrintsAnalytic.ModularNewform)
    (hH : PrintsAnalytic.HasseConvergence) :
    WaldspurgerW := by
  intro A hA hMod hw S hS
  obtain ⟨N, hAN⟩ := PrintsAnalytic.rootNumber_iff_exists_rootNumberAt.mp hw
  obtain ⟨M, _, f, hf⟩ := hM A hA
  obtain ⟨hNM, hw1⟩ := PrintsAnalytic.eq_level_and_sign_of_rootNumberAt hf hAN
  subst hNM
  obtain ⟨π, hπf⟩ := hπ N f hf.1
  have hepsW : 𝒜.epsW π (1 / 2) = 1 := by
    have h := epsHalf_mul_newformSign_curve hH hA hf hπf
    rw [← hw1] at h
    rw [AutomorphicGL2.epsW_half]
    simpa using h
  have hN0 : N ≠ 0 := NeZero.ne N
  have hBN : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p ∈ S ∪ N.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS p hp
    · exact hBN p hp
  have hAN' := hAN
  obtain ⟨_, F, hF, -⟩ := hAN'
  rcases h5 π hπf.central hπf.arch hepsW (S ∪ N.primeFactors) hT with
    h0 | ⟨D, hD, hDpos, hsplit, hLD⟩
  · left
    exact AutomorphicGL2.centralNonzero_of_partialMatch hBN hπf.rows
      (partialMatch_curve hH hA hf hπf) h0 (fun n hn => (hf.2 n hn).symm) hF
  · right
    have hsplitN : ∀ p : ℕ, p.Prime → p ∣ N → SplitsIn D p := fun p hp hpN =>
      hsplit p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩))
    have hDN : IsCoprime D (N : ℤ) := PrintsAnalytic.isCoprime_of_forall_kronecker_eq_one
      fun p hp hpN => kronecker_eq_one_of_splitsIn hp (hsplitN p hp hpN)
    have hD' : PrintsAnalytic.IsFundamentalDiscriminant D := hD
    obtain ⟨-, hroot⟩ := liTwistNewformSign_proved hM hH A hA hMod N 1 hAN D hD' hDN
    obtain ⟨_, FD, hFD, -⟩ := hroot
    have hBD : ∀ p ∈ (N * D.natAbs).primeFactors, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors hp
    refine ⟨D, hD, hDpos, fun p hp => hsplit p (Finset.mem_union_left _ hp), ?_⟩
    refine AutomorphicGL2.centralNonzero_of_partialMatch hBD (hπf.twistRows D hD hDpos hDN)
      (twistPartialMatch_curve hH hM hA hf hAN hπf hD hDpos hDN) hLD (fun n hn => ?_) hFD
    rw [TwistDictionary.twistDictionary A hA N f hf D hD' hDN n hn]
    simp only [PrintsAnalytic.twistCoeff, hf.2 n hn]

/-- **BFH clause (ii) at sign `+1` from Waldspurger's Théorème 5 and the dictionary, without
Li's Theorem 3** (PROVED): the composite of the dictionary with the rows `LiEulerProduct` and
`AtkinLehnerLi` removed. -/
theorem bfhNonvanishingPos_of_dictionaryE26 (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5)
    (hπ : 𝒜.PiOfNewform) (hM : PrintsAnalytic.ModularNewform)
    (hH : PrintsAnalytic.HasseConvergence) :
    BFHNonvanishingPos :=
  bfhNonvanishingPos_of_W hM hH (waldspurgerW_of_dictionaryE26 𝒜 h5 hπ hM hH)

/-- The new composite agrees with the dictionary's composite (PROVED): the latter's conclusion
follows from the former's hypotheses, so the rows it needed beyond them are discharged. -/
theorem bfhNonvanishingPos_of_dictionary_rows_discharged (𝒜 : AutomorphicGL2)
    (h5 : 𝒜.WaldspurgerThm5) (hπ : 𝒜.PiOfNewform) (hM : PrintsAnalytic.ModularNewform)
    (hH : PrintsAnalytic.HasseConvergence) :
    BFHNonvanishingPos ∧ WaldspurgerW :=
  ⟨bfhNonvanishingPos_of_dictionaryE26 𝒜 h5 hπ hM hH, waldspurgerW_of_dictionaryE26 𝒜 h5 hπ hM hH⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E26
