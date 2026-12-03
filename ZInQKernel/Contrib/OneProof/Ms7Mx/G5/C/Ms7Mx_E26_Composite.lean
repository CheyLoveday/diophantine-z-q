import ZInQKernel.Contrib.OneProof.Ms7Mx.E26.Composite
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E21_Adapter
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_EvenLowerBound
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CompanionUnit_Provider
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_AppE_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E19_Discharge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaForward
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E19_Adapter
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E19_Consumer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.E26.Composite`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.E26

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
  ZInQ.Manuscript.RC.Nonvanishing ZInQ.Manuscript.RC.Ms7E19 ZInQ.Manuscript.RC.Ms7E21 HeckeRing.GL2
/-- **The split Euler product of the twist** (PROVED): on `Re s > 2`,
`L(s, f, χ_D) ∏_{p ∣ N D} (1 - χ_D(p) a_p p^{-s}) =
∏_{p ∤ N D} (1 - χ_D(p) a_p p^{-s} + χ_D(p)² p^{1-2s})⁻¹`. -/
theorem twist_euler_split_curveNB (hH : PrintsAnalytic.HasseConvergence)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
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
  obtain ⟨⟨_, g, hg⟩, -⟩ := liTwistNewformSign_provedNB hM hH A hA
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
/-- **The partial match of its fundamental twists** (PROVED). -/
theorem twistPartialMatch_curveNB (hH : PrintsAnalytic.HasseConvergence)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    {A : WeierstrassCurve ℚ} (hA : A.IsElliptic) {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf A f) {w : ℤ} (hAw : PrintsAnalytic.RootNumberAt A N w)
    {π : 𝒜.Rep} (hπ : 𝒜.NewformRep f π) {D : ℤ}
    (hD : IsFundamentalDiscriminant D) (hDpos : 0 < D) (hDN : IsCoprime D (N : ℤ)) :
    𝒜.PartialMatch (𝒜.twist π D) (PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D)
      (N * D.natAbs).primeFactors :=
  AutomorphicGL2.partialMatch_of_rows (hπ.twistRows D hD hDpos hDN)
    (AutomorphicGL2.twist_localMatch hπ hD hDpos hDN)
    (twist_euler_split_curveNB hH hM hA hf hAw hD hDN)

end AutomorphicGL2Curve

open AutomorphicGL2Curve
/-- **Waldspurger's theorem in the curve form, from the print and the dictionary, without Li's
Theorem 3** (PROVED). -/
theorem waldspurgerW_of_dictionaryE26NB (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5)
    (hπ : 𝒜.PiOfNewform) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hH : PrintsAnalytic.HasseConvergence) :
    WaldspurgerW := by
  intro A hA hMod hw S hS
  obtain ⟨N, hAN⟩ := PrintsAnalytic.rootNumber_iff_exists_rootNumberAt.mp hw
  obtain ⟨M, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hA hMod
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
    obtain ⟨-, hroot⟩ := liTwistNewformSign_provedNB hM hH A hA hMod N 1 hAN D hD' hDN
    obtain ⟨_, FD, hFD, -⟩ := hroot
    have hBD : ∀ p ∈ (N * D.natAbs).primeFactors, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors hp
    refine ⟨D, hD, hDpos, fun p hp => hsplit p (Finset.mem_union_left _ hp), ?_⟩
    refine AutomorphicGL2.centralNonzero_of_partialMatch hBD (hπf.twistRows D hD hDpos hDN)
      (twistPartialMatch_curveNB hH hM hA hf hAN hπf hD hDpos hDN) hLD (fun n hn => ?_) hFD
    rw [TwistDictionary.twistDictionary A hA N f hf D hD' hDN n hn]
    simp only [PrintsAnalytic.twistCoeff, hf.2 n hn]

/-- **BFH clause (ii) at sign `+1` from Waldspurger's Théorème 5 and the dictionary, without
Li's Theorem 3** (PROVED): the composite of the dictionary with the rows `LiEulerProduct` and
`AtkinLehnerLi` removed. -/
theorem bfhNonvanishingPos_of_dictionaryE26NB (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5)
    (hπ : 𝒜.PiOfNewform) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hH : PrintsAnalytic.HasseConvergence) :
    BFHNonvanishingPos :=
  bfhNonvanishingPos_of_WNB hM hH (waldspurgerW_of_dictionaryE26NB 𝒜 h5 hπ hM hH)

end ZInQ.Contrib.OneProof.Ms7Mx.E26
