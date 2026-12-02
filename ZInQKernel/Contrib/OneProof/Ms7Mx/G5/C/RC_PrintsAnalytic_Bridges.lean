import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Bridges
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Bridges`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.PrintsAnalytic

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 HeckeRing.GL2 UpperHalfPlane Complex
  CongruenceSubgroup
/-- **`ModularNewform` implies the tree's `BCDTThmA`** (PROVED): by `isModular_of_isNewformOf`. -/
theorem bcdtThmA_of_modularNewformNB (h : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular := by
  exact h.2

/-- **Every elliptic curve over `ℚ` has a root number** (PROVED): from `ModularNewform` (a newform
`f` of `E`) and `HasseConvergence`, `RootNumber E w` holds for the sign `w` of `f`
(`rootNumber_of_isNewformOf`). -/
theorem exists_rootNumberNB (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : HasseConvergence)
    {E : WeierstrassCurve ℚ} (hE : E.IsElliptic) (hME : ZInQ.Manuscript.PoleS12.IsModular E) :
    ∃ w : ℤ, RootNumber E w := by
  obtain ⟨N, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hE hME
  obtain ⟨w, -, hw⟩ := rootNumber_of_isNewformOf hH hf
  exact ⟨w, hw⟩

/-- **Uniqueness of the level and of the root number** (PROVED): under `ModularNewform`, any two
functional equations of `L(E, s)` (`RootNumberAt`) have the same level and the same sign
(`eq_level_and_sign_of_rootNumberAt` for the newform of `E`). -/
theorem rootNumberAt_uniqueNB (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (hME : ZInQ.Manuscript.PoleS12.IsModular E)
    {N N' : ℕ} {w w' : ℤ} (h : RootNumberAt E N w) (h' : RootNumberAt E N' w') :
    N = N' ∧ w = w' := by
  obtain ⟨M, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hE hME
  obtain ⟨hN, hw⟩ := eq_level_and_sign_of_rootNumberAt hf h
  obtain ⟨hN', hw'⟩ := eq_level_and_sign_of_rootNumberAt hf h'
  exact ⟨hN.trans hN'.symm, by exact_mod_cast hw.trans hw'.symm⟩

/-- **A root number is `±1`** (PROVED): under `ModularNewform`, `RootNumber E w` forces
`w = 1 ∨ w = -1`, since `w` is the sign of the newform of `E`
(`eq_level_and_sign_of_rootNumberAt`, `newformSign_eq_one_or_neg_one`). -/
theorem rootNumber_eq_one_or_neg_oneNB (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {E : WeierstrassCurve ℚ}
    (hE : E.IsElliptic) (hME : ZInQ.Manuscript.PoleS12.IsModular E) {w : ℤ}
    (h : RootNumber E w) : w = 1 ∨ w = -1 := by
  obtain ⟨M, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hE hME
  obtain ⟨N, hN⟩ := rootNumber_iff_exists_rootNumberAt.mp h
  exact int_eq_one_or_neg_one_of_cast_eq_newformSign (eq_level_and_sign_of_rootNumberAt hf hN).2

/-- **Hoffstein–Luo for an elliptic curve, from the print** (PROVED): `HoffsteinLuoTheorem` (the
print, for newforms) with `ModularNewform`, `TwistDictionary` and `HasseConvergence` gives
`HoffsteinLuoCurveM`. For `A` elliptic, take its newform `f` (weight `2`, trivial nebentypus); each
discriminant `d` supplied by the print for `f` and `S` is prime to the level and has an entire
continuation `F` of `L(s, f, χ_d)` with `F(1) ≠ 0`; by `isLContinuation_qtwist`, `F` continues
`L(A^{(d)}, s)`, so `ord_{s=1} L(A^{(d)}, s) = 0` (`analyticRank_zero_iff`). The print's infinite
set is contained in the curve form's set. -/
theorem hoffsteinLuoCurve_ofNB (hHL : HoffsteinLuoTheorem) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hT : TwistDictionary) (hH : HasseConvergence) : HoffsteinLuoCurveM := by
  intro A hA hMA S hS
  obtain ⟨N, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hA hMA
  refine (hHL N 2 f hf.1 le_rfl S hS).mono ?_
  rintro d ⟨hd, hodd, hdN, hω, hsplit, F, hF, hF1⟩
  have hc : ((2 : ℤ) : ℂ) / 2 = 1 := by norm_num
  rw [hc] at hF1
  exact ⟨hd, hodd, hω, hsplit,
    analyticRank_zero_iff.mpr ⟨F, isLContinuation_qtwist hT hH hf hd hdN hF, hF1⟩⟩

/-- **The twisted functional equation for an elliptic curve, from the print** (PROVED):
`TwistedFunctionalEquation` (Hecke's functional equation of `L(s, f, χ_D)` for newforms) with
`ModularNewform`, `TwistDictionary` and `HasseConvergence` gives `TwistedRootNumberCurveM`. If
`RootNumberAt A N w`, then `N` is the level of the newform `f` of `A` and `w` its sign
(`eq_level_and_sign_of_rootNumberAt`); the print gives an entire continuation `F` of
`L(s, f, χ_D)` with `Λ_{D²N}(2 - s) = w χ_D(-N) Λ_{D²N}(s)` on the strip, and `F` continues
`L(A^{(D)}, s)` (`isLContinuation_qtwist`). -/
theorem twistedRootNumberCurve_ofNB (hTFE : TwistedFunctionalEquation) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hT : TwistDictionary) (hH : HasseConvergence) : TwistedRootNumberCurveM := by
  intro A hA hMA N w hAw D hD hDN
  obtain ⟨M, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hA hMA
  obtain ⟨hNM, hw⟩ := eq_level_and_sign_of_rootNumberAt hf hAw
  rw [hNM] at hDN ⊢
  obtain ⟨F, hF, hFE⟩ := hTFE M 2 f hf.1 two_pos D hD hDN
  refine ⟨Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr hD.ne_zero) 2) (NeZero.pos M), F,
    isLContinuation_qtwist hT hH hf hD hDN hF, fun s hs0 hs2 => ?_⟩
  have h := hFE s hs0 (by exact_mod_cast hs2)
  rw [show ((2 : ℤ) : ℂ) = 2 by norm_num] at h
  rw [Int.cast_mul, hw]
  exact h

end ZInQ.Manuscript.RC.PrintsAnalytic
