import ZInQKernel.Contrib.OneProof.Ms7E19.Consumer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_EvenLowerBound
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CompanionUnit_Provider
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_AppE_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaForward
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E19_Adapter
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.TwistMod

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.Ms7E19.Consumer`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Ms7E19

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even AppE KSplitOldUnit PrintsAnalytic Wiring CompanionUnit
/-- **The curve form of Li's theorem from the twisted functional equation** (PROVED):
`TwistedFunctionalEquation`, `ModularNewform` and `HasseConvergence` give `LiTwistNewformSign`. -/
theorem liTwistNewformSign_of_twistedFENB (hTFE : TwistedFunctionalEquation) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hH : HasseConvergence) : LiTwistNewformSign := by
  intro A hA hMA N w hAw D hD hDN
  have hroot := twistedRootNumberCurve_ofNB hTFE hM TwistDictionary.twistDictionary hH A hA hMA N w
    hAw D hD hDN
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast IsFundamentalDiscriminant.ne_zero hD
  have hA' : (qtwist A D).IsElliptic := qtwist_isElliptic (hE := hA) hD0
  obtain ⟨M₀, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hA hMA
  obtain ⟨hNM₀, -⟩ := eq_level_and_sign_of_rootNumberAt hf hAw
  subst hNM₀
  obtain ⟨M, _, g, hg⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hA'
    (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.isModular_qtwist_of_isNewformOf hA hMA hf hD hDN)
  obtain ⟨hlev, -⟩ := eq_level_and_sign_of_rootNumberAt hg hroot
  subst hlev
  exact ⟨⟨inferInstance, g, hg⟩, hroot⟩

end ZInQ.Manuscript.RC.Ms7E19
