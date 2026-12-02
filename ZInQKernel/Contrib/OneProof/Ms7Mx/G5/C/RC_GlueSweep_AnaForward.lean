import ZInQKernel.Contrib.OneProof.RC.GlueSweep.AnaForward
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.GlueSweep.AnaForward`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GlueSweep.Ana

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Nonvanishing
/-- **`lem:forward-rank` in rank zero** (PROVED from `Prints` and the proved Kummer sequence;
tex 1086–1108): an elliptic curve `E/ℚ` with `ord_{s=1} L(E, s) = 0` has
`corank_{ℤ₂} Sel_{2^∞}(E/ℚ) = 0`. Kolyvagin's Theorem 1 at `r = 0` (with BCDT for modularity) gives
rank zero and finite `Ш(E/ℚ)`; `kummerCorankZero_proof` gives the corank. -/
theorem forwardRank_zero_of_printsNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (hME : ZInQ.Manuscript.PoleS12.IsModular E) (hL : AnalyticRank E 0) :
    Z2Corank (selmerTwoPower E) 0 := by
  obtain ⟨hr, hsha⟩ := P.kolyvagin E hE hME 0 (by norm_num) hL
  exact KummerCorankZero.kummerCorankZero_proof E hE (by simpa using hr) hsha

end ZInQ.Manuscript.RC.GlueSweep.Ana
