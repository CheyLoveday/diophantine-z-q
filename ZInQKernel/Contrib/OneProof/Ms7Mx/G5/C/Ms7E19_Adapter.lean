import ZInQKernel.Contrib.OneProof.Ms7E19.Adapter
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.Ms7E19.Adapter`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Ms7E19

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Nonvanishing
  HeckeRing.GL2
/-- **The full consumed form** (PROVED): `BFHNonvanishing` from the two printed leaves and
`ModularNewform`, which makes every root number `±1` (`rootNumber_eq_one_or_neg_oneNB`). -/
theorem bfhNonvanishing_of_printedNB (hPos : BFHNonvanishingPos) (hLi : LiTwistNewformSign)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) : BFHNonvanishing := by
  intro A hA hMod w hw
  rcases PrintsAnalytic.rootNumber_eq_one_or_neg_oneNB hM hA hMod hw with rfl | rfl
  · exact hPos A hA hMod hw
  · exact bfhNonvanishingNeg_of_printed hPos hLi A hA hMod hw

end ZInQ.Manuscript.RC.Ms7E19
