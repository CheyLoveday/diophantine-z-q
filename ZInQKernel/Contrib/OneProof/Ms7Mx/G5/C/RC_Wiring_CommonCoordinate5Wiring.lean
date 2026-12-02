import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate5Wiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Central
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate5Wiring`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
/-- **`RCStepsNB.base_zero` from the leaves, with the common-coordinate leaf over the text's
objects** (tex 4330–4376, 4369–4373): `Prints` (Cai–Shu–Tian Thm 1.1, for the height formula),
`CommonCoordinateInputsL D`, `PrimRegularityInputs D` and the base-zero leaf inputs. PROVED
(lane RC0's `baseZeroTarget_of_inputsNB` and `baseZeroInputs_of_CST`, lane RC25's
`baseZeroInputsCST_of_leaf`, lane RC16's `heightOneTarget_of_inputs`). -/
theorem baseZeroTarget_of_LNB {ℓ : ℕ} {D : RCData ℓ} (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hcc : CommonCoordinateInputsL D)
    (hpr : PrimRegularityInputs D) (h : BaseZeroAssembly.BaseZeroLeafInputs D) :
    BaseZeroTarget D :=
  baseZeroTarget_of_inputsNB P (baseZeroInputs_of_CST (BaseZeroAssembly.baseZeroInputsCST_of_leaf
    (commonCoordinateTarget_of_L hcc)
    (heightOneTarget_of_inputs D hpr (commonCoordinateTarget_of_L hcc)) h))

end ZInQ.Manuscript.RC.Wiring
