import ZInQKernel.Contrib.OneProof.RC.Wiring.Central
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.Central`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open Matrix
attribute [local instance] Nat.fact_prime_two

/-- **`RCStepsNB.base_zero` from those inputs** (tex 4330–4376). The abstract proposition of lane
RC15's `baseZero_node` is instantiated with the blueprint's statement of Cai–Shu–Tian, Theorem 1.1,
taken from `Prints`; the integral closed row vector of the paired functional is produced by batch
3's bridge. PROVED. -/
theorem baseZeroTarget_of_inputsNB {ℓ : ℕ} {D : RCData ℓ} (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (h : BaseZeroInputs D) :
    BaseZeroTarget D := by
  intro hSel hk hL Co Ce F hF
  obtain ⟨M⟩ := h hSel hk Co Ce F hF
  obtain ⟨w, hwD, hrep⟩ :=
    PairedFunctional.twoTermClosedRow_proof Rings.LambdaT M.CU M.m M.Dm M.e1 M.e2 M.hd M.lam
      M.hlam
  have hnode :=
    Rings.baseZero_node_genuine (E := Ecurve ℓ) (k := (D.kfin : ℚ)) (coordOfFamily D F) M.K M.P
      CST.CSTThm11Split P.cst M.hheight M.Dm M.hcentral M.z w M.hz M.uprim
      (M.hu w hwD hrep) M.kappa M.Lm M.h45 M.eps0 M.utilde0 M.h47 M.wHalf M.hwHalf M.hC
  exact hnode hL

end ZInQ.Manuscript.RC.Wiring
