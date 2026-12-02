import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.ModularNewformPrinted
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.ModularNewformPrinted`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

namespace ZInQ.Manuscript.RC.PrintsAnalytic

open ZInQ.Contrib.CloudB3RC53.ModularWeil (LiCarayolNewformOfModular)
open ZInQ.Contrib.RC53Assist.NewformGlueG0 (Li1975StrongMultiplicityOneWeightTwo)
open ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent
  (Shimura1973ConjugateEigenforms Carayol1986RationalNewformEulerFactors
    Faltings1983EulerFactorRigidityQ liCarayolNewformOfModular_of_printed_corollaries)
/-- **Modularity in newform form from Theorem A and the newform of a modular curve** (PROVED):
the cusp form of Theorem A on `Γ₀(N)` with the curve's coefficients gives, by
`LiCarayolNewformOfModular`, a newform of level dividing `N`, trivial nebentypus and the same
coefficients. -/
theorem modularNewform_of_bcdt_liCarayolNB (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hLC : LiCarayolNewformOfModular) : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd := by
  exact ⟨hLC, hB⟩

/-- **Modularity in newform form from Theorem A, two prints and two readings** (PROVED): Theorem A
of Breuil–Conrad–Diamond–Taylor with the prints Shimura 1973 Theorem 1 and Li 1975 Theorem 5 and
the GLUE readings of Shimura 1973 Theorem 1 with Carayol 1986 §0.8 Corollaire and of Faltings 1983
§5 Korollar 2 (iii ⇒ iv). -/
theorem modularNewform_of_printedNB (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hS : Shimura1973ConjugateEigenforms) (hL : Li1975StrongMultiplicityOneWeightTwo)
    (hC : Carayol1986RationalNewformEulerFactors) (hF : Faltings1983EulerFactorRigidityQ) :
    ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd :=
  modularNewform_of_bcdt_liCarayolNB hB (liCarayolNewformOfModular_of_printed_corollaries hS hL hC hF)

end ZInQ.Manuscript.RC.PrintsAnalytic
