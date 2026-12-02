import ZInQKernel.Contrib.OneProof.OddStagedLeaf.OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.OddStagedLeaf.OddSign`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.OddStagedLeaf

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Nonvanishing ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower
/-- Modularity in newform form from BCDT and the three print fields (the term of the leaves'
`modularNewform`). -/
theorem modularNewform_of_fieldsG3 (P : Prints)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    PrintsAnalytic.ModularNewform :=
  ZInQ.Contrib.OneProof.Ms7Mx.G3a.modularNewform_of_matching P.bcdt shim car fal

/-- BFH's twist sign from BCDT and the three print fields (the term of the leaves'
`twistSign`). -/
theorem bfhTwistSign_of_fieldsG3 (P : Prints)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    BFHTwistSign :=
  FromRC8.bfhTwistSign_of_curve
    (TwistDictionary.twistedRootNumberCurve_of_print
      PrintsAnalytic.twistedFunctionalEquation_proved (modularNewform_of_fieldsG3 P shim car fal)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewform (modularNewform_of_fieldsG3 P shim car fal))

end ZInQ.Manuscript.RC.OddStagedLeaf
