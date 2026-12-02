import ZInQKernel.Contrib.OneProof.RCKernelFields.Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.RCKernelFields.Fields`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring.KernelFields

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53
/-- Modularity in newform form from `Prints` and the three print fields (the same term as
`RCLeaves.modularNewform`). -/
theorem modularNewform_of_fieldsG3 (P : Prints)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    PrintsAnalytic.ModularNewform :=
  ZInQ.Contrib.OneProof.Ms7Mx.G3a.modularNewform_of_matching P.bcdt shim car fal

end ZInQ.Manuscript.RC.Wiring.KernelFields
