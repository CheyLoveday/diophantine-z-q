import ZInQKernel.Contrib.OneProof.OddStagedLeaf.OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.OddStagedLeaf.OddSign`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.OddStagedLeaf

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Nonvanishing ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower
/-- Modularity in newform form from BCDT and the three print fields (the term of the leaves'
`modularNewform`). -/
theorem modularNewform_of_fieldsG4 (P : Prints)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    PrintsAnalytic.ModularNewform :=
  ZInQ.Contrib.OneProof.Ms7Mx.G3a.modularNewform_of_matching P.bcdt shim car fal

/-- BFH's twist sign from BCDT and the three print fields (the term of the leaves'
`twistSign`). -/
theorem bfhTwistSign_of_fieldsG4 (P : Prints)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    BFHTwistSign :=
  FromRC8.bfhTwistSign_of_curve
    (TwistDictionary.twistedRootNumberCurve_of_print
      PrintsAnalytic.twistedFunctionalEquation_proved (modularNewform_of_fieldsG4 P shim car fal)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewform (modularNewform_of_fieldsG4 P shim car fal))

end ZInQ.Manuscript.RC.OddStagedLeaf
