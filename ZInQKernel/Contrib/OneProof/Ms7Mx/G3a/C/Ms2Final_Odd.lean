import ZInQKernel.Contrib.OneProof.Ms2Final.Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.Ms2Final.Odd`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms2Final

open scoped WeierstrassCurve
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.OddDensity (StageModel oddDensityModels_of_stageModels)
open ZInQ.Manuscript.RC.MsOddModel (StageSideInputs ConstituentPackage stageModel_of)
open ZInQ.Manuscript.RC.MsThetaCM (ThetaLeavesE)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)
open Filter
section Local

variable (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hℓ : 0 < ℓ)
  {W : WData ℓ}
/-- **The odd sign on a datum with a stage setup** (PROVED): the admissible parameters of `W` are
prepared (`StagesFrom`), and prepared parameters are positive-prepared at `Sunit ⊇ S₀(ℓ)`. -/
theorem odd2_hsignG3 (P : Prints) (Θ : ThetaSetup W)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {Sunit : Finset ℕ}
    (hprep : W.prepared = preparedSeparated Sunit W.S) (hbase : S0 ℓ ⊆ Sunit) :
    Visibility.AdmissibleOddSign W.toRCData :=
  OddStagedLeaf.admissibleOddSign_of_positivePrepared
    (OddStagedLeaf.bfhTwistSign_of_fieldsG3 P shim car fal) P.bcdt hadm.1
    (rootNumberNode_proof P ℓ hadm hSel) hbase fun θ Dd hD => by
      have hD' : W.admissible θ Dd := hD
      rw [Θ.s.hstages.admissible_eq] at hD'
      have hp := hD'.1
      rw [hprep] at hp
      exact hp.1

end Local

end ZInQ.Contrib.OneProof.Ms2Final
