import ZInQKernel.Contrib.OneProof.Ms2Final.Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms2Final.Odd`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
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
theorem odd2_hsignG4 (P : Prints) (Θ : ThetaSetup W)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {Sunit : Finset ℕ}
    (hprep : W.prepared = preparedSeparated Sunit W.S) (hbase : S0 ℓ ⊆ Sunit) :
    Visibility.AdmissibleOddSign W.toRCData :=
  OddStagedLeaf.admissibleOddSign_of_positivePrepared
    (OddStagedLeaf.bfhTwistSign_of_fieldsG4 P shim car fal) P.bcdt hadm.1
    (rootNumberNode_proof P ℓ hadm hSel) hbase fun θ Dd hD => by
      have hD' : W.admissible θ Dd := hD
      rw [Θ.s.hstages.admissible_eq] at hD'
      have hp := hD'.1
      rw [hprep] at hp
      exact hp.1

end Local

end ZInQ.Contrib.OneProof.Ms2Final
