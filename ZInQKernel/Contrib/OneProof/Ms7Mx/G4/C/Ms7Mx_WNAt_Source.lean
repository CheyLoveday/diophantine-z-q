import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Package
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Cal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms4Final_Addr_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E7_Intrinsic_Point
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Source`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

section Point

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7
/-- **(F.3) on the intrinsic filter at one setup** (PROVED; the proof of
`Ms7E7.f3_intrinsic_atE7`, Waldspurger's input from clause (c)). -/
theorem f3_intrinsic_atE7AtG4 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
    {ℓ : ℕ} {h : ℤ} (P' : Prints) (hM' : PrintsAnalytic.ModularNewform)
    (shim' : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car' : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal' : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hWN : WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (EvenUpperText.N₀ ℓ) (C₀ ℓ hadm.1))
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
    (hMiy : ZInQ.Manuscript.RC.MsAppFLocal.MiyakeThm4617)
    (hOld : ZInQ.Manuscript.RC.Ms2AppFLocal.CasselmanOldspacePS)
    (hHL : Nonvanishing.HoffsteinLuo) :
    F3Target (intrinsicDataE7 ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSA s hadm.1)) :=
  f3Target_intrinsicE7At (hSA s hadm.1) (C := C₀ ℓ hadm.1)
    (pinLstarG_Lstar (thetaPt D₀ s.rep) C₀ hadm.1 h).symm hadm.1 P' hM' hWN hW hR hs hJoint hMiy
    hOld hHL (OddStagedLeaf.bfhTwistSign_of_fieldsG4 P' shim' car' fal')
    (fun _ hA => PrintsAnalytic.exists_rootNumber hM'
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
    (rethetaInstance s.I s.rep)

end Point

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
