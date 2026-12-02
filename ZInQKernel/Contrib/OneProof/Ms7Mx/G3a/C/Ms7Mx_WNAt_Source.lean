import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3HalfWeight_Ternary_RowForm
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms74Final_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms76Final_Bfh
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms77Final_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms7E7_FinalS
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms7E7_Intrinsic_Point
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms7Mx_Small_LevelSupport
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Source`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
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
theorem f3_intrinsic_atE7AtG3 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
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
    hOld hHL (OddStagedLeaf.bfhTwistSign_of_fieldsG3 P' shim' car' fal')
    (fun _ hA => PrintsAnalytic.exists_rootNumber hM'
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
    (rethetaInstance s.I s.rep)

end Point

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
