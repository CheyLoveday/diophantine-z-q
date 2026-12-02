import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.Ms6Final.Guard.FinalC0`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms6Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevel neZero_level isElliptic_EcurveZ)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.GenuineSelmerW (hS2N_of_avoidSet_subset)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG3 genusOddInstance_of_leavesG3)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Clearing (ClrLeafS3 clrLeafS3_target)
open ZInQ.Contrib.OneProof.Ms3Calibration (PostLeavesTC TwistTorsionUniform cal3_calibrationTarget
  ms3_rankOne KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOdd SievedConstituentInputs intrinsicData)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
section Guard

variable (Lv : GenusLeavesG3) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ)
/-- **A family of stage setups at the indices where the text has one**, over the guarded
canonical base (definition). -/
abbrev ThetaFamGG3 : Type 1 :=
  ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
    ThetaSetup ((dataMG (base3GG3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)

open scoped Classical in
/-- **The guarded canonical base bound by the guarded setups** (definition). -/
def thetaDataG3 (Θ : ThetaFamGG3 Lv D₀ C₀ T) : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  if hc : Adm ℓ ∧ SelmerCorankOne (Ecurve ℓ) ∧ IsGenusPartner ℓ h then
    withTheta (base3GG3 Lv D₀ C₀ T ℓ h) (Θ ℓ h hc.1 hc.2.1 hc.2.2).rep
  else base3GG3 Lv D₀ C₀ T ℓ h

/-- **The reduction at a guarded index** (definition). -/
abbrev thetaAtG3 (Θ : ThetaFamGG3 Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  thetaPt (base3GG3 Lv D₀ C₀ T) (Θ ℓ h hadm hSel hG).rep

variable {Lv D₀ C₀ T}
/-- **At a guarded index the bound base is the reduction** (PROVED, `dite_eq_left`). -/
theorem thetaData_atG3 (Θ : ThetaFamGG3 Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    thetaDataG3 Lv D₀ C₀ T Θ ℓ h = thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG ℓ h := by
  unfold thetaDataG3
  rw [dite_eq_left ⟨hadm, hSel, hG⟩]

/-- **… and so is its canonical datum** (PROVED). -/
theorem dataMG_thetaData_atG3 (Θ : ThetaFamGG3 Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    dataMG (thetaDataG3 Lv D₀ C₀ T Θ) C₀ T ℓ h =
      dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h := by
  unfold dataMG canonDataK pinLstarG
  rw [thetaData_atG3 Θ hadm hSel hG]

/-- **The partition bridge on the guarded base bound by one representative** (PROVED). -/
theorem partitionPtG3 (r : ℕ → ℤ → ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    pre2Gap_partition ((dataMG (thetaPt (base3GG3 Lv D₀ C₀ T) r) C₀ T ℓ h).withHstar h)
      (pre2_supportSpecG (thetaPt (base3GG3 Lv D₀ C₀ T) r) C₀ T hℓ h) := by
  funext d
  show (if hℓ : 0 < ℓ then _ else _) = _
  simp only [hℓ, ↓reduceDIte]
  rfl

end Guard

end ZInQ.Contrib.OneProof.Ms6Final
