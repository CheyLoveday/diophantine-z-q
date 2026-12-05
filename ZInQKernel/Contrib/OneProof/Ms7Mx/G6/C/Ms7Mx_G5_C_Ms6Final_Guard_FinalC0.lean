import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms4Final_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_ThetaPoint

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_FinalC0` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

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
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC RevGen)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevelNB neZero_levelNB isElliptic_EcurveZ)
open ZInQ.Contrib.OneProof.GenuineSelmerW (hS2N_of_avoidSet_subsetNB)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB genusOddInstance_of_leavesNBNC)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Clearing (ClrLeafS3 clrLeafS3_target)
open ZInQ.Contrib.OneProof.Ms3Calibration (PostLeavesTC TwistTorsionUniform cal3_calibrationTarget
  ms3_rankOne KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOddNC SievedConstituentInputs intrinsicData)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
section Guard

variable (Lv : GenusLeavesNB) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ)
/-- **A family of stage setups at the indices where the text has one**, over the guarded
canonical base (definition). -/
abbrev ThetaFamGNBNC : Type 1 :=
  ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
    ThetaSetupNC ((dataMGNC (base3GNBNC Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)

open scoped Classical in
/-- **The guarded canonical base bound by the guarded setups** (definition). -/
def thetaDataNBNC (Θ : ThetaFamGNBNC Lv D₀ C₀ T) : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  if hc : Adm ℓ ∧ SelmerCorankOne (Ecurve ℓ) ∧ IsGenusPartner ℓ h then
    withTheta (base3GNBNC Lv D₀ C₀ T ℓ h) (Θ ℓ h hc.1 hc.2.1 hc.2.2).rep
  else base3GNBNC Lv D₀ C₀ T ℓ h

/-- **The reduction at a guarded index** (definition). -/
abbrev thetaAtNBNC (Θ : ThetaFamGNBNC Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  thetaPt (base3GNBNC Lv D₀ C₀ T) (Θ ℓ h hadm hSel hG).rep

variable {Lv D₀ C₀ T}
/-- **At a guarded index the bound base is the reduction** (PROVED, `dite_eq_left`). -/
theorem thetaData_atNBNC (Θ : ThetaFamGNBNC Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    thetaDataNBNC Lv D₀ C₀ T Θ ℓ h = thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG ℓ h := by
  unfold thetaDataNBNC
  rw [dite_eq_left ⟨hadm, hSel, hG⟩]

/-- **… and so is its canonical datum** (PROVED). -/
theorem dataMG_thetaData_atNBNC (Θ : ThetaFamGNBNC Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    dataMGNC (thetaDataNBNC Lv D₀ C₀ T Θ) C₀ T ℓ h =
      dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h := by
  unfold dataMGNC canonDataK pinLstarGNC
  rw [thetaData_atNBNC Θ hadm hSel hG]

/-- **The partition bridge on the guarded base bound by one representative** (PROVED). -/
theorem partitionPtNBNC (r : ℕ → ℤ → ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    pre2Gap_partition ((dataMGNC (thetaPt (base3GNBNC Lv D₀ C₀ T) r) C₀ T ℓ h).withHstar h)
      (pre2_supportSpecGNC (thetaPt (base3GNBNC Lv D₀ C₀ T) r) C₀ T hℓ h) := by
  funext d
  show (if hℓ : 0 < ℓ then _ else _) = _
  simp only [hℓ, ↓reduceDIte]
  rfl

end Guard

end ZInQ.Contrib.OneProof.Ms6Final
