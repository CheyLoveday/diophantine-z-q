import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Adapters
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3HalfWeight_ThetaJ
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_Pre
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2ThetaRows_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2AppFLocal_Route
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3HalfWeight_KSplitBlocks
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_W7Constituents

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Adapters` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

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
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels)
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC EvenLowerBoundNC)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC RevGen)
open ZInQ.Manuscript.RC.ThetaBound (withTheta)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.MsProp96 (SwitchPrimesRegular)
open ZInQ.Contrib.OneProof.MsCalibration (PackageMovingTraceBound PackagePresentations)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Contrib.OneProof.Ms2Calibration (CompanionAddressDataSevenT cEE)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Contrib.OneProof.Ms2Final
section Pieces

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0}
  {S : Finset ℕ}
/-- **`W7cHalfBlocksNC` is PROVED** from the printed leaves. -/
theorem w7cHalfBlocks_of_leavesNC (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    (D : ZInQ.Manuscript.RC.AddressGenuine.LabelData W) (G : GenuineEvenSourceNC L hk S)
    (hS : D.m₂.primeFactors = S) : W7cHalfBlocksNC D G := by
  intro p hp hpS hpm _
  refine halfIntegralBlocks_of_leavesNC hθ hU G D.m₂_pos.ne' (fun q hq => ?_) hp hpS hpm
  rw [← hS] at hq
  exact (Nat.mem_primeFactors.1 hq).2.1

end Pieces

end ZInQ.Contrib.OneProof.Ms3HalfWeight
