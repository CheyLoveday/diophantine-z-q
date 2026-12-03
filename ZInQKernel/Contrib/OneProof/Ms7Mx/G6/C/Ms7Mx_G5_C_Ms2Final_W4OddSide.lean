import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms2Final_W4OddSide
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms2OddSide_Level

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms2Final_W4OddSide` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms2Final

open scoped WeierstrassCurve
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.MsOddModel (ConstituentPackage OffFilterVanish OddFilterCoeff
  SupportVanish)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove UnitSieveAt)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC dataM pinLstar oddStagedWithChoicesNC
  canonCoordInputsKNBNC)
open Filter
section Generic

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
/-- **`hbad` at the stage of a faithful theta side** (PROVED, `Ms2OddSide.actualStages_hbadNBNC`, `ℓ`
admissible, from `ModularNewform`). -/
theorem w4o_hbad_ofNBNC (hMN : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hadm : Adm ℓ)
    (Φ : ThetaSideFaithfulNC I s) (θ : ℕ) :
    ∀ p, p.Prime → p ∉ (Φ.stage θ).weights.support → ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ) :=
  Ms2OddSide.actualStages_hbadNBNC I s Φ.F Φ.hr (scaleπNC I Φ.hr) (scaleQNC I Φ.hr) (scale_anNC I Φ.hr)
    Φ.hN Φ.hcop Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations hMN hadm θ

end Generic

end ZInQ.Contrib.OneProof.Ms2Final
