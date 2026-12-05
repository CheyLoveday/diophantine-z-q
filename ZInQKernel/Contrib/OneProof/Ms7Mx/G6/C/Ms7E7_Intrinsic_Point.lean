import ZInQKernel.Contrib.OneProof.Ms7E7.Intrinsic.Point
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms4Final_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms6Final_Guard_Base

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7E7.Intrinsic.Point` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms7E7

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC oddStagedWithChoicesNC canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData f5Const vis_lam f5_hlevel f5_hstar
  prepared_of_positivePrepared SievedConstituentInputs sieved_oddDensityModels
  ms3_hleg_ofNC sievedOddPackage_of_coords RefsOddNC)
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
section Odd

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNGNC}
  {T : ℕ → ℤ → Finset ℕ}
  {ℓ : ℕ}
  {h : ℤ}
/-- The support conditions of the intrinsic datum at one setup (PROVED). -/
theorem hSANC (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hℓ : 0 < ℓ) :
    SupportSpec (intrinsicData ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)) :=
  supportSpec_intrinsic _ hℓ h

end Odd

end ZInQ.Contrib.OneProof.Ms7E7
