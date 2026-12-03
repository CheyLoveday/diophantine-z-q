import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.MsFinalGlue_Address
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RCKernelFields_Selection

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.MsFinalGlue_Address` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.MsFinalGlue

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressLeaf (CoordInputs)
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels AddressDensityLeaf
  KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport levelPrimes exclusions)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC RevGen)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs kSplitSeed_of_selection)
section Canon

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ} (hK : KSpecNB kSel) {ℓ : ℕ} {h δ : ℤ}
/-- **The coordinated inputs over the canonical data at the unit support `avoidSet ℓ h`**
(definition), with the stage sequence of an odd staged instance of the final datum whose prime
exclusion contains the fixed support. -/
def canonCoordInputsKNBNC (hℓ : 0 < ℓ)
    (hcomp : CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hU : ¬ ((canonDataK D₀ kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (J : OddStagedInstanceNC ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) :
    CoordInputs ((canonDataK D₀ kSel ℓ h).withChoices h δ) :=
  CoordInputs.ofStagedWithNC hℓ hcomp hU (avoidSet ℓ h) supportOfK_prime
    (avoidSet_subset_supportOfK kSel ℓ h) (S0_subset_avoidSet ℓ h) (hK.disjoint ℓ h) rfl J hJB

end Canon

end ZInQ.Contrib.OneProof.MsFinalGlue
