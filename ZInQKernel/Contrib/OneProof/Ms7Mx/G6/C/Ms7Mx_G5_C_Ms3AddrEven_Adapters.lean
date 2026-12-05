import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3AddrEven_Adapters
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsThetaCM_RowCore
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms2Final_W7Constituents
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsSourceTable_Joint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3AddrEven_EvenData

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3AddrEven_Adapters` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms3AddrEven

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC)
section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpecNB kSel) {ℓ : ℕ} {h δ : ℤ}
/-- **The field `even` of `PostLeavesMS2` from the weight-`3/2` statements** (tex 9446–9554,
9606–9625, 9649–9654): at every genuine even source the place, the phase scalars, the coefficient
field, the parity and the order provenance are the derived ones (`w7cEvenInputs_of_formsNC`).
Kind: definition. -/
def ms3_postEvenNBNC (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstanceNC ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalizationNC (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : SelectionNC C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hB : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
      Ms2Constituents.Even.BUFormNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData G
        (sourcePlaceNC G) (sourceScalarsNC G)
        (even2_m₂_primeFactors (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB))
        (even2_hlowNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB) A hkA hS hk G))
    (hJ : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
      Ms2Constituents.Even.ThetaJFormNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData
        G (sourcePlaceNC G) (sourceScalarsNC G) (sourceParityNC G)) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
      W7cEvenInputsNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB))
        (even2_hlowNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB) A hkA hS hk G) :=
  fun hk G => w7cEvenInputs_of_formsNC _ G _ _ (hB hk G) (hJ hk G)

end Post

end ZInQ.Contrib.OneProof.Ms3AddrEven
