import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms4Final_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms4Final_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms3AddrEven_Adapters

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms4Final_Even` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms4Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta eta_neg_oneNC
  buForm_of_thetaLawNC thetaJForm_of_leavesNC w7cHalfBlocks_of_leavesNC)
open ZInQ.Contrib.OneProof.Ms3AddrEven (sourceParityNC sourcePlaceNC sourceScalarsNC ms3_postEvenNBNC)
section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpecNB kSel) {ℓ : ℕ} {h δ : ℤ}
/-- **The post-leaf field `even`** at its binders, from the two printed leaves: the even-data
lane's `ms3_postEvenNBNC` with `BUForm` from `buForm_of_thetaLawNC` and `ThetaJForm` at the derived
parity from `thetaJForm_of_leavesNC` (`sourceParity_eq_zeroNC`). Kind: definition. -/
def ms4_postEvenNBNC (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstanceNC ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalizationNC (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : SelectionNC C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
      W7cEvenInputsNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB))
        (even2_hlowNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB) A hkA hS hk G) :=
  ms3_postEvenNBNC hK hℓ hodd companion J hJB A hkA hS
    (fun hk G => buForm_of_thetaLawNC _ G _ _ _
      (even2_hlowNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB) A hkA hS hk G) hθ)
    (fun _ G => by
      rw [sourceParity_eq_zeroNC hθ G]
      exact thetaJForm_of_leavesNC _ G _ _
        (even2_m₂_primeFactors (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB)) hθ hU)

/-- **The post-leaf field `half`** at its binders, from the two printed leaves
(`w7cHalfBlocks_of_leavesNC`). PROVED. -/
theorem ms4_postHalfNBNC (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstanceNC ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalizationNC (Ecurve ℓ)} :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
      W7cHalfBlocksNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData G :=
  fun _ G => w7cHalfBlocks_of_leavesNC hθ hU _ G
    (even2_m₂_primeFactors (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB))

end Post

end ZInQ.Contrib.OneProof.Ms4Final
