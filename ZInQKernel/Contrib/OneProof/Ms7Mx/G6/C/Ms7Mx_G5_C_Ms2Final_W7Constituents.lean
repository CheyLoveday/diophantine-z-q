import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms2Final_W7Constituents
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms2Final_W4OddSide
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms2Final_Even

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms2Final_W7Constituents` (generated): its declarations over the central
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

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressLeaf (CoordInputs)
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels LabelData KSplitSeed)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs PacketInputs)
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC S0Filter omegaN)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC RevGen)
open ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.MsOddModel (ConstituentPackage OddFilterCoeff StageSideInputs)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove UnitSieveAt)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open Filter
section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpecNB kSel) {ℓ : ℕ} {h δ : ℤ}
/-- **The field `place` of `PostLeavesMS2` from the leaves** (definition): `w7c_placeDataNC` at
every genuine even source. -/
def w7c_placeNBNC (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstanceNC ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalizationNC (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : SelectionNC C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (E : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
      W7cEvenInputsNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB))
        (even2_hlowNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB) A hkA hS hk G)) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
      Even2PlaceDataNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB))
        (even2_hlowNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB) A hkA hS hk G) :=
  fun hk G => w7c_placeDataNC mgl (E hk G)

/-- **The field `models` from the leaves** (PROVED, `even2_modelsNBNC` at `w7c_placeNBNC`). -/
theorem w7c_modelsNBNC (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstanceNC ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalizationNC (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : SelectionNC C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (E : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
      W7cEvenInputsNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB))
        (even2_hlowNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB) A hkA hS hk G)) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
        EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData
          (RevGen (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T G.r) :=
  even2_modelsNBNC hK hℓ hodd companion J hJB A hkA hS
    (w7c_placeNBNC hK mgl hℓ hodd companion J hJB A hkA hS E)

/-- **The `K`-split seed at every genuine even source from the leaves** (PROVED,
`kSplitSeed_of_leavesLBAt`; the support conditions from the coordinated inputs). This is what
the consumer of the field `seeds` uses (`kSplitSeed_at_selection` in
`w3t_postLeavesT_of_package`). -/
theorem w7c_kSplitSeedNBNC (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstanceNC ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalizationNC (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : SelectionNC C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hgap : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
      W7cHalfBlocksNC (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData G) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSourceNC C₀ hk (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T),
        KSplitSeed ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData
          (RevGen (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).T G.r) :=
  fun hk G => Ms2Constituents.KSplit.kSplitSeed_of_leavesLBAtNC
    (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB).labelData G A hkA rfl hS
    (coord_support_prime (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB))
    (coord_m₂_primes (canonCoordInputsKNBNC D hK hℓ companion hodd J hJB) (two_mem_supportNC G))
    mgl (hgap hk G)

end Post

end ZInQ.Contrib.OneProof.Ms2Final
