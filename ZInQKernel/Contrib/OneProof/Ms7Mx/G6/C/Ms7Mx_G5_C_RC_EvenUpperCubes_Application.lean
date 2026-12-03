import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_EvenUpperCubes_Application
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_AuxInputs_Source

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_EvenUpperCubes_Application` (generated): its declarations over the central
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
namespace ZInQ.Manuscript.RC.EvenUpperCubes

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols Wiring
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary ZInQ.Contrib.RC53Assist.AuxFactor
attribute [local instance] Nat.fact_prime_two
variable {ℓ : ℕ} {W : WData ℓ} {C : Even.CentralNormalizationNC (Ecurve ℓ)}
/-- The precise fixed-level consequences for the entire source family,
including its original central normalization and its actual units. -/
theorem sourceConsequences_of_sourceFamilyNBNC (hS : SupportSpec W) (P : SourceFamilyNC W C)
    (hCW : C.Lstar = W.Lstar) (hRules : SourceRulesNC hS P)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : HasseConvergence)
    (hs : Even.EvenScalar32NC (Ecurve ℓ) (N₀ ℓ) C) :
    SourceConsequenceInputsNC (withPartitionCertificate W hS (symbolFamilyNC P hS))
      (evenTypes W.S hS.1) (symbolFamilyNC P hS) := by
  obtain ⟨hl, hlevel⟩ := curveLevel_and_supportNB hS hℓ hM hH
  have hN := level_pos_of_bcdtNB (bcdtThmA_of_modularNewformNB hM) hℓ
  exact ⟨hl, ⟨C, hCW⟩, partitionCertificate_iff hS (symbolFamilyNC P hS),
    (scalar32_iff_evenNC C hCW).mpr hs, units33a_of_sourceFamilyNC hS P hCW hRules,
    sourceCubeInputs_of_sourceFamilyNC hS P hRules hN hlevel⟩

end ZInQ.Manuscript.RC.EvenUpperCubes
