import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.EvenAuxFaithful_Scoped
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_OddModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_EvenUpperCubes_Application

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.EvenAuxFaithful_Scoped` (generated): its declarations over the central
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
namespace ZInQ.Manuscript.RC.EvenAuxFaithful

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary
open IsDedekindDomain NumberField
variable {ℓ : ℕ} {W : WData ℓ} {C : Even.CentralNormalizationNC (Ecurve ℓ)}
variable (hS : SupportSpec W) (P : SourceFamilyNC W C) (Z : ScopedSourceFamilyNC P)
/-- **The prepared unit seeds of the source family, scoped.** -/
theorem symbolFamily_seed_scopedNBNC (hL : LstarTargetOdd W.toRCData) (hReal : ScopedRealizationsNC hS Z)
    (τ : SqClass (conductor W.S)) (ht : PreparedType W (evenTypes W.S hS.1) τ) :
    ∃ Γ, IsUnitSeed (evenSign W.S) (symbolFamilyNC P hS τ) Γ := by
  classical
  have h := prepared_hasReferenceNB W hS hL ht
  simpa only [symbolFamilyNC, dite_eq_left h] using (source_rules_and_seed_scopedNC hS P Z hReal τ h).2

/-- **The five auxiliary-factor clauses at the source family**, on the
record with its certificate installed. -/
theorem auxFactorAt_scopedNBNC (hL : LstarTargetOdd W.toRCData) (hReal : ScopedRealizationsNC hS Z) :
    AuxFactorAt (withPartitionCertificate W hS (symbolFamilyNC P hS)) (evenTypes W.S hS.1)
      (symbolFamilyNC P hS) :=
  ⟨fun _ hp => (conductor_support hS.1 hS.2.1 hp).1, symbolFamily_rules_scopedNC hS P Z hReal,
    symbolFamily_offNC P hS, symbolFamily_seed_scopedNBNC hS P Z hL hReal,
    fun _ hd hsf hc hpart => ⟨hd, hsf, hc, hpart⟩⟩

/-- **The fixed-level source consequences on the installed record, scoped.** -/
theorem sourceConsequences_scopedNBNC (hCW : C.Lstar = W.Lstar) (hReal : ScopedRealizationsNC hS Z)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : HasseConvergence)
    (hs : Even.EvenScalar32NC (Ecurve ℓ) (N₀ ℓ) C) :
    SourceConsequenceInputsNC (withPartitionCertificate W hS (symbolFamilyNC P hS))
      (evenTypes W.S hS.1) (symbolFamilyNC P hS) :=
  sourceConsequences_of_sourceFamilyNBNC hS P hCW (sourceRules_of_scopedNC hS P Z hReal) hℓ hM hH hs

end ZInQ.Manuscript.RC.EvenAuxFaithful
