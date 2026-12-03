import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms6Final_Guard_Canonical
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3Interface_Base

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Base` (generated): its declarations over the central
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

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes EvenPlace
open ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Manuscript.RC.MsSourceTable ZInQ.Manuscript.RC.MsAppFLocal ZInQ.Manuscript.RC.Ms2AppFLocal
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC EvenLowerBoundNC)
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.GenusData (GenusLeaves GenusConventions genusData
  genusOddInstance_of_leaves)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Manuscript.Ms2AppE (AppEGenuineInputs evenScalar32_of_genuine)
section Aux

/-- **The support condition of the guarded canonical pre datum** (PROVED; the proof of
`Ms2Final.pre2_supportSpec`). -/
theorem pre2_supportSpecGNC (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) : SupportSpec ((dataMGNC D₀ C₀ T ℓ h).withHstar h) := by
  have hS0 : S0 ℓ ⊆ ((dataMGNC D₀ C₀ T ℓ h).withHstar h).S := by
    intro p hp
    change p ∈ supportOfK (kSelectionGNC C₀ T) ℓ h
    simp only [supportOfK, avoidSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hp))
  refine ⟨fun p hp => pre2_prime_of_mem_supportOfK hp, hS0 (by simp [S0]),
    hS0 (by simp [S0]), fun p hp hd => hS0 ?_⟩
  simp [S0, Nat.mem_primeFactors, hp, hd, hℓ.ne']

/-- **Base data with the certificate installed, over the guarded data** (definition; as
`Ms2Final.pre2Base`): at `ℓ > 0` the contraction certificate of the source table of the guarded
canonical pre datum, at `ℓ = 0` the predicate of `D₀ ℓ h`. -/
def pre2BaseGNC (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ) :
    ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  withPartition (D₀ ℓ h) (fun d =>
    if hℓ : 0 < ℓ then
      partitionCertificate ((dataMGNC D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecGNC D₀ C₀ T hℓ h)
        (sourceTable ((dataMGNC D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecGNC D₀ C₀ T hℓ h)) d
    else (D₀ ℓ h).Partitionable d)

end Aux

section Genus

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
  (C₀ : CNGNC)
  (T : ℕ → ℤ → Finset ℕ)
/-- The pre datum of the guarded canonical data over the certificate-carrying base
(definition). -/
abbrev W0GNC (ℓ : ℕ) (h : ℤ) : WData ℓ := (dataMGNC (pre2BaseGNC D₀ C₀ T) C₀ T ℓ h).withHstar h

end Genus

end ZInQ.Contrib.OneProof.Ms6Final
