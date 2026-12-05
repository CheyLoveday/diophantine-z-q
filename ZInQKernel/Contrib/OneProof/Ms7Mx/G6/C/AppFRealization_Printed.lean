import ZInQKernel.Contrib.OneProof.AppFRealization.Printed
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_PlacedRamifiedFactor
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.AppFRealization_Origin

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.AppFRealization.Printed` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.AppFRealization

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix PrintsArith
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField

section Component

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W C τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)]
variable {p : ℕ} [Fact p.Prime]
variable (A) in
/-- The distinct sources of the actual lists of a row. -/
abbrev RowSourcesNC : Type := ↥(cuspSources (distinctCuspColumns A (evenBlockLevel_dvdNC (P := P))))

end Component

end ZInQ.Manuscript.RC.AppFRealization
