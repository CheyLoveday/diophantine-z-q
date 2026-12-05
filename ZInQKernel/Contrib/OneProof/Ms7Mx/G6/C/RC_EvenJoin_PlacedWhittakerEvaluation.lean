import ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedWhittakerEvaluation
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_PlacedLocal

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedWhittakerEvaluation` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs BlocksPerU EvenBudget EvenExpansion
open IsDedekindDomain NumberField O12 O12Local PrintsArith Symbols ThetaCoeff Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)] [NeZero (conductor W.S)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvdNC (P := P)) v)
variable (hIndependent : OldNewIndependenceWeightTwo)
omit [NeZero (conductor W.S)] in
/-- Supply the finite evaluation premise for the placed row. -/
theorem PlacedCuspLists.dilationWhittakerAt_of_formsNC {p : ℕ} (hp : p.Prime) :
    D.DilationWhittakerAtNC hIndependent hp.ne_zero :=
  ⟨D.whittakerColumnValues (evenTypes W.S hS.1) hIndependent hp⟩

end ZInQ.Manuscript.RC.EvenJoin
