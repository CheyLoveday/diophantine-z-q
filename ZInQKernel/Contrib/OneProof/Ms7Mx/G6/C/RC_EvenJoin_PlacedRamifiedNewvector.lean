import ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedRamifiedNewvector
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_PlacedWhittakerEvaluation

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedRamifiedNewvector` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs BlocksPerU EvenBudget EvenExpansion HeckeRing.GL2 Matrix
open IsDedekindDomain ModularForm NumberField O12 O12Local PrintsArith Symbols ThetaCoeff Wiring
open UpperHalfPlane ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvdNC (P := P)) v)
variable (hIndependent : OldNewIndependenceWeightTwo)
variable (H : D.sourceAttachmentsNC (hS := hS) hIndependent)
variable {p : ℕ} [Fact p.Prime] (Q : LocalPair p)
local notation "Columns" => ↥(distinctCuspColumns A (evenBlockLevel_dvdNC (P := P)))
local notation "Sources" => ↥(cuspSources (distinctCuspColumns A (evenBlockLevel_dvdNC (P := P))))
local notation "Y" => D.inventory (evenTypes W.S hS.1) hIndependent
/-- GLUE (tex 9773–9840, 9855–9861). Realize each required local factor on
the place and representation already chosen for the source. Supply the
individual classical Whittaker tests when the undilated column occurs. -/
def PlacedCuspLists.RamifiedLocalModelAtNC : Prop :=
  ∀ s : Sources, p ∣ (Y).sourceLevel s →
    ∃ R : RamifiedFactor (FixedField D.w) Q (H s).ρ,
      (∃ x : Columns, (Y).origin x = s ∧ (Y).degree x = 1) →
        s.val.LocalWhittakerTest R D.κ

/-- Compute the source coefficient on the local line from the
individual classical Whittaker tests. -/
theorem PlacedCuspLists.ramifiedNewvectorAt_of_whittakerTestsNC
    (h : D.RamifiedLocalModelAtNC hIndependent H Q) :
    D.RamifiedNewvectorAtNC hIndependent H Q := by
  intro s hs
  obtain ⟨R, hW⟩ := h s hs
  refine ⟨R, fun h1 => D.κ.injective ?_⟩
  rw [ramified_scalar_complex_eq R s.val D.κ (hW h1)]
  change _ = D.κ ((s.val.eigen (T := evenTypes W.S hS.1) D.κ _ _).a p)
  rw [NormalizedCuspSource.eigen_a]

end ZInQ.Manuscript.RC.EvenJoin
