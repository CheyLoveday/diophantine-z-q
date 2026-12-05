import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_KSplitOldUnit_Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Even_EvenPhase
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_KSplitOldUnit_Source` (generated): its declarations over the central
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
namespace ZInQ.Manuscript.RC.KSplitOldUnit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even PrintsAnalytic Symbols
/-- Apply the existing (E.11) and minimum theorem to the given old form,
reference and initial sieve (tex 8136–8155, 8193–8199). -/
theorem oldSource_of_phaseNBNC {ℓ : ℕ} {C : CentralNormalizationNC (Ecurve ℓ)}
    {S₀ B : Finset ℕ} {D₀ : ℕ} (P : EvenPhaseDataNC (Ecurve ℓ) C (-1) S₀ D₀)
    (h₀ : C.Lstar (-(D₀ : ℤ)) ≠ 0) (hB : ∀ p ∈ B, ¬ p ∣ D₀)
    (hW : WaldspurgerCor2) (hE : (Ecurve ℓ).IsElliptic)
    (hcont : ∀ h : ℤ, h ≠ 0 → Odd h → ∃ F, IsLContinuation (qtwist (Ecurve ℓ) h) F)
    (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel (Ecurve ℓ)) (h9 : EvenLowerBoundNC (Ecurve ℓ) C) :
    ∃ O : OldSourceNC C S₀ B D₀, O.phase = P := by
  have h₀' : C.Lstar ((-1 : ℤ) * (D₀ : ℤ)) ≠ 0 := by simpa using h₀
  obtain ⟨r, hc, δ, ⟨d, hd, hdB, hdne, hδ⟩, hlow⟩ :=
    P.minimum_sievedNB hW hE (Or.inr rfl) h₀' hcont hTM h9 B hB
  refine ⟨⟨P, h₀, r, δ, ?_, ⟨d, ⟨hd, hdB⟩, hdne, hδ⟩, ?_⟩, rfl⟩
  · intro m hm
    simpa only [neg_one_mul] using hc m (P.filter_mem m hm.1)
  · exact fun m hm => hlow m hm.1 hm.2

end ZInQ.Manuscript.RC.KSplitOldUnit
