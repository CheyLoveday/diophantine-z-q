import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.OddStageUnary
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E7_FinalS

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3HalfWeight.OddStageUnary` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open ZInQ.Manuscript.RC Ternary
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.ThetaJoin

section Faithful

variable {ℓ : ℕ} {W : Wiring.WData ℓ} {I : Wiring.GenusOddInstanceNC W} {L : ℕ}
  {s : StageKummer.SetupNC I L}
  [NeZero (ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))]
  [NeZero (StageKummer.level ℓ)] [((Wiring.EcurveZ ℓ).baseChange ℚ).IsElliptic]
  (Φ : ThetaBound.ThetaSideFaithfulNC I s) (θ : ℕ)
theorem faithful_hneNC : 2 * Φ.m * StageKummer.level ℓ * (s.q.stage θ).p ≠ 0 := by
  have hm : Φ.m ≠ 0 := by have := (Φ.H θ).odd; omega
  have hl : (s.q.stage θ).p ≠ 0 := (Φ.stage θ).prime.out.ne_zero
  have hN := Φ.hN
  positivity

theorem faithfulStage_etaNC [Fact (s.q.stage θ).p.Prime] :
    (Φ.stage θ).weights.η =
      (schwartzPhase (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) Φ.m
        (faithful_hneNC Φ θ)).eta Φ.m := rfl

theorem faithfulStage_parityNC [Fact (s.q.stage θ).p.Prime] :
    (Φ.stage θ).weights.parity =
      (schwartzPhase (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) Φ.m
        (faithful_hneNC Φ θ)).unaryParity := rfl

theorem faithfulStage_supportNC [Fact (s.q.stage θ).p.Prime] :
    (Φ.stage θ).weights.support =
      (schwartzPhase (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) Φ.m
        (faithful_hneNC Φ θ)).support := rfl

/-- Good primes of the type data are good for the stage (`w4o_hgood_of`). -/
theorem faithfulStage_goodNC {W' : Wiring.WData ℓ} (D : AddressGenuine.LabelData W')
    (hdvd : ∀ q, q.Prime → q ∣ 2 * Φ.m * StageKummer.level ℓ → q ∣ D.m₁)
    (hℓ₀ : D.ℓ₀ θ = (s.q.stage θ).p) (r : ℕ) (hr : (D.T₁ θ).Good r) :
    r.Prime ∧ r ∉ (Φ.stage θ).weights.support :=
  Ms2Final.w4o_hgood_ofNC Φ D θ hdvd hℓ₀ r hr

/-- **The field `OddStageForm.unary` at the stages of a faithful theta side** (PROVED), at the
type data `D.T₁ θ` of label data satisfying the hypotheses of `w4o_hgood_of`. -/
theorem oddStageForm_unary_faithfulNC {W' : Wiring.WData ℓ} (D : AddressGenuine.LabelData W')
    (hdvd : ∀ q, q.Prime → q ∣ 2 * Φ.m * StageKummer.level ℓ → q ∣ D.m₁)
    (hℓ₀ : D.ℓ₀ θ = (s.q.stage θ).p) :
    ∃ (M : ℕ) (_ : NeZero M) (ψ₁ : DirichletCharacter ℂ M), ψ₁.Odd ∧
      (∀ q, q.Prime → q ∣ M → ¬ (D.T₁ θ).Good q) ∧
      (∀ k, k ≠ 0 → Ms2Constituents.OddPkg.unaryC (V := Ms7E7.faithfulPlaceNC Φ) (Φ.stage θ) 1
        (k ^ 2) = ψ₁ (k : ZMod M) * k) ∧
      ∀ r, (D.T₁ θ).Good r → ψ₁ (r : ZMod M) =
        (Ms2Constituents.OddPkg.ηQ (V := Ms7E7.faithfulPlaceNC Φ) (Φ.stage θ) r : ℂ) *
          ((jacobiSym (-1) r : ℤ) : ℂ) ^
            (stParity (V := Ms7E7.faithfulPlaceNC Φ) (Φ.stage θ) : ℕ) := by
  have : Fact (s.q.stage θ).p.Prime := (Φ.stage θ).prime
  exact oddStageForm_unary_of_phase (V := Ms7E7.faithfulPlaceNC Φ) (D.T₁ θ) (Φ.stage θ)
    (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) (faithful_hneNC Φ θ)
    (faithfulStage_etaNC Φ θ) (faithfulStage_parityNC Φ θ) (faithfulStage_supportNC Φ θ)
    (fun r hr => (faithfulStage_goodNC Φ θ D hdvd hℓ₀ r hr).2)

end Faithful

end ZInQ.Contrib.OneProof.Ms3HalfWeight
