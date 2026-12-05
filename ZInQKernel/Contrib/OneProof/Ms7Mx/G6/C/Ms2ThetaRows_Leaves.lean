import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2ThetaRows_Rows

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Leaves` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
namespace ZInQ.Manuscript.RC.Ms2ThetaRows

open PMWire PMGeometry PreparedParam ThetaBound MsThetaCM O7Actual O7Assemble O7Orbits O7Residual
  ThetaClose AtkinPin PicardFibers Eichler Adelic ThetaJoin
open ZInQ.Manuscript.RC.GoodReduction (generic)
section Leaves

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] {hr : ∃ c : ℚ, (c : ℂ) = I.κ}
/-- The origin of the parametrization at the scale of `I`: the image of the cusp at infinity has
value zero (PROVED, `ThetaBound.stageZero'NC`). -/
theorem scaleOriginNC (hr : ∃ c : ℚ, (c : ℂ) = I.κ) :
    ∃ o : Spec (.of ℚ) ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading, projectiveValue o = 0 :=
  ⟨_, stageZero'NC I hr (scaleπNC I hr) (scaleQNC I hr) (scale_anNC I hr)⟩

/-- The analytic Hecke relation at every good prime of a stage, from `GoodReductionOffLevel`
(PROVED). -/
theorem analyticHecke_stageNC (hgood : GoodReductionOffLevel ℓ) (i : ℕ) (q : ℕ) (hq : q.Prime)
    (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) :
    AnalyticHecke q (phiAn ((EcurveZ ℓ)⁄ℚ)
      (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ) (aqE ℓ q) :=
  analyticHecke_ENC I hq fun v hv => hgood v (hv ▸ fun h => hg (dvd_mul_of_dvd_left h _))

variable (s hr)
/-- The rowsNC from the stage leaves (definition). -/
abbrev rowsNC (hB : TameExclusionNC s) (Λ : ∀ i, StageLeavesAtNC s hB i) (i : ℕ) :=
  rowAtNC s hB (scaleπNC I hr) (scaleQNC I hr) (Λ i)

end Leaves

end ZInQ.Manuscript.RC.Ms2ThetaRows
