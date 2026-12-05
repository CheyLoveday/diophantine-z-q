import ZInQKernel.Contrib.OneProof.Ms74Final.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E1_Level
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E7_FinalS

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms74Final.Rows` (generated): its declarations over the central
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
open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve CartesianMonoidalCategory
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript.RC.Ms2ThetaRows
open PMWire PMGeometry PreparedParam ThetaBound MsThetaCM O7Actual O7Assemble O7Orbits O7Residual
  ThetaClose AtkinPin PicardFibers Eichler Adelic ThetaJoin
open ZInQ.Manuscript.RC.GoodReduction (generic)
open ZInQ.Contrib.OneProof.Ms2Final
namespace ZInQ.Contrib.OneProof.Ms74Final

section Stage

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
  [NeZero (StageKummer.level ℓ)] (hB : TameExclusionNC s) [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  {i : ℕ} (Λ : StageLeavesAtNC s hB i)
/-- **The Hecke packets of the row with the eigenvalue `a_q(E_ℓ)`, from detection at the Hecke
pair** (definition): as `Ms2ThetaRows.relationsAt`, the Hecke identity of each packet by
`heckeIdentity_of_chart74`. -/
def relationsAt74NC {Φ : UpperHalfPlane → (((EcurveZ ℓ)⁄ℚ).baseChange ℂ).toAffine.Point}
    (hΦ : ∀ τ, projectiveValue (((X0Branch.model (StageKummer.level ℓ)).complexPoint τ).val ≫
      (fixedMap (C := EcurveZ ℓ) π hQ).left) = Φ τ)
    (ho : ∃ o : Spec (.of ℚ) ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading, projectiveValue o = 0)
    (hAn : ∀ q, q.Prime → ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p →
      AnalyticHecke q Φ (aqE ℓ q))
    (hdet : ∀ q (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) x
      (hx : x ∈ (modelFibre Λ.hecke).ss),
      HeckePairDetect (rowAtNC s hB π hQ Λ) (packetAtNC s hB π hQ Λ q hq hg x hx).toHeckePacket
        (aqE ℓ q)) :
    (rowAtNC s hB π hQ Λ).Relations (aqE ℓ) where
  hecke q hq hg x hx := (packetAtNC s hB π hQ Λ q hq hg x hx).toHeckePacket
  eigen q hq hg x hx := heckeIdentity_of_chart74 (rowAtNC s hB π hQ Λ)
    (packetAtNC s hB π hQ Λ q hq hg x hx) hΦ (hAn q hq hg) (hdet q hq hg x hx) ho

end Stage

section Leaves

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (hr : ∃ c : ℚ, (c : ℂ) = I.κ)
/-- **Detection at the Hecke pair of every packet of the rowsNC** (statement). -/
abbrev HeckeRowsDetectNC (hB : TameExclusionNC s) (Λ : ∀ i, StageLeavesAtNC s hB i) : Prop :=
  ∀ i q (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) x
    (hx : x ∈ (modelFibre (Λ i).hecke).ss),
    HeckePairDetect (rowsNC s hr hB Λ i)
      (packetAtNC s hB (scaleπNC I hr) (scaleQNC I hr) (Λ i) q hq hg x hx).toHeckePacket (aqE ℓ q)

/-- The Hecke packets of the rowsNC from the stage leaves, from detection at the Hecke pair
(definition; as `Ms2ThetaRows.relations`). -/
abbrev relations74NC (hB : TameExclusionNC s) (Λ : ∀ i, StageLeavesAtNC s hB i)
    (hgood : GoodReductionOffLevel ℓ) (detect : HeckeRowsDetectNC s hr hB Λ) (i : ℕ) :
    (rowsNC s hr hB Λ i).Relations (aqE ℓ) :=
  relationsAt74NC s hB (scaleπNC I hr) (scaleQNC I hr) (Λ i) (scale_anNC I hr) (scaleOriginNC hr)
    (analyticHecke_stageNC hgood i) (detect i)

end Leaves

open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC)
end ZInQ.Contrib.OneProof.Ms74Final
