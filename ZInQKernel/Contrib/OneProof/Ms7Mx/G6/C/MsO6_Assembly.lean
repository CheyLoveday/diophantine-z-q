import ZInQKernel.Contrib.OneProof.MsO6.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsO6_Support

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsO6.Assembly` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
namespace ZInQ.Manuscript.RC.ThetaBound

namespace ThetaSideFaithfulNC

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithfulNC I s)
/-- **The division-prime local support at every stage** (PROVED). -/
theorem stageDivisionSupport : Φ.StageDivisionSupport := fun θ =>
  MsO6.divisionSupport (Φ.stage θ).mod_four

end ThetaSideFaithfulNC

end ZInQ.Manuscript.RC.ThetaBound
