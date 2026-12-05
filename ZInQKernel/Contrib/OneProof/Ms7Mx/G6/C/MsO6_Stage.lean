import ZInQKernel.Contrib.OneProof.MsO6.Stage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_StageCore

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsO6.Stage` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open Filter
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
namespace ZInQ.Manuscript.RC.ThetaBound

namespace ThetaSideFaithfulNC
open ThetaSideFaithful (o6Lift_geom)

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithfulNC I s)
/-- The Brandt lift of the actual stage `θ` (definition): the repository's lift of the stage
data `(G, d, L, F, u)` of `Φ.stage θ`. Its geometric stage is `Φ.theta.S θ` (`o6Lift_geom`). -/
abbrev o6Lift (θ : ℕ) :=
  O12StageVal.pmLift (Φ.stage θ).G (Φ.stage θ).d (Φ.stage θ).L (Φ.stage θ).weights
    (Φ.stage θ).u (Φ.stage θ).hu

/-- **The coefficient function is the reduced Brandt coefficient** (PROVED):
`a_M(n) = H_M(m n) mod 2^M`, with `m = -h_*` read from the local weights. -/
theorem stageCoeff_eq_aθ (θ n : ℕ) :
    Φ.stageCoeff θ n = ThetaCoeff.stageReduction Φ.Coeff (W.Mθ θ) ((Φ.o6Lift θ).aθ n) := by
  have hm : ((Φ.stage θ).weights.m : ℤ) = -W.hstar := (Φ.stage θ).m_eq
  have hz : (-W.hstar * (n : ℤ) : ℤ) = (((Φ.stage θ).weights.m * n : ℕ) : ℤ) := by
    push_cast
    rw [hm]
  have harg : (((-W.hstar * (n : ℤ) : ℤ)) : ℚ) =
      (((Φ.stage θ).weights.m * n : ℕ) : ℚ) := by
    rw [hz]
    push_cast
    rfl
  unfold stageCoeff ThetaCoeff.Lift.aθ ThetaCoeff.Lift.H
  rw [harg]
  rfl

end ThetaSideFaithfulNC

end ZInQ.Manuscript.RC.ThetaBound
