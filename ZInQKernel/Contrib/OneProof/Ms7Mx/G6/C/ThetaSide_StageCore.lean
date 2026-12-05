import ZInQKernel.Contrib.OneProof.ThetaSide.StageCore
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_Faithful

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.ThetaSide.StageCore` (generated): its declarations over the central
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

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithfulNC I s)
/-- **The coefficient function of the actual stage** (definition):
`a_M(n) = H_M(m n) mod 2^{M_θ} 𝒪`, `m = -h_*`, for the actual stage `Φ.theta.S θ`. -/
def stageCoeff (θ n : ℕ) : Odd.StageRing Φ.Coeff (W.Mθ θ) :=
  Ideal.Quotient.mk (Ideal.span {(2 : Φ.Coeff) ^ W.Mθ θ})
    (thetaCoeff (Φ.theta.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ))

end ThetaSideFaithfulNC

end ZInQ.Manuscript.RC.ThetaBound
