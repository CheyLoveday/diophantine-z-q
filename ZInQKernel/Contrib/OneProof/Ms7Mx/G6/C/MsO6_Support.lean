import ZInQKernel.Contrib.OneProof.MsO6.Support
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsO6_Stage

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsO6.Support` (generated): its declarations over the central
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
  ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.ThetaBound

namespace ThetaSideFaithfulNC

open MsO6
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithfulNC I s)
/-- The division-prime local support at every stage (statement; see `MsO6.DivisionSupport`). -/
def StageDivisionSupport : Prop :=
  ∀ θ, DivisionSupport Φ.Coeff (Φ.stage θ).ell (Φ.stage θ).mod_four

/-- `(m / ℓ₀) = 1` at every stage (PROVED): `(-m / ℓ₀) = -1` (the discriminant data) and
`(-1 / ℓ₀) = -1` (`ℓ₀ ≡ 3 mod 4`), tex 8437–8438. -/
theorem legendre_m (θ : ℕ) : legendreSym (Φ.stage θ).ell (Φ.m : ℤ) = 1 := by
  have hinert : legendreSym (Φ.stage θ).ell (-(Φ.m : ℤ)) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact (Φ.H θ).inert
  have h2 : (Φ.stage θ).ell ≠ 2 := by
    intro h
    have := (Φ.stage θ).mod_four
    rw [h] at this
    norm_num at this
  have hneg : legendreSym (Φ.stage θ).ell (-1) = -1 := by
    rw [legendreSym.at_neg_one h2]
    exact ZMod.χ₄_nat_three_mod_four (Φ.stage θ).mod_four
  have : -(Φ.m : ℤ) = -1 * (Φ.m : ℤ) := by ring
  rw [this, legendreSym.mul, hneg] at hinert
  linarith

end ThetaSideFaithfulNC

end ZInQ.Manuscript.RC.ThetaBound
