import ZInQKernel.Contrib.OneProof.Ms2OddSide.SievedModel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsFinalGlue_ThetaBinding
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2OddSide_Sieve

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2OddSide.SievedModel` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open scoped Classical
open Filter
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.TraceLimits ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.O12Theta ZInQ.Manuscript.RC.OddDensity
open ZInQ.Manuscript.RC.Symbols ZInQ.Manuscript.RC.O12StageVal
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped MatrixGroups
namespace ZInQ.Manuscript.RC.Ms2OddSide

open ThetaBound MsOddModel
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose AtkinPin
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithfulNC I s)
/-- The index `m` of every actual stage is `Φ.m` (PROVED). -/
theorem stage_mNC (θ : ℕ) : (Φ.stage θ).weights.m = Φ.m := by
  have h1 : ((Φ.stage θ).weights.m : ℤ) = -W.hstar := (Φ.stage θ).m_eq
  have h2 : (Φ.m : ℤ) = -W.hstar := Φ.hm
  exact_mod_cast h1.trans h2.symm

end ZInQ.Manuscript.RC.Ms2OddSide
