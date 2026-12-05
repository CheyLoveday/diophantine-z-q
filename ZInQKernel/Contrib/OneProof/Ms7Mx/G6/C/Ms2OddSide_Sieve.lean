import ZInQKernel.Contrib.OneProof.Ms2OddSide.Sieve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsO6_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsOddModel_Support
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_Arithmetic

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2OddSide.Sieve` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open Filter
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.Ms2OddSide

open ThetaBound
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithfulNC I s)
/-- The coefficients of the actual stage vanish when the Legendre test at the stage prime fails
(PROVED; tex 2531–2532, from the proved division-prime local support). -/
theorem stageCoeff_eq_zero_of_legendreNC (θ D : ℕ)
    (hleg : legendreSym (Φ.stage θ).ell (D : ℤ) ≠ 1) : Φ.stageCoeff θ D = 0 := by
  rw [Φ.stageCoeff_eq_aθ θ D]
  unfold ThetaCoeff.Lift.aθ ThetaCoeff.Lift.H thetaCoeff
  rw [Finset.sum_eq_zero, map_zero]
  intro z _
  rw [finsum_mem_eq_zero_of_forall_eq_zero, mul_zero]
  rintro x ⟨-, hx⟩
  show ThetaJoin.schwartz _ _ _ _ _ z x = 0
  refine MsO6.schwartz_eq_zero_of_legendre _ _ _ _ _ (Φ.stageDivisionSupport θ) z x D hx ?_
  intro h1
  apply hleg
  have hmD : ((Φ.m * D : ℕ) : ℤ) = (Φ.m : ℤ) * (D : ℤ) := by push_cast; rfl
  rw [hmD, legendreSym.mul, Φ.legendre_m θ, one_mul] at h1
  exact h1

end ZInQ.Manuscript.RC.Ms2OddSide
