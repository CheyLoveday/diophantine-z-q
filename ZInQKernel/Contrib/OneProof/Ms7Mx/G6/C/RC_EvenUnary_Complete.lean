import ZInQKernel.Contrib.OneProof.RC.EvenUnary.Complete
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenUnary_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenUnary.Complete` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
set_option maxHeartbeats 1200000
namespace ZInQ.Manuscript.RC.EvenUnary

open AddressGenuine AuxInputs BlocksPerU Complex CongruenceSubgroup EvenBudget EvenExpansion
open Matrix Matrix.SpecialLinearGroup ModularForm O12 PrintsAnalytic ThetaCoeff UpperHalfPlane Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53
open scoped MatrixGroups ModularForm
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
/-- The weighted Poisson law of the actual positive sieved unary shell,
at the intrinsic level and with the prescribed scalar on every unit. -/
theorem evenUnaryStageLawNC (P : EvenSourceNC W L τ) (hS : SupportSpec W)
    (i : Fin 2) {j : ℕ} (hj : 0 < j) :
    EvenUnaryStageLawNC P hS i j :=
  evenUnaryStageLaw_of_ordinaryDilationNC P hS i hj (ordinaryDilationComparison_proved _ hj)

end ZInQ.Manuscript.RC.EvenUnary
