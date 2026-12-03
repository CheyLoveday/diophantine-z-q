import ZInQKernel.Contrib.OneProof.RC.EvenUnary.Characters
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenExpansion_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenUnary.Characters` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
set_option maxHeartbeats 800000
namespace ZInQ.Manuscript.RC.EvenUnary

open AddressGenuine AuxInputs EvenBudget EvenExpansion PrintsAnalytic Wiring
open ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53
theorem coprime_supportModulusNC {ℓ : ℕ} {W : WData ℓ}
    {L : CentralNormalizationNC (Ecurve ℓ)} {τ : SqClass (conductor W.S)}
    (P : EvenSourceNC W L τ) (hS : SupportSpec W) (n : ℕ) :
    n.Coprime (P.phaseData.N * conductor W.S) ↔ n.Coprime (conductor W.S) := by
  refine ⟨fun h => h.coprime_dvd_right (dvd_mul_left _ _), fun h => ?_⟩
  apply coprime_of_support
  · intro p hp hd
    exact (hp.dvd_mul.mp hd).elim (P.phaseData.hNS p hp)
      ((conductor_support hS.1 hS.2.1 hp).mp)
  · exact (coprime_conductor hS.1 hS.2.1 _).mp h

end ZInQ.Manuscript.RC.EvenUnary
