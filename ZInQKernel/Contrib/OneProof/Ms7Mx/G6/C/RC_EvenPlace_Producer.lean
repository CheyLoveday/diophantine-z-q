import ZInQKernel.Contrib.OneProof.RC.EvenPlace.Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AppE_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenPlace.Producer` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.EvenPlace

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 PrintsAnalytic
open AppE ZInQ.Manuscript.RC.Even UpperHalfPlane
/-- Additional provenance for the original, unchanged phase record. -/
structure PhaseOriginNC {E : WeierstrassCurve ℚ} {L : CentralNormalizationNC E}
    {σ : ℤ} {S : Finset ℕ} {D₀ : ℕ} (P : EvenPhaseDataNC E L σ S D₀) : Prop where
  retained_eq : P.retained = {D | S0Filter S D₀ D}
  phase_eq : P.z = phase P.N P.η D₀
  psi_order : ∃ e : ℕ, P.ψ ^ (2 ^ e) = 1
  eta_order : ∃ e : ℕ, P.η ^ (2 ^ e) = 1

end ZInQ.Manuscript.RC.EvenPlace
