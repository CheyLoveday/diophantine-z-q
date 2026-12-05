import ZInQKernel.Contrib.OneProof.MsFinalGlue.ThetaBinding
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsFinalGlue_OddTransport
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_Actual

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsFinalGlue.ThetaBinding` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.MsFinalGlue

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
section Pin

open ZInQ.Manuscript.RC.Wiring.KernelFields
/-- **A stage setup of a datum** (definition, data): a genus instance, a multiplier and the
witness/detector setup (`StageKummer.SetupNC`) on it. -/
structure ThetaSetupNC {ℓ : ℕ} (W : WData ℓ) : Type 1 where
  I : GenusOddInstanceNC W
  L : ℕ
  s : StageKummer.SetupNC I L

/-- The bound representative of a stage setup at the level of the stages. -/
abbrev ThetaSetupNC.rep {ℓ : ℕ} {W : WData ℓ} (Θ : ThetaSetupNC W) : ℕ → ℤ → ℤ :=
  thetaRepNC Θ.s (StageKummer.level ℓ).primeFactors.card

/-- The witness/detector setup does not read `δ_o` (definition). -/
def setupWithChoicesNC {h : ℤ} (δ : ℤ) {I : GenusOddInstanceNC (W.withHstar h)}
    (s : StageKummer.SetupNC I L) :
    StageKummer.SetupNC (genusOddInstanceWithChoicesNC δ I) L where
  eE := s.eE
  Dw := s.Dw
  hDw := s.hDw
  dat := s.dat
  hdat := s.hdat
  w := s.w
  eA := s.eA
  Q := s.Q
  hQw := s.hQw
  hQ := s.hQ
  d := s.d
  F₀ := s.F₀
  σ := s.σ
  hσ := s.hσ
  a := s.a
  b := s.b
  hb := s.hb
  hvalue := s.hvalue
  B := s.B
  q := s.q
  hstages := ⟨s.hstages.stages_eq, s.hstages.Mθ_eq, s.hstages.admissible_eq⟩

end Pin

end ZInQ.Contrib.OneProof.MsFinalGlue
