import ZInQKernel.Contrib.OneProof.MsOddModel.SupportLocal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Assemble_Stage

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsOddModel.SupportLocal` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.MsOddModel

open ZInQ.Manuscript.RC
open Adelic Eichler LocalWeights ThetaJoin Matrix
open scoped Quaternion

section Actual

open scoped NumberField WeierstrassCurve Classical
open NumberField
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open O7Actual O7Orbits PicardFibers ThetaClose PMGeometry
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
  (i : ℕ) [Fact (s.q.stage i).p.Prime]
  [(ReducedEquation (EcurveZ ℓ) (s.q.stage i).p).IsElliptic]
variable {m : ℕ} (hN : 0 < StageKummer.level ℓ)
  (hcop : (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p) (w : ℕ → ℤˣ)
  (hm : (m : ℤ) = -W.hstar) {ap : ℕ → ℤ} {X : PMAdelic.CoarseFibre}
  (J : PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN hcop X)
  (O : PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN hcop X J)
  (G : PMAdelic.SpecialFibre (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) ap X)
/-- The support of the local data of the actual stage is the set of primes of
`2 · |h_*| · N · ℓ₀` (PROVED). -/
theorem actualStage_mem_supportNC (p : ℕ) (hp : p.Prime) :
    p ∈ (O7Assemble.actualStageNC s i hN hcop H w hm J O G).weights.support ↔
      p ∣ 2 * m * StageKummer.level ℓ * (s.q.stage i).p := by
  change p ∈ (phaseFor (levelRoots hN H w) (exceptionalProduct_ne_zero hN H)).support ↔ _
  rw [show p = (⟨p, hp⟩ : Adelic.Prime).val from rfl, PhaseData.mem_support]
  exact mem_exceptionalPlaces _ _ _ (exceptionalProduct_ne_zero hN H) _

/-- **Integral support at the actual stage** (PROVED; tex 9474–9477): the theta coefficient of
`actualStage …` at `m n` vanishes whenever `n` is divisible by a prime of the support of its
local data, forced at `2, N, h_*, ℓ₀` by the local Schwartz support. -/
theorem actualStage_supportVanishNC :
    ∀ p : ℕ, p.Prime → p ∈ (O7Assemble.actualStageNC s i hN hcop H w hm J O G).weights.support →
      ∀ n : ℕ, p ∣ n →
        Visibility.thetaCoeff (O7Assemble.actualStageNC s i hN hcop H w hm J O G).visibility
          (((O7Assemble.actualStageNC s i hN hcop H w hm J O G).weights.m * n : ℕ) : ℚ) = 0 := by
  intro p hp hs n hpn
  apply thetaCoeff_eq_zero_of_sphere
  intro z x hx hn
  exact schwartz_eq_zero (StageKummer.stage_mod_fourNC s i) hN (levelRoots hN H w)
    (exceptionalProduct_ne_zero hN H) z x hx hn p hp
    ((actualStage_mem_supportNC s i hN hcop H w hm J O G p hp).mp hs) hpn

end Actual

end ZInQ.Manuscript.RC.MsOddModel
