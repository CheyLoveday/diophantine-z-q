import ZInQKernel.Contrib.OneProof.RC.ModelGeneric5.StagePrimes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_StageKummer_Reference

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.ModelGeneric5.StagePrimes` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open WeierstrassCurve
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open scoped MatrixGroups
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace ZInQ.Manuscript.RC.ModelGeneric5

section Stages

open ZInQ.Manuscript.RC.StageKummer ZInQ.Contrib.CloudB3RC53.GenusOdd
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : SetupNC I L)
/-- Each stage prime is of good reduction for the integral model of `E_ℓ`
(the existing `StageKummer.stageGood`, applied to the setup's own sequence). -/
theorem stagePrime_not_dvd_discNC (i : ℕ) :
    ¬ ((s.q.stage i).p : ℤ) ∣ (EcurveZ ℓ).Δ := by
  letI := s.eE; letI := s.eA
  exact stageGood (EcurveZ_baseChange ℓ) rfl rfl s.dat s.w s.hQw s.q i

/-- **`h₅` at every stage prime**: `5 ≤ p`. The prime is `3 mod 4` (`stage_mod_fourNC`)
and does not divide `Δ(E_ℓ) = 2304 ℓ⁶`, while `3 ∣ 2304`. -/
theorem stagePrime_five_leNC (i : ℕ) : 5 ≤ (s.q.stage i).p := by
  have hp := (s.q.stage i).prime
  have h4 := stage_mod_fourNC s i
  have hgood := stagePrime_not_dvd_discNC s i
  rw [EcurveZ_disc] at hgood
  by_contra h
  have h3 : (s.q.stage i).p = 3 := by have := hp.two_le; omega
  apply hgood
  rw [h3]
  exact Dvd.dvd.mul_right (by norm_num) _

/-- **`htame` at every stage prime**: if the exclusion set `s.B` of the stage sequence
contains the prime factors of `N φ(N)`, then no stage prime divides `N φ(N)`
(the sequence avoids `s.B` by `StageSequence.excluded`). -/
theorem stagePrime_not_dvd_tameNC {N : ℕ} (hN : 0 < N)
    (hB : (N * N.totient).primeFactors ⊆ s.B) (i : ℕ) :
    ¬ (s.q.stage i).p ∣ N * N.totient := by
  intro h
  apply s.q.excluded i
  apply hB
  exact Nat.mem_primeFactors.mpr ⟨(s.q.stage i).prime, h,
    Nat.mul_ne_zero hN.ne' (Nat.totient_pos.mpr hN).ne'⟩

end Stages

end ZInQ.Manuscript.RC.ModelGeneric5
