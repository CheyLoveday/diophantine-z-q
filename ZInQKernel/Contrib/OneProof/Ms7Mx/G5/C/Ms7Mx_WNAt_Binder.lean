import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Binder
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_EvenLowerBound
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CompanionUnit_Provider
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_AppE_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaForward
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_AppE_Rational
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Adapters

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Binder`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC ZInQ.Manuscript.RC.PrintsAnalytic
  UpperHalfPlane
open ZInQ.Manuscript.RC.AppE
open ZInQ.Manuscript.RC.Even (S0Filter S0Filter.spec S0Filter.self CentralNormalization
  EvenPhaseData)
open ZInQ.Manuscript.RC.EvenPlace (PhaseOrigin)
/-- **`EvenPhaseData` from the prints, Waldspurger's input at the instance itself** (PROVED; the
proof of `AppE.evenPhaseData_of_prints`, with `WNAt E σ S₀ D₀` in place of the print). -/
theorem evenPhaseData_of_printsAtNB (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hTw : HalfIntegralTwist)
    (hH : HasseConvergence) {E : WeierstrassCurve ℚ} [hE : E.IsElliptic]
    (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E)
    (L : ZInQ.Manuscript.RC.Even.CentralNormalization E) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (S₀ : Finset ℕ) (hS₀ : ∀ p ∈ S₀, p.Prime) (h2 : 2 ∈ S₀)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt E N w → ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S₀)
    {D₀ : ℕ} (hD₀ : 0 < D₀) (hsq₀ : Squarefree D₀) (hD₀S : ∀ p ∈ S₀, ¬ p ∣ D₀)
    (hL₀ : L.Lstar (σ * D₀) ≠ 0) (hWN : WNAt E σ S₀ D₀) :
    ∃ P : ZInQ.Manuscript.RC.Even.EvenPhaseData E L σ S₀ D₀,
      P.retained = {D | S0Filter S₀ D₀ D} ∧ P.z = phase P.N P.η D₀ := by
  have hσD₀ := ZInQ.Manuscript.RC.Even.sigma_mul_ne_zero hσ hD₀
  have hA : AnalyticRank (qtwist E ((σ * D₀ : ℤ) : ℚ)) 0 :=
    (ZInQ.Manuscript.RC.GlueSweep.Even.lstar_ne_zero_iff_of_bcdtNB hH L hAM hσD₀
      (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_sigma_mul hσ (hD₀S 2 h2))).mp hL₀
  obtain ⟨N, hN, hNS, ψ, η, hψη, ⟨k, hψk⟩, g, hg, ha₀⟩ :=
    hWN hE hσ hS₀ h2 hcond hD₀ hsq₀ hD₀S hA
  -- the level is positive: a finite `S₀` cannot contain every prime
  have hN0 : N ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (S₀.sup id + 1)
    have hpS := hNS p hp (dvd_zero p)
    have := Finset.le_sup (f := id) hpS
    simp only [id] at this
    omega
  have : NeZero N := ⟨hN0⟩
  have hcont := ZInQ.Manuscript.RC.GlueSweep.Even.twistContinuation_of_bcdtNB hH E hAM
  have hF₀ := F_one_ne_zero_of_lstar L hσD₀ hL₀
  have hself := S0Filter.self h2 hD₀ hsq₀ hD₀S
  refine ⟨{ hS₀ := hS₀, hD₀S := hD₀S, N := N, hN := hN, hNS := hNS, ψ := ψ, η := η,
            hψη := hψη, g := g, hg := hg, ha₀ := ha₀,
            retained := {D | S0Filter S₀ D₀ D},
            retained_spec := fun D hD => S0Filter.spec hNS hD,
            filter_mem := fun D hD => hD,
            D₀_mem := hself,
            z := phase N η D₀,
            z_root := fun D hD => ?_,
            z_sq := fun D hD => ?_,
            rational := fun D hD => ?_ }, rfl, rfl⟩
  · obtain ⟨-, -, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact phase_root hN0 hN ψ η hσ hψη hψk hc₀ hc hcl
  · obtain ⟨-, -, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact phase_sq hN0 hN ψ η hσ hψη hc₀ hc hcl
  · obtain ⟨hD0, hsq, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact rational_of_ramseyNB hR hTw hW hE hcont hσ hF₀ hN ψ η hψη hg ha₀ hD₀ hsq₀ hc₀ hD0 hsq hc
      hcl

/-- **The phase record with the character orders, Waldspurger's input at the instance itself**
(PROVED; the proof of `EvenPlace.phaseData_with_order_of_prints`, with `WNAt E σ S₀ D₀` in place
of the print). -/
theorem phaseData_with_order_of_printsAtNB (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hTw : HalfIntegralTwist)
    (hH : HasseConvergence) {E : WeierstrassCurve ℚ} [hE : E.IsElliptic]
    (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E)
    (L : CentralNormalization E) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (S₀ : Finset ℕ) (hS₀ : ∀ p ∈ S₀, p.Prime) (h2 : 2 ∈ S₀)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt E N w → ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S₀)
    {D₀ : ℕ} (hD₀ : 0 < D₀) (hsq₀ : Squarefree D₀) (hD₀S : ∀ p ∈ S₀, ¬ p ∣ D₀)
    (hL₀ : L.Lstar (σ * D₀) ≠ 0) (hWN : WNAt E σ S₀ D₀) :
    ∃ P : EvenPhaseData E L σ S₀ D₀, PhaseOrigin P := by
  have hσD₀ := ZInQ.Manuscript.RC.Even.sigma_mul_ne_zero hσ hD₀
  have hA : AnalyticRank (qtwist E ((σ * D₀ : ℤ) : ℚ)) 0 :=
    (ZInQ.Manuscript.RC.GlueSweep.Even.lstar_ne_zero_iff_of_bcdtNB hH L hAM hσD₀
      (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_sigma_mul hσ (hD₀S 2 h2))).mp hL₀
  obtain ⟨N, hN, hNS, ψ, η, hψη, ⟨k, hψk⟩, g, hg, ha₀⟩ :=
    hWN hE hσ hS₀ h2 hcond hD₀ hsq₀ hD₀S hA
  -- the level is positive: a finite `S₀` cannot contain every prime
  have hN0 : N ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (S₀.sup id + 1)
    have hpS := hNS p hp (dvd_zero p)
    have := Finset.le_sup (f := id) hpS
    simp only [id] at this
    omega
  have : NeZero N := ⟨hN0⟩
  have hcont := ZInQ.Manuscript.RC.GlueSweep.Even.twistContinuation_of_bcdtNB hH E hAM
  have hF₀ := F_one_ne_zero_of_lstar L hσD₀ hL₀
  have hself := S0Filter.self h2 hD₀ hsq₀ hD₀S
  refine ⟨{ hS₀ := hS₀, hD₀S := hD₀S, N := N, hN := hN, hNS := hNS, ψ := ψ, η := η,
            hψη := hψη, g := g, hg := hg, ha₀ := ha₀,
            retained := {D | S0Filter S₀ D₀ D},
            retained_spec := fun D hD => S0Filter.spec hNS hD,
            filter_mem := fun D hD => hD,
            D₀_mem := hself,
            z := phase N η D₀,
            z_root := fun D hD => ?_,
            z_sq := fun D hD => ?_,
            rational := fun D hD => ?_ }, ⟨rfl, rfl, ⟨k, hψk⟩,
      ⟨k + 1, eta_pow_two_pow_eq_one hN ψ η hσ hψη hψk⟩⟩⟩
  · obtain ⟨-, -, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact phase_root hN0 hN ψ η hσ hψη hψk hc₀ hc hcl
  · obtain ⟨-, -, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact phase_sq hN0 hN ψ η hσ hψη hc₀ hc hcl
  · obtain ⟨hD0, hsq, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact rational_of_ramseyNB hR hTw hW hE hcont hσ hF₀ hN ψ η hψη hg ha₀ hD₀ hsq₀ hc₀ hD0 hsq hc
      hcl

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
