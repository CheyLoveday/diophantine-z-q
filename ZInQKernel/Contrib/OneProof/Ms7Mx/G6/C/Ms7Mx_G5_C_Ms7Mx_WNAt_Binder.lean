import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_WNAt_Binder
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_CompanionUnit_Provider
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_WNAt_Binder` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC ZInQ.Manuscript.RC.PrintsAnalytic
  UpperHalfPlane
open ZInQ.Manuscript.RC.AppE
open ZInQ.Manuscript.RC.Even (S0Filter S0Filter.spec S0Filter.self CentralNormalizationNC
  EvenPhaseDataNC)
open ZInQ.Manuscript.RC.EvenPlace (PhaseOriginNC)
/-- **`EvenPhaseDataNC` from the prints, Waldspurger's input at the instance itself** (PROVED; the
proof of `AppE.evenPhaseData_of_prints`, with `WNAt E σ S₀ D₀` in place of the print). -/
theorem evenPhaseData_of_printsAtNBNC (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hTw : HalfIntegralTwist)
    (hH : HasseConvergence) {E : WeierstrassCurve ℚ} [hE : E.IsElliptic]
    (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel E)
    (L : ZInQ.Manuscript.RC.Even.CentralNormalizationNC E) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (S₀ : Finset ℕ) (hS₀ : ∀ p ∈ S₀, p.Prime) (h2 : 2 ∈ S₀)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt E N w → ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S₀)
    {D₀ : ℕ} (hD₀ : 0 < D₀) (hsq₀ : Squarefree D₀) (hD₀S : ∀ p ∈ S₀, ¬ p ∣ D₀)
    (hL₀ : L.Lstar (σ * D₀) ≠ 0) (hWN : WNAt E σ S₀ D₀) :
    ∃ P : ZInQ.Manuscript.RC.Even.EvenPhaseDataNC E L σ S₀ D₀,
      P.retained = {D | S0Filter S₀ D₀ D} ∧ P.z = phase P.N P.η D₀ := by
  have hσD₀ := ZInQ.Manuscript.RC.Even.sigma_mul_ne_zero hσ hD₀
  have hA : AnalyticRank (qtwist E ((σ * D₀ : ℤ) : ℚ)) 0 :=
    (ZInQ.Manuscript.RC.GlueSweep.Even.lstar_ne_zero_iff_of_bcdtNBNC hH L hAM hTM hσD₀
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
  have hF₀ := F_one_ne_zero_of_lstarNC L hσD₀
    (hTM _ (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_sigma_mul hσ (hD₀S 2 h2))) hL₀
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
theorem phaseData_with_order_of_printsAtNBNC (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hTw : HalfIntegralTwist)
    (hH : HasseConvergence) {E : WeierstrassCurve ℚ} [hE : E.IsElliptic]
    (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel E)
    (L : CentralNormalizationNC E) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (S₀ : Finset ℕ) (hS₀ : ∀ p ∈ S₀, p.Prime) (h2 : 2 ∈ S₀)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt E N w → ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S₀)
    {D₀ : ℕ} (hD₀ : 0 < D₀) (hsq₀ : Squarefree D₀) (hD₀S : ∀ p ∈ S₀, ¬ p ∣ D₀)
    (hL₀ : L.Lstar (σ * D₀) ≠ 0) (hWN : WNAt E σ S₀ D₀) :
    ∃ P : EvenPhaseDataNC E L σ S₀ D₀, PhaseOriginNC P := by
  have hσD₀ := ZInQ.Manuscript.RC.Even.sigma_mul_ne_zero hσ hD₀
  have hA : AnalyticRank (qtwist E ((σ * D₀ : ℤ) : ℚ)) 0 :=
    (ZInQ.Manuscript.RC.GlueSweep.Even.lstar_ne_zero_iff_of_bcdtNBNC hH L hAM hTM hσD₀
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
  have hF₀ := F_one_ne_zero_of_lstarNC L hσD₀
    (hTM _ (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_sigma_mul hσ (hD₀S 2 h2))) hL₀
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
