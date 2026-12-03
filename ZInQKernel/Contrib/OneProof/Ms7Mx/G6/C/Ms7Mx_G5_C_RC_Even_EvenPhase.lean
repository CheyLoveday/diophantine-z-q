import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenPhase
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_Pre
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2ThetaRows_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEKatoRouteATwist
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2AppFLocal_Route
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_W7Constituents
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenPhase` (generated): its declarations over the central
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
namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.PrintsAnalytic
/-- **(E.11)** (tex 8136–8142; PROVED from `E10_of_waldspurgerCor2NC` and `E11_of_E10`): with the
normalization `a(D₀) = 1` (that is, `a(D) := a_g(D)/a_g(D₀)`), every retained `D` (in particular
every `D` of the `S₀` filter, `filter_mem`) has `a(D) = z_D r_D` with `r_D ∈ ℚ` and
`r_D² = L_*(σD)/L_*(σD₀)`. -/
theorem EvenPhaseDataNC.E11NB (hW : WaldspurgerCor2) {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    {L : CentralNormalizationNC E} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {S₀ : Finset ℕ} {D₀ : ℕ}
    (P : EvenPhaseDataNC E L σ S₀ D₀) (hL₀ : L.Lstar (σ * D₀) ≠ 0)
    (hcont : ∀ h : ℤ, h ≠ 0 → Odd h → ∃ F, IsLContinuation (qtwist E h) F)
    (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel E) :
    ∀ D ∈ P.retained, ∃ r : ℚ, hiwCoeff P.g D / hiwCoeff P.g D₀ = P.z D * (r : ℂ) ∧
      r ^ 2 = L.Lstar (σ * D) / L.Lstar (σ * D₀) := by
  intro D hD
  obtain ⟨r, hr⟩ := P.rational D hD
  refine ⟨r, hr, ?_⟩
  obtain ⟨hD0, hsq, hc, hcl⟩ := P.retained_spec D hD
  obtain ⟨hD₀0, hsq₀, hc₀, -⟩ := P.retained_spec D₀ P.D₀_mem
  obtain ⟨F, hF⟩ := hcont _ (sigma_mul_ne_zero hσ hD0)
    (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_sigma_mul_of_coprime hσ P.hN hc)
  obtain ⟨F₀, hF₀⟩ := hcont _ (sigma_mul_ne_zero hσ hD₀0)
    (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_sigma_mul_of_coprime hσ P.hN hc₀)
  -- (E.10), with `ψ(D)ψ(D₀)⁻¹ = z_D²` and `a(D) = z_D r_D`
  have h10 := E10_of_waldspurgerCor2NC hW hE L hTM P.hN P.ψ P.η hσ P.hψη P.hg hD₀0 hD0 hsq₀ hsq hc₀ hc
    hcl hF₀ hF P.ha₀ hL₀
  rw [hr, ← P.z_sq D hD, mul_pow] at h10
  -- `z_D` is a root of unity, so nonzero
  have hz : P.z D ≠ 0 := by
    obtain ⟨k, hk⟩ := P.z_root D hD
    rintro h0
    rw [h0, zero_pow (pow_ne_zero k two_ne_zero)] at hk
    exact zero_ne_one hk
  have h' : (r : ℂ) ^ 2 = (((L.Lstar (σ * D) / L.Lstar (σ * D₀) : ℚ) : ℝ) : ℂ) :=
    mul_left_cancel₀ (pow_ne_zero 2 hz) h10
  exact_mod_cast h'

/-- **The finite attained minimum of `v₂ a(D) − ω(D)` on a set of retained indices**
(tex 7807–7810, 8193–8199; PROVED from (E.11) and (E.9) via `even_phase_minimum`): for any set
`𝒟` of retained indices containing `D₀`, among the `D ∈ 𝒟` with nonzero coefficient the values
`v₂ r_D − ω(D)` (`v₂ a(D) = v₂ r_D`, since `z_D` is a root of unity) have a least element.
(E.9) is only needed at the retained `σD`, which are odd (`D` is prime to `N`, `2 ∣ N`) and
squarefree, so `EvenLowerBoundNC` applies to `L_*` restricted to them. -/
theorem EvenPhaseDataNC.minimum_onNB (hW : WaldspurgerCor2) {E : WeierstrassCurve ℚ}
    (hE : E.IsElliptic) {L : CentralNormalizationNC E} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {S₀ : Finset ℕ} {D₀ : ℕ} (P : EvenPhaseDataNC E L σ S₀ D₀) (hL₀ : L.Lstar (σ * D₀) ≠ 0)
    (hcont : ∀ h : ℤ, h ≠ 0 → Odd h → ∃ F, IsLContinuation (qtwist E h) F)
    (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel E) (h9 : EvenLowerBoundNC E L) (𝒟 : Set ℕ) (h𝒟 : 𝒟 ⊆ P.retained) (hD₀𝒟 : D₀ ∈ 𝒟) :
    ∃ r : ℕ → ℚ, (∀ D ∈ P.retained, hiwCoeff P.g D / hiwCoeff P.g D₀ = P.z D * (r D : ℂ) ∧
        r D ^ 2 = L.Lstar (σ * D) / L.Lstar (σ * D₀)) ∧
      ∃ δ : ℤ, (∃ D ∈ 𝒟, r D ≠ 0 ∧ padicValRat 2 (r D) - omegaN D = δ) ∧
        ∀ D ∈ 𝒟, r D ≠ 0 → δ ≤ padicValRat 2 (r D) - omegaN D := by
  classical
  -- the rational parts `r_D` of (E.11), extended by `0` outside the retained set
  have hE11 := P.E11NB hW hE hσ hL₀ hcont hTM
  have hex : ∀ D : ℕ, ∃ q : ℚ, D ∈ P.retained →
      (hiwCoeff P.g D / hiwCoeff P.g D₀ = P.z D * (q : ℂ) ∧
        q ^ 2 = L.Lstar (σ * D) / L.Lstar (σ * D₀)) := by
    intro D
    by_cases hD : D ∈ P.retained
    · obtain ⟨q, hq⟩ := hE11 D hD
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose r hr using hex
  refine ⟨r, hr, ?_⟩
  obtain ⟨C, hC⟩ := h9
  -- `L_*` restricted to the retained values `σD` (zero elsewhere): (E.9) is only needed there
  set Lstar' : ℤ → ℚ := fun h =>
    if ∃ D ∈ P.retained, h = σ * (D : ℤ) then L.Lstar h else 0 with hLdef
  have hL' : ∀ D ∈ P.retained, Lstar' (σ * D) = L.Lstar (σ * D) := fun D hD =>
    ite_eq_left ⟨D, hD, rfl⟩
  refine even_phase_minimum Lstar' (shaLen E) σ hσ 𝒟 hD₀𝒟 ?_ r ?_ 0 C ?_
  · rw [hL' D₀ P.D₀_mem]
    exact hL₀
  · intro D hD
    rw [hL' D (h𝒟 hD), hL' D₀ P.D₀_mem]
    exact (hr D (h𝒟 hD)).2
  · -- (E.9) at a retained `σD`: it is odd and squarefree
    intro h hh
    have hex : ∃ D ∈ P.retained, h = σ * (D : ℤ) := by
      by_contra hne
      exact hh (ite_eq_right hne)
    obtain ⟨D, hD, rfl⟩ := hex
    rw [hL' D hD] at hh ⊢
    obtain ⟨hD0, hsq, hc, -⟩ := P.retained_spec D hD
    have h2N : 2 ∣ P.N := dvd_trans (by norm_num) P.hN
    have hDodd : Odd D := by
      rcases Nat.even_or_odd D with he | ho
      · exfalso
        have h21 : 2 ∣ Nat.gcd D P.N := Nat.dvd_gcd (even_iff_two_dvd.mp he) h2N
        rw [Nat.Coprime.gcd_eq_one hc] at h21
        omega
      · exact ho
    have hodd : Odd (σ * (D : ℤ)) := by
      obtain ⟨k, hk⟩ := hDodd
      rcases hσ with rfl | rfl
      · exact ⟨k, by rw [hk]; push_cast; ring⟩
      · exact ⟨-k - 1, by rw [hk]; push_cast; ring⟩
    have hsqz : Squarefree (σ * (D : ℤ)) := by
      rw [← Int.squarefree_natAbs]
      rcases hσ with rfl | rfl <;> simpa using hsq
    have h9D := hC (σ * D) hodd hsqz hh
    rw [sub_zero]
    exact h9D

/-- **The minimum on the `S₀` filter after the extra coprimality sieve `B`** (tex 7796–7797,
7807–7810, 7818–7819, 8148–8155, 8193–8199; PROVED, `minimum_on` with `𝒟` the `D` of the `S₀`
filter prime to `B`, a set of retained indices by `filter_mem`): "Only now impose the extra finite
coprimality sieve `B`. The zero-or-retain Fourier sieve ... keeps every coefficient whose index is
prime to `B` ... In particular it keeps `a(D₀) = 1`" (tex 8148–8152). For a finite set `B` prime
to `D₀`, the values `v₂ r_D − ω(D)` at the `D` of the original `S₀` filter prime to `B` (the
retained indices of the text) with nonzero coefficient have a least element. The index set is the
text's, whatever superset of the filter `retained` is; `B = ∅` gives the minimum on the whole
`S₀` filter. -/
theorem EvenPhaseDataNC.minimum_sievedNB (hW : WaldspurgerCor2) {E : WeierstrassCurve ℚ}
    (hE : E.IsElliptic) {L : CentralNormalizationNC E} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {S₀ : Finset ℕ} {D₀ : ℕ} (P : EvenPhaseDataNC E L σ S₀ D₀) (hL₀ : L.Lstar (σ * D₀) ≠ 0)
    (hcont : ∀ h : ℤ, h ≠ 0 → Odd h → ∃ F, IsLContinuation (qtwist E h) F)
    (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel E) (h9 : EvenLowerBoundNC E L) (B : Finset ℕ) (hB : ∀ p ∈ B, ¬ p ∣ D₀) :
    ∃ r : ℕ → ℚ, (∀ D ∈ P.retained, hiwCoeff P.g D / hiwCoeff P.g D₀ = P.z D * (r D : ℂ) ∧
        r D ^ 2 = L.Lstar (σ * D) / L.Lstar (σ * D₀)) ∧
      ∃ δ : ℤ, (∃ D, S0Filter S₀ D₀ D ∧ (∀ p ∈ B, ¬ p ∣ D) ∧ r D ≠ 0 ∧
          padicValRat 2 (r D) - omegaN D = δ) ∧
        ∀ D, S0Filter S₀ D₀ D → (∀ p ∈ B, ¬ p ∣ D) → r D ≠ 0 →
          δ ≤ padicValRat 2 (r D) - omegaN D := by
  obtain ⟨r, hr, δ, ⟨D, hD, hrD, hδ⟩, hmin⟩ := P.minimum_onNB hW hE hσ hL₀ hcont hTM h9
    {D | S0Filter S₀ D₀ D ∧ ∀ p ∈ B, ¬ p ∣ D} (fun D h => P.filter_mem D h.1)
    ⟨P.D₀_filter, hB⟩
  exact ⟨r, hr, δ, ⟨D, hD.1, hD.2, hrD, hδ⟩, fun D hD hDB hrD => hmin D ⟨hD, hDB⟩ hrD⟩

end ZInQ.Manuscript.RC.Even
