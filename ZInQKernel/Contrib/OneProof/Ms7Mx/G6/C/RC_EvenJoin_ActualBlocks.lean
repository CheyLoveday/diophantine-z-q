import ZInQKernel.Contrib.OneProof.RC.EvenJoin.ActualBlocks
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_Joined
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_MovingCuspidal

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.ActualBlocks` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
set_option maxHeartbeats 800000
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs BlocksPerU EvenBudget EvenExpansion EvenMoving
open EvenUnary (evenUnaryStageLawNC sievedCharacter weightedTheta unaryFun_eq_weightedThetaNC)
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm UpperHalfPlane Filter
open ThetaCoeff Wiring AppE
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open scoped MatrixGroups Topology
private theorem weightTwoBlock_cuspidal {m : ℕ} {ξ : (ZMod m)ˣ →* ℂˣ} {a : ℕ → ℂ}
    {f : WeightTwo m}
    (hfour : 4 ∣ m)
    (h : HasThreeHalvesExpansion (RingHom.id ℂ) m ξ a)
    (hzero : ∃ g, Series a g ∧ ∀ γ : SL(2, ℤ), IsZeroAtImInfty (cuspNorm (3 / 2) g γ))
    (hq : ∀ n, (qExpansion 1 f).coeff n = timesTheta a n) : f.IsCuspForm := by
  obtain ⟨g, hg, hs⟩ := h
  obtain ⟨g', hs', hz⟩ := hzero
  have he : g = g' := funext fun z => (hs' z).unique (by simpa only [RingHom.id_apply] using hs z) |>.symm
  obtain ⟨f', hf', _⟩ := theta_product_modular hfour ordinaryThetaLaw hg
  have hff : f = f' := ModularForm.qExpansion_injective one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map m) (PowerSeries.ext fun n => by
      rw [hq n]
      change _ = (qExpansion 1 (⇑f' : ℍ → ℂ)).coeff n
      rw [hf', qExpansion_theta_product (RingHom.id ℂ) hg.holo hs n, RingHom.id_apply])
  rw [hff]
  exact theta_product_cuspidal hf' ordinaryThetaLaw (he.symm ▸ hz)

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
private theorem unaryFun_zeroAtCuspsNC (hS : SupportSpec W) (i : Fin 2)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
    {j : ℕ} (hj : 0 < j) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (cuspNorm (3 / 2)
      (unaryFun (evenTypes W.S hS.1).Good P.phaseData.η i j) γ) := by
  let B := P.phaseData.N * conductor W.S
  let hN : P.phaseData.N ∣ B := dvd_mul_right _ _
  let h4 : 4 ∣ B := P.phaseData.hN.trans hN
  let v := sievedCharacter P.phaseData.η hN h4 i
  let _ : NeZero B := ⟨mul_ne_zero (even_level_ne_zeroNC P) (conductor_pos hS.1).ne'⟩
  have he : unaryFun (evenTypes W.S hS.1).Good P.phaseData.η i j =
      fun z : ℍ => (1 / 2 : ℂ) * weightedTheta v (2 * (j : ℂ) * (z : ℂ)) :=
    funext (unaryFun_eq_weightedThetaNC P hS i hodd hj)
  rw [he]
  change Tendsto _ atImInfty (nhds 0)
  have ht : Tendsto (cuspNorm (3 / 2)
      (fun z => weightedTheta v (2 * (j : ℂ) * (z : ℂ))) γ) atImInfty (nhds 0) :=
    weightedTheta_zeroAtCusps v hj γ
  rw [show cuspNorm (3 / 2) (fun z => (1 / 2 : ℂ) * weightedTheta v (2 * (j : ℂ) * (z : ℂ))) γ =
      (fun z => ‖(1 / 2 : ℂ)‖ * cuspNorm (3 / 2)
        (fun w => weightedTheta v (2 * (j : ℂ) * (w : ℂ))) γ z) from by
    funext z
    simp only [cuspNorm, norm_mul, mul_assoc]]
  simpa only [mul_zero] using ht.const_mul ‖(1 / 2 : ℂ)‖

/-- Return the actual moving and unary blocks with their intrinsic
nebentypus, cusp vanishing and every Fourier coefficient. -/
theorem actual_cuspidal_blocksNC (hS : SupportSpec W) (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1) :
    ∃ (χB : DirichletCharacter ℂ (movingLevelNC P U))
      (χJ : ∀ j : ↥(subscripts U), DirichletCharacter ℂ (maskedLevelNC P * j.val))
      (fB : WeightTwo (movingLevelNC P U))
      (fJ : ∀ j : ↥(subscripts U), WeightTwo (maskedLevelNC P * j.val)),
      IsMovingCharacterNC P U χB ∧ (∀ j, IsUnaryCharacterNC P i j.val (χJ j)) ∧
      fB ∈ modFormCharSpace 2 χB.toUnitHom ∧
      (∀ j, fJ j ∈ modFormCharSpace 2 (χJ j).toUnitHom) ∧
      fB.IsCuspForm ∧ (∀ j, (fJ j).IsCuspForm) ∧
      (∀ n, (qExpansion 1 fB).coeff n =
        timesTheta (TL (fun p => P.phaseData.η p) U.toList P.sievedCoeff) n) ∧
      (∀ j n, (qExpansion 1 (fJ j)).coeff n =
        timesTheta (unaryCoeff (evenTypes W.S hS.1).Good (fun p => P.phaseData.η p) i j.val) n) ∧
      assembleFormNC P U fB fJ = joinedFormNC hS i U hU hodd := by
  have hmov := evenMovingSieveNC P hS U hU
  have hun (j : ℕ) (hj : j ∈ subscripts U) : EvenUnaryStageLawNC P hS i j :=
    evenUnaryStageLawNC P hS i (Nat.pos_of_ne_zero
      ((mem_subscripts (fun p hp => (hU p hp).1) j).mp hj).1.ne_zero)
  obtain ⟨χB, χJ, fB, fJ, f, hf, hχB, hχJ, hmB, hmJ, _, hqB, hqJ, hq⟩ :=
    evenWeightTwoNC hS i U hU hmov hodd hun
  refine ⟨χB, χJ, fB, fJ, hχB, hχJ, hmB, hmJ, ?_, ?_, hqB, hqJ, ?_⟩
  · obtain ⟨_, _, h⟩ := hmov
    exact weightTwoBlock_cuspidal ((evenMaskedNC P hS).1.trans (dvd_mul_right _ _))
      h (exists_cuspidal_moving_seriesNC P hS U hU) hqB
  · intro j
    have hj : 0 < j.val := Nat.pos_of_ne_zero
      ((mem_subscripts (fun p hp => (hU p hp).1) j.val).mp j.property).1.ne_zero
    let _ : NeZero P.phaseData.N := ⟨even_level_ne_zeroNC P⟩
    obtain ⟨ξ, _, hx⟩ := hun j.val j.property hodd
    have hs := unary_hasSum (evenTypes W.S hS.1).Good P.phaseData.η i hj
    exact weightTwoBlock_cuspidal
      (a := unaryCoeff (evenTypes W.S hS.1).Good (fun p => P.phaseData.η p) i j.val)
      ((evenMaskedNC P hS).1.trans (dvd_mul_right _ _)) ⟨_, hx, hs⟩ ⟨_, fun z => by simpa only [RingHom.id_apply] using hs z,
        unaryFun_zeroAtCuspsNC hS i hodd hj⟩ (hqJ j)
  · rw [← hf]
    exact ModularForm.qExpansion_injective one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _) (PowerSeries.ext fun n => by
        rw [hq n, joinedForm_coeffNC hS i U hU hodd n])

end ZInQ.Manuscript.RC.EvenJoin
