import ZInQKernel.Contrib.OneProof.RC.EvenJoin.MovingCuspidal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenMoving_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.MovingCuspidal` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
set_option maxHeartbeats 800000
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs BlocksPerU EvenBudget EvenExpansion EvenMoving Wiring
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup UpperHalfPlane Filter
open AppE HalfIntegral ModularForm PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open scoped MatrixGroups BigOperators Topology
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
/-- The actual coefficients of the moving block admit a cuspidal
half-integral witness. No transformation at a new level is used here;
that is supplied independently by the proved moving law. -/
theorem exists_cuspidal_moving_seriesNC (P : EvenSourceNC W L τ) (hS : SupportSpec W)
    (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p) :
    ∃ g, Series (TL (fun p => P.phaseData.η p) U.toList P.sievedCoeff) g ∧
      ∀ γ : SL(2, ℤ), IsZeroAtImInfty (cuspNorm (3 / 2) g γ) := by
  have aux (J : List ℕ) (hJ : ∀ p ∈ J, p.Prime) :
      ∃ g, Series (TL (fun p => P.phaseData.η p) J P.sievedCoeff) g ∧
        ∀ γ : SL(2, ℤ), IsZeroAtImInfty (cuspNorm (3 / 2) g γ) := by
    induction J with
    | nil =>
      obtain ⟨_, _, g, hg, hq⟩ := evenMaskedNC P hS
      have hseries := hasSum_qExpansion one_pos (hiwForm_periodic_comp hg) (hiwForm_mdiff hg)
        (hiwForm_isZeroAtImInfty hg).boundedAtFilter
      refine ⟨g, ?_, fun γ => ?_⟩
      · intro z
        simpa only [TL_nil, ← hq, hiwCoeff, smul_eq_mul] using hseries z
      · change Tendsto (cuspNorm (3 / 2) g γ) atImInfty (nhds 0)
        convert hg.2.2 γ using 1
        funext z
        norm_num [cuspNorm, ModularGroup.denom_apply]
    | cons p J ih =>
      let _ : NeZero p := ⟨(hJ p (by simp)).ne_zero⟩
      obtain ⟨g, hq, hg⟩ := ih (fun q hq => hJ q (List.mem_cons_of_mem _ hq))
      rw [TL_cons]
      exact ⟨movingOp p (P.phaseData.η p) g, movingOp_series p _ hq,
        movingOp_zeroAtCusps _ _ hg⟩
  exact aux U.toList (fun p hp => (hU p (Finset.mem_toList.mp hp)).1)

end ZInQ.Manuscript.RC.EvenJoin
