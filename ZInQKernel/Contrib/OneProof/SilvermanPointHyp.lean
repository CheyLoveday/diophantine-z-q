import ZInQKernel.Contrib.OneProof.SilvermanRankOne
import ZInQKernel.Contrib.OneProof.PoleRCPointHyp

set_option autoImplicit false

/-!
# The pole construction from a point of infinite order on each `E_ℓ`

`poleCompleteness_of_rankOne` (`SilvermanRankOne.lean`) reads its rank-one input
`PoleRC.KolyvaginRankOne` only through `PoleRC.crm_of_restrictedConverse_proved`, which uses it only
to get a point of infinite order on `E_ℓ(ℚ)` at the curves of Theorem 5.3. This file gives the same
pole construction from that weaker input, `PoleRC.PoleRCPointHyp` (`PoleRCPointHyp.lean`):

* `poleCompleteness_of_pointHyp`: the proof of `poleCompleteness_of_rankOne`, with
  `PoleRC.crm_of_restrictedConverse_proved_pt` in place of
  `PoleRC.crm_of_restrictedConverse_proved`;
* `poleCompleteness_of_rankOne_of_pointHyp`: the statement of `poleCompleteness_of_rankOne`, from
  `poleCompleteness_of_pointHyp` and the weakening `PoleRC.poleRCPointHyp_of_kolyvaginRankOne`.
-/

namespace ZInQ.Manuscript.PoleS12.SilvermanRank

-- copied from ZInQKernel/Contrib/OneProof/SilvermanRankOne.lean:59
/-- The pole construction of `poleCompleteness_of_rankOne`, with a point of infinite order on each
`E_ℓ` (`PoleRC.PoleRCPointHyp`) in place of its rank-one input. Theorem 5.3 and the Cassels–Tate
pairing are unchanged. -/
theorem poleCompleteness_of_pointHyp
    (hRC : SelmerTwoPower.RestrictedConverseGenuine) (hCT : CasselsTatePairingCurves)
    (hRank : PoleRC.PoleRCPointHyp) : PoleCompleteness :=
  PoleRC.poleCompleteness_of_crm
    (PoleRC.crm_of_restrictedConverse_proved_pt SelmerTwoPower.SelmerCorankOne hRC
      (lemma54At_of_casselsTatePairing hCT) hRank)
    simultaneousConstruction

/-- The statement of `poleCompleteness_of_rankOne`, from `poleCompleteness_of_pointHyp` and the
weakening `PoleRC.poleRCPointHyp_of_kolyvaginRankOne`. -/
theorem poleCompleteness_of_rankOne_of_pointHyp
    (hRC : SelmerTwoPower.RestrictedConverseGenuine) (hCT : CasselsTatePairingCurves)
    (hRank : PoleRC.KolyvaginRankOne) : PoleCompleteness :=
  poleCompleteness_of_pointHyp hRC hCT (PoleRC.poleRCPointHyp_of_kolyvaginRankOne hRank)

end ZInQ.Manuscript.PoleS12.SilvermanRank
