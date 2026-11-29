import ZInQKernel.Contrib.OneProof.CasselsIV.Glue
import ZInQKernel.Contrib.OneProof.SilvermanPointHyp
import ZInQKernel.Contrib.OneProof.HRankV1.Assembly

set_option autoImplicit false

/-!
# The pole construction from the rank rows and Cassels (1962), Theorem 1.1

`CasselsIV/Glue.lean` derives the form printed by Poonen–Stoll (`CasselsTatePairingCurvesPS`) from
Cassels's Theorem 1.1 (`SelmerTwoPower.CasselsIVThm11Elliptic`, `CasselsIV/Row.lean`) and feeds it
to the rank-one consumer. This file feeds it instead to the pole construction from a point of
infinite order (`SilvermanPointHyp.lean`) and to the assembly of the rank rows
(`HRankV1/Assembly.lean`):

* `SilvermanRank.poleCompleteness_of_pointHyp_casselsIV`: the proof of
  `SilvermanRank.poleCompleteness_of_pointHyp`, with Lemma 5.4 at the curves `E_ℓ` obtained from
  Cassels's Theorem 1.1 (`lemma54At_of_casselsTatePairingPS` after
  `casselsTatePairingCurvesPS_of_casselsIV`) in place of `lemma54At_of_casselsTatePairing`;
* `HRankV1.poleCompleteness_of_rows_casselsIV`: `HRankV1.poleCompleteness_of_rows` with its
  Cassels–Tate input `CasselsTatePairingCurves` replaced by `CasselsIVThm11Elliptic`.

No statement is changed.
-/

namespace ZInQ.Manuscript.PoleS12.SilvermanRank

-- copied from ZInQKernel/Contrib/OneProof/SilvermanPointHyp.lean:27
-- (adapted: the Cassels–Tate input is `CasselsIVThm11Elliptic`, read through
-- `casselsTatePairingCurvesPS_of_casselsIV` and `lemma54At_of_casselsTatePairingPS`)
/-- The pole construction of `poleCompleteness_of_pointHyp`, with the Cassels–Tate input given by
Cassels (1962), Theorem 1.1, for every elliptic curve over `ℚ` (`CasselsIVThm11Elliptic`).
Theorem 5.3 and the point of infinite order are unchanged. -/
theorem poleCompleteness_of_pointHyp_casselsIV
    (hRC : SelmerTwoPower.RestrictedConverseGenuine)
    (hCT : SelmerTwoPower.CasselsIVThm11Elliptic)
    (hRank : PoleRC.PoleRCPointHyp) : PoleCompleteness :=
  PoleRC.poleCompleteness_of_crm
    (PoleRC.crm_of_restrictedConverse_proved_pt SelmerTwoPower.SelmerCorankOne hRC
      (lemma54At_of_casselsTatePairingPS (casselsTatePairingCurvesPS_of_casselsIV hCT)) hRank)
    simultaneousConstruction

end ZInQ.Manuscript.PoleS12.SilvermanRank

namespace ZInQ.Manuscript.PoleS12.HRankV1

open ZInQ.Manuscript.PoleS12.HRankTwist.Local

-- copied from ZInQKernel/Contrib/OneProof/HRankV1/Assembly.lean:64
-- (adapted: `hCT : CasselsIVThm11Elliptic`, consumed by
-- `SilvermanRank.poleCompleteness_of_pointHyp_casselsIV`)
/-- **The pole construction from the rank rows and Cassels's Theorem 1.1.** `PoleCompleteness`
from Theorem A of Breuil–Conrad–Diamond–Taylor, R1–R5, R6S′, R6a, `carayolThmAFrob`, Theorem 5.3
(`RestrictedConverseGenuine`) and Cassels (1962), Theorem 1.1, for every elliptic curve over `ℚ`
(`CasselsIVThm11Elliptic`): `hRankV1Target_of_rows` gives the point of infinite order on each
`E_l`, and `SilvermanRank.poleCompleteness_of_pointHyp_casselsIV` reads it. -/
theorem poleCompleteness_of_rows_casselsIV
    (bcdtThmAPrinted : HRankTwist.BCDT.BCDTThmAPrinted)
    (gzThm73NonTorsionAtLevel : HRankTwist.GZThm73NonTorsionAtLevel)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob)
    (hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine)
    (hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic) :
    ZInQ.Manuscript.PoleCompleteness :=
  ZInQ.Manuscript.PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_casselsIV hRC hCT
    (ZInQ.Manuscript.PoleRC.poleRCPointHyp_of_hRankV1Target
      (hRankV1Target_of_rows bcdtThmAPrinted gzThm73NonTorsionAtLevel ddtProp212a
        serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
        carayolThmAFrob))

end ZInQ.Manuscript.PoleS12.HRankV1
