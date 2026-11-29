import ZInQKernel.Contrib.OneProof.HRankV1.Skeleton
import ZInQKernel.Contrib.OneProof.HRankV1.NewformOfBCDT
import ZInQKernel.Contrib.OneProof.HRankV1.CarayolAbstract
import ZInQKernel.Contrib.OneProof.HRankV1.Curve
import ZInQKernel.Contrib.OneProof.HRankV1.LFunctionEuler
import ZInQKernel.Contrib.OneProof.HRankV1.LocAlg
import ZInQKernel.Contrib.OneProof.HRankV1.LocalInertia
import ZInQKernel.Contrib.OneProof.HRankV1.Frobenius
import ZInQKernel.Contrib.OneProof.HRankV1.TateRep
import ZInQKernel.Contrib.OneProof.HRankV1.TraceConj
import ZInQKernel.Contrib.OneProof.HRankV1.Coef
import ZInQKernel.Contrib.OneProof.HRankV1.LocalMult
import ZInQKernel.Contrib.OneProof.SilvermanPointHyp

set_option autoImplicit false

/-!
# hRank V1, Phase 1: the assembly

* `hRankV1Target_of_rows`: `HRankV1Target` (a point of infinite order on `E_l` from analytic
  rank one, for `l > 0` squarefree with `l ≡ 11 (mod 12)`) from the print rows R1 (Gross–Zagier
  (7.3)), R2–R5, R6S′ and R6a and the two live rows, Theorem A of Breuil–Conrad–Diamond–Taylor
  (`HRankTwist.BCDT.BCDTThmAPrinted`) and `carayolThmAFrob`. It is the skeleton
  `hRankV1Target_of_interfaces` with every package statement replaced by its proof.
* `poleCompleteness_of_rows`: the pole construction from the same rows and the two remaining
  inputs of the frozen target (Theorem 5.3 and the Cassels–Tate pairing), through
  `PoleRC.poleRCPointHyp_of_hRankV1Target` and `SilvermanRank.poleCompleteness_of_pointHyp`.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

open ZInQ.Manuscript.PoleS12.HRankTwist.Local

/-- **`HRankV1Target` from the rows.** The skeleton, with the package statements discharged by
their proofs: P-E (`curve_facts`, `g1LocalGood_holds`, `lFunctionEulerQ_holds`), P-Gal
(`tateRepExists_holds`, `frobeniusExists_holds`, `localFrobeniusExists_holds`,
`localInertiaMaps_holds`, `serreToTate_holds`), P-Tr (`goodTraceOfSerre_holds`), P-BN
(`traceConjOfIrreducible_holds`), P-Loc (`condConjInvariant_holds`, `unramifiedCondZero_holds`,
`localTrivialCondZero_holds`, `cyclotomicLocal_holds`, `finiteUnipotentTrivial_holds`,
`localMult_holds`), P-Coef (`coefOfPrimeAgreement_holds`) and P-Asm (`newformOfBCDT_holds`,
`carayolAbstract_holds`). -/
theorem hRankV1Target_of_rows
    (bcdtThmAPrinted : HRankTwist.BCDT.BCDTThmAPrinted)
    (gzThm73NonTorsionAtLevel : HRankTwist.GZThm73NonTorsionAtLevel)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) : HRankV1Target :=
  hRankV1Target_of_interfaces gzThm73NonTorsionAtLevel ddtProp212a serre1972Sec56a ddtThm31ae
    alThm3 serre1972Sec41Rem2Trace tate1974Thm2 (newformOfBCDT_holds bcdtThmAPrinted)
    (carayolAbstract_holds carayolThmAFrob) curve_facts g1LocalGood_holds tateRepExists_holds
    frobeniusExists_holds localFrobeniusExists_holds localInertiaMaps_holds serreToTate_holds
    goodTraceOfSerre_holds traceConjOfIrreducible_holds condConjInvariant_holds
    unramifiedCondZero_holds localTrivialCondZero_holds cyclotomicLocal_holds
    finiteUnipotentTrivial_holds localMult_holds
    (coefOfPrimeAgreement_holds lFunctionEulerQ_holds)

/-- **The pole construction from the rows.** `PoleCompleteness` from Theorem A of
Breuil–Conrad–Diamond–Taylor, R1–R5, R6S′, R6a, `carayolThmAFrob`, Theorem 5.3
(`RestrictedConverseGenuine`) and the Cassels–Tate pairing (`CasselsTatePairingCurves`):
`hRankV1Target_of_rows` gives the point of infinite order on each `E_l`, which is what the
consumer reads (`PoleRC.poleRCPointHyp_of_hRankV1Target`,
`SilvermanRank.poleCompleteness_of_pointHyp`). -/
theorem poleCompleteness_of_rows
    (bcdtThmAPrinted : HRankTwist.BCDT.BCDTThmAPrinted)
    (gzThm73NonTorsionAtLevel : HRankTwist.GZThm73NonTorsionAtLevel)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob)
    (hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine)
    (hCT : ZInQ.Manuscript.PoleS12.CasselsTatePairingCurves) :
    ZInQ.Manuscript.PoleCompleteness :=
  ZInQ.Manuscript.PoleS12.SilvermanRank.poleCompleteness_of_pointHyp hRC hCT
    (ZInQ.Manuscript.PoleRC.poleRCPointHyp_of_hRankV1Target
      (hRankV1Target_of_rows bcdtThmAPrinted gzThm73NonTorsionAtLevel ddtProp212a
        serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
        carayolThmAFrob))

end ZInQ.Manuscript.PoleS12.HRankV1
