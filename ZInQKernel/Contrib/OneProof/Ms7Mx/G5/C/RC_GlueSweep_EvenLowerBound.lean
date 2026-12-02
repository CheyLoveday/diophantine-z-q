import ZInQKernel.Contrib.OneProof.RC.GlueSweep.EvenLowerBound
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaForward
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.GlueSweep.EvenLowerBound`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GlueSweep.Even

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
/-- **Every twist `L(E^{(h)}, s)`, `h ≠ 0`, has an entire continuation** (PROVED, from the shared
printed leaf `PoleS12.BCDTThmA` (the blueprint's `Prints.bcdt`) and lane RC8's GLUE
`HasseConvergence`). This is exactly lane RC11's hypothesis `hcont` (tex 1779; used at tex
7782–7785 and 8136–8142). The twist is elliptic by lane RC8's `qtwist_isElliptic`, modular by
BCDT, and `exists_isLContinuation_of_isModular` applies. -/
theorem twistContinuation_of_bcdtNB (hH : PrintsAnalytic.HasseConvergence)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) :
    ∀ h : ℤ, h ≠ 0 → Odd h → ∃ F : ℂ → ℂ, IsLContinuation (qtwist E (h : ℚ)) F := by
  intro h hh hho
  have hd : (h : ℚ) ≠ 0 := by exact_mod_cast hh
  have hE' : (qtwist E (h : ℚ)).IsElliptic := PrintsAnalytic.qtwist_isElliptic hd
  exact exists_isLContinuation_of_isModular hH hE' (hAM h hh hho)

/-- **The forward rank-zero theorem for the twists, from the shared prints** (PROVED; discharges
lane RC11's hypothesis `ForwardRankZeroOdd E`, `lem:forward-rank`, tex 1086–1108, used at tex
7777–7786). For elliptic `E` and `h ≠ 0`: `E^{(h)}` is elliptic (lane RC8's `qtwist_isElliptic`)
and modular (`Prints.bcdt`); `ord_{s=1} L(E^{(h)}, s) = 0` gives rank zero and finite `Ш`
(Kolyvagin's Theorem 1 at `r = 0`, `Prints.kolyvagin`), and the Kummer sequence in rank zero
(`CloudB3RC53.KummerCorankZero.kummerCorankZero_proof`, PROVED) gives
`corank_{ℤ₂} Sel_{2^∞}(E^{(h)}/ℚ) = 0`; for one curve this is lane RC22's
`Ana.forwardRank_zero_of_printsNB`, applied here to `E^{(h)}`. This is the manuscript's own proof of
the lemma ("Modularity follows from BCDT. Apply Kolyvagin's Theorem 1 … The ordinary Kummer
sequence gives the corank assertion", tex 1092–1103). -/
theorem forwardRankZero_of_printsNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) :
    ZInQ.Manuscript.RC.Even.ForwardRankZeroOdd E := by
  intro h hh hho hL
  have hd : (h : ℚ) ≠ 0 := by exact_mod_cast hh
  exact ZInQ.Manuscript.RC.GlueSweep.Ana.forwardRank_zero_of_printsNB P
    (PrintsAnalytic.qtwist_isElliptic hd) (hAM h hh hho) hL

/-- **`L_*(h) ≠ 0` exactly when `ord_{s=1} L(E^{(h)}, s) = 0`, with no continuation given**
(tex 1825–1830, 1841–1843; PROVED from `PoleS12.BCDTThmA` (`Prints.bcdt`) and lane RC8's GLUE
`HasseConvergence`). Consumer: lane RC11's `CentralNormalization.lstar_ne_zero_iff` (hypothesis
`hF : IsLContinuation (qtwist E h) F` removed; discharger `twistContinuation_of_bcdtNB`). -/
theorem lstar_ne_zero_iff_of_bcdtNB (hH : PrintsAnalytic.HasseConvergence)
    {E : WeierstrassCurve ℚ} [E.IsElliptic] (L : ZInQ.Manuscript.RC.Even.CentralNormalization E)
    (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) {h : ℤ} (hh : h ≠ 0) (hho : Odd h) :
    L.Lstar h ≠ 0 ↔ AnalyticRank (qtwist E (h : ℚ)) 0 := by
  obtain ⟨F, hF⟩ := twistContinuation_of_bcdtNB hH E hAM h hh hho
  exact L.lstar_ne_zero_iff hh hF

end ZInQ.Manuscript.RC.GlueSweep.Even
