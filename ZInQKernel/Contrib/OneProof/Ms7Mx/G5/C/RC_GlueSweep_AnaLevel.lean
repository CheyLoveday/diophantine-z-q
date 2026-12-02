import ZInQKernel.Contrib.OneProof.RC.GlueSweep.AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.GlueSweep.AnaLevel`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GlueSweep.Ana

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum
  ZInQ.Literature

open HeckeRing.GL2 PrintsAnalytic in
/-- **Lane RC13's GLUE `LevelSupportM`, from lane RC8's print `ModularNewform`** (PROVED; consumer:
`Nonvanishing.FromRC8.bfhSimpleZero_of_curve`, `bfhNonvanishing_of_curve`, `bfhTwistSign_of_curveNB`,
tex 1985–1997 and App G 9995–10051). If `L(A, s)` satisfies the functional equation of level `N`,
every prime `p ∣ N` is a prime at which the model of `A` is not good. By lane RC8's
`eq_level_and_sign_of_rootNumberAt`, `N` is the level of the newform `f` of `A`; at a prime
`p ∣ N` the newform has `a_{p²} = a_p²` (`newform_coeff_prime_sq_of_dvd`) while a model good at `p`
has `a_{p²} = a_p² − p` (`LFunction_prime_sq_of_goodAt`). -/
theorem levelSupport_of_modularNewformNB (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) :
    Nonvanishing.FromRC8.LevelSupportM := by
  intro A hA hMA N w hN p hp hpN hgood
  obtain ⟨M, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hA hMA
  obtain ⟨hNM, -⟩ := eq_level_and_sign_of_rootNumberAt hf hN
  subst hNM
  have hrec := newform_coeff_prime_sq_of_dvd f hp hpN
  have h1 := hf.2 p hp.pos
  have h2 := hf.2 (p ^ 2) (pow_pos hp.pos 2)
  rw [h1, h2] at hrec
  simp only [lcoeff, LFunction_prime_sq_of_goodAt hp hgood] at hrec
  have hp0 : ((p : ℤ) : ℂ) = 0 := by
    push_cast at hrec ⊢
    linear_combination -hrec
  exact hp.ne_zero (by exact_mod_cast hp0)

end ZInQ.Manuscript.RC.GlueSweep.Ana
