import ZInQKernel.Contrib.CloudB3RC53.GenusOdd.LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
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
# Edition B copy of `ZInQKernel.Contrib.CloudB3RC53.GenusOdd.LstarBridge`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
open NumberField
namespace ZInQ.Contrib.CloudB3RC53.GenusOdd

open ZInQ.Contrib.CloudB3RC53.CST
/-- **`Even.CentralNormalization.Lstar` is a scaled `L_*`** (PROVED), given entire continuations of
the twists by negative integers (modularity with Hecke's theory, GLUE in the RC tree). -/
theorem lstarScaled_of_centralNormalizationNB {E : WeierstrassCurve ℚ}
    (N : ZInQ.Manuscript.RC.Even.CentralNormalization E)
    (hcont : ∀ d : ℤ, d < 0 → Odd d → ∃ F, IsLContinuation (qtwist E d) F) :
    LstarScaledOdd E N.Lstar := by
  refine ⟨N.Ωm, N.Ωm_pos.ne', fun d hd hdo => ?_⟩
  obtain ⟨F, hF⟩ := hcont d hd hdo
  have := N.anchor d hd.ne F hF
  rw [ite_eq_right (by omega)] at this
  rw [Lval_eq hF]
  have hc : (((N.Lstar d : ℚ) : ℝ) : ℂ) = ((N.Lstar d : ℚ) : ℂ) := by push_cast; rfl
  rw [← hc, this]

/-- Transport of the valuation difference from `LstarQ` to a scaled `L'` (PROVED). -/
theorem padicValRat_diff_of_scaledNB {E : WeierstrassCurve ℚ} {Lat : PeriodPair} {L' : ℤ → ℚ}
    (hL' : LstarScaledOdd E L') {a b : ℤ} (ha : a < 0) (hb : b < 0) (hao : Odd a) (hbo : Odd b)
    (hLa : Lstar E Lat a ≠ 0) (hLb : Lstar E Lat b ≠ 0)
    (hqb : ∃ q : ℚ, (q : ℂ) = Lstar E Lat b) :
    padicValRat 2 (L' a) - padicValRat 2 (L' b) =
      padicValRat 2 (LstarQ E Lat a) - padicValRat 2 (LstarQ E Lat b) ∧
    (L' a ≠ 0 → LstarQ E Lat a ≠ 0) := by
  obtain ⟨Ω', hΩ', hrel⟩ := hL'
  have hΩ : ((omegaMinus Lat : ℝ) : ℂ) ≠ 0 := by
    intro h0; apply hLa; unfold Lstar; rw [h0, div_zero]
  have hΩ'c : ((Ω' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hΩ'
  -- `L'(d) = μ · L_*(d)` with `μ = Ω_Lat / Ω'`
  set μ : ℂ := ((omegaMinus Lat : ℝ) : ℂ) / ((Ω' : ℝ) : ℂ) with hμ
  have hμ0 : μ ≠ 0 := div_ne_zero hΩ hΩ'c
  have hscale : ∀ d : ℤ, d < 0 → Odd d → ((L' d : ℚ) : ℂ) = μ * Lstar E Lat d :=
    fun d hd hdo => by
      rw [hrel d hd hdo, hμ]; unfold Lstar; field_simp
  obtain ⟨qb, hqb⟩ := hqb
  have hqb0 : qb ≠ 0 := by rintro rfl; apply hLb; rw [← hqb]; simp
  -- `μ` is rational
  set lam : ℚ := L' b / qb
  have hmulam : μ = (lam : ℂ) := by
    have := hscale b hb hbo
    rw [← hqb] at this
    have hqbc : (qb : ℂ) ≠ 0 := by exact_mod_cast hqb0
    simp only [lam]; push_cast
    rw [this]; field_simp
  have hlam0 : lam ≠ 0 := by
    intro h0; apply hμ0; rw [hmulam, h0]; simp
  have hLa' : ((L' a / lam : ℚ) : ℂ) = Lstar E Lat a := by
    have := hscale a ha hao
    rw [hmulam] at this
    have hlamc : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0
    push_cast; rw [this]; field_simp
  have hLb' : ((L' b / lam : ℚ) : ℂ) = Lstar E Lat b := by
    have := hscale b hb hbo
    rw [hmulam] at this
    have hlamc : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0
    push_cast; rw [this]; field_simp
  rw [LstarQ_eq hLa', LstarQ_eq hLb']
  have hL'a : L' a ≠ 0 := by
    intro h0; apply hLa; rw [← hLa', h0]; simp
  have hL'b : L' b ≠ 0 := by
    intro h0; apply hLb; rw [← hLb', h0]; simp
  refine ⟨?_, fun _ => div_ne_zero hL'a hlam0⟩
  rw [padicValRat.div hL'a hlam0, padicValRat.div hL'b hlam0]
  ring

end ZInQ.Contrib.CloudB3RC53.GenusOdd
