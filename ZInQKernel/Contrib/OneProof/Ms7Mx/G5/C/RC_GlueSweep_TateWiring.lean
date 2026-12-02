import ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Image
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateWiring`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GlueSweep.Tate

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Moving ZInQ.Manuscript.RC.TateWiring
open scoped WeierstrassCurve MatrixGroups
/-- **The fixed Tate image of an elliptic non-CM `E/ℚ` as lane RC4's `TateImage`, without the
determinant GLUE** (tex 3597–3605): lane RC17's `tateImageNB E hS hE hdetEq` with `hdetEq` discharged
by `detTateTwoEqCyclotomic_holds`. Hypotheses: `SerreThm3` (PRINT) and `HasNoCM E`. -/
def tateImageOfNB (E : WeierstrassCurve ℚ) [E.IsElliptic] (hS : ZInQ.Contrib.OneProof.Ms7Mx.G4.SerreAtCurve E) (hE : HasNoCM E) :
    TateImage :=
  tateImageNB E hS hE (detTateTwoEqCyclotomic_holds E)

/-- **Proposition `ex:arith-moving-character` over the genuine Tate image and Kummer layer**
(tex 3500–3702), with the genuine `a_r = E.LFunction r` (Lane RC27). Kind: PROVED from `SerreThm3`
(PRINT), `HasNoCM E`, the GLUE `FrobeniusTrace E` and the remaining fields of lane RC17's
`MovingData` (RC4's GLUE/PRINT fields other than the four Kummer fields, with the power-residue
field `frob_kummer`). Consumer: lane RC17's `moving_character_genuineNB` (hypothesis `hdetEq`
discharged by `detTateTwoEqCyclotomic_holds`). -/
theorem moving_character_genuine_ofNB {E : WeierstrassCurve ℚ} [E.IsElliptic] (hS : ZInQ.Contrib.OneProof.Ms7Mx.G4.SerreAtCurve E)
    (hE : HasNoCM E) (hT : FrobeniusTrace E) {n : ℕ} (M : MovingData E n) (B : ℕ)
    (S : Finset ℕ) :
    ∃ r : ℕ, r ∉ S ∧ r.Prime ∧ M.good r ∧ (2 : ℤ) ^ B ∣ (r : ℤ) - 1 ∧
      ∃ ξ : M.P r →+ ZMod (2 ^ n),
        (∀ y : ZMod (2 ^ n), ∃ z ∈ M.inertia r, ξ z = y) ∧
        (∀ j, M.over2N j → ∀ z ∈ M.decomp r j ⊔ M.decompBar r j, ξ z = 0) ∧
        (∀ j, M.act j → ξ (M.q r j) = 1 ∧ ξ (M.qbar r j) = -1) ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfNB E hS hE).d + 1) ∣ 2 + E.LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfNB E hS hE).d + 1) ∣ 2 - E.LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfNB E hS hE).d + 1) ∣ 1 + E.LFunction r + r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfNB E hS hE).d + 1) ∣ 1 - E.LFunction r + r ∧
        ∀ χ : ℤ, (χ = 1 ∨ χ = -1) →
          ¬ (2 : ℤ) ^ (cE (tateImageOfNB E hS hE).d + 1) ∣ E.LFunction r - 2 * χ :=
  moving_character_genuineNB hS hE (detTateTwoEqCyclotomic_holds E) hT M B S

end ZInQ.Manuscript.RC.GlueSweep.Tate
