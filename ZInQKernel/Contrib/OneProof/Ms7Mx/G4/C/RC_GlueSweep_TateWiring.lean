import ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateWiring`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GlueSweep.Tate

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Moving ZInQ.Manuscript.RC.TateWiring
open scoped WeierstrassCurve MatrixGroups
/-- **The fixed Tate image of an elliptic non-CM `E/ℚ` as lane RC4's `TateImage`, without the
determinant GLUE** (tex 3597–3605): lane RC17's `tateImageG4 E hS hE hdetEq` with `hdetEq` discharged
by `detTateTwoEqCyclotomic_holds`. Hypotheses: `SerreThm3` (PRINT) and `HasNoCM E`. -/
def tateImageOfG4 (E : WeierstrassCurve ℚ) [E.IsElliptic] (hS : ZInQ.Contrib.OneProof.Ms7Mx.G4.SerreAtCurve E) (hE : HasNoCM E) :
    TateImage :=
  tateImageG4 E hS hE (detTateTwoEqCyclotomic_holds E)

/-- **Proposition `ex:arith-moving-character` over the genuine Tate image and Kummer layer**
(tex 3500–3702), with the genuine `a_r = E.LFunction r` (Lane RC27). Kind: PROVED from `SerreThm3`
(PRINT), `HasNoCM E`, the GLUE `FrobeniusTrace E` and the remaining fields of lane RC17's
`MovingData` (RC4's GLUE/PRINT fields other than the four Kummer fields, with the power-residue
field `frob_kummer`). Consumer: lane RC17's `moving_character_genuineG4` (hypothesis `hdetEq`
discharged by `detTateTwoEqCyclotomic_holds`). -/
theorem moving_character_genuine_ofG4 {E : WeierstrassCurve ℚ} [E.IsElliptic] (hS : ZInQ.Contrib.OneProof.Ms7Mx.G4.SerreAtCurve E)
    (hE : HasNoCM E) (hT : FrobeniusTrace E) {n : ℕ} (M : MovingData E n) (B : ℕ)
    (S : Finset ℕ) :
    ∃ r : ℕ, r ∉ S ∧ r.Prime ∧ M.good r ∧ (2 : ℤ) ^ B ∣ (r : ℤ) - 1 ∧
      ∃ ξ : M.P r →+ ZMod (2 ^ n),
        (∀ y : ZMod (2 ^ n), ∃ z ∈ M.inertia r, ξ z = y) ∧
        (∀ j, M.over2N j → ∀ z ∈ M.decomp r j ⊔ M.decompBar r j, ξ z = 0) ∧
        (∀ j, M.act j → ξ (M.q r j) = 1 ∧ ξ (M.qbar r j) = -1) ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ 2 + E.LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ 2 - E.LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ 1 + E.LFunction r + r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ 1 - E.LFunction r + r ∧
        ∀ χ : ℤ, (χ = 1 ∨ χ = -1) →
          ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ E.LFunction r - 2 * χ :=
  moving_character_genuineG4 hS hE (detTateTwoEqCyclotomic_holds E) hT M B S

end ZInQ.Manuscript.RC.GlueSweep.Tate
