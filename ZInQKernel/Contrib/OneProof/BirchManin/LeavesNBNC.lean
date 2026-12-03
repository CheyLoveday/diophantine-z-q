import ZInQKernel.Contrib.OneProof.BirchManin.LeavesNB
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenSource

/-!
# The central normalizations of the curves `E_ℓ` from the narrowed genus leaves

`centralNormalizationOfLeavesNB Lv ℓ hℓ`: the restated central normalization of `E_ℓ` (edition
C's copy `CentralNormalizationNC`), built from the existing binder `Lv : GenusLeaves77NB` only:
the periods `omegaP`, `omegaM`, the values `lstarOdd` and the anchor `lstarOdd_anchor`, at the
curve data of `E₁` and its matching newform from `Lv.toGenusLeaves` and the torsion statement
`Lv.elkik`. Provenance (c).
-/

noncomputable section

open ZInQ.Contrib.CloudB3RC53

namespace ZInQ.Manuscript.RC.BirchManin

/-- The restated central normalizations from the narrowed genus leaves. -/
def centralNormalizationOfLeavesNB (Lv : ZInQ.Contrib.OneProof.Ms77Final.GenusLeaves77NB) :
    ∀ ℓ : ℕ, 0 < ℓ → ZInQ.Manuscript.RC.Even.CentralNormalizationNC (Ecurve ℓ) := fun ℓ hℓ =>
  { Ωp := omegaP (curveDataOneNB Lv.toGenusLeaves) ℓ
    Ωm := omegaM (curveDataOneNB Lv.toGenusLeaves) ℓ
    Ωp_pos := omegaP_pos _ hℓ
    Ωm_pos := omegaM_pos _ hℓ
    Lstar := lstarOdd (curveDataOneNB Lv.toGenusLeaves) (newformMatchOneNB Lv.toGenusLeaves)
      Lv.elkik ℓ
    anchor := lstarOdd_anchor (curveDataOneNB Lv.toGenusLeaves)
      (newformMatchOneNB Lv.toGenusLeaves) Lv.elkik ℓ }

end ZInQ.Manuscript.RC.BirchManin
