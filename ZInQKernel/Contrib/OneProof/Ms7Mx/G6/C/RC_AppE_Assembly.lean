import ZInQKernel.Contrib.OneProof.RC.AppE.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenPhase

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.AppE.Assembly` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.AppE

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.PrintsAnalytic UpperHalfPlane
open ZInQ.Manuscript.RC.Even (S0Filter S0Filter.spec S0Filter.self)
/-- A nonzero `L_*(σD₀)` gives `F₀(1) ≠ 0` for every continuation `F₀` of `L(E^{(σD₀)}, s)`
(PROVED, from the anchor of `L_*`). -/
theorem F_one_ne_zero_of_lstarNC {E : WeierstrassCurve ℚ}
    (L : ZInQ.Manuscript.RC.Even.CentralNormalizationNC E) {h : ℤ} (hh : h ≠ 0)
    (hT : ∃ c : ℤ, Odd c ∧ qtwist E (h : ℚ) = qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve 1) (c : ℚ))
    (hL : L.Lstar h ≠ 0) (F : ℂ → ℂ) (hF : IsLContinuation (qtwist E (h : ℚ)) F) : F 1 ≠ 0 := by
  intro h0
  apply hL
  have := L.anchor h hh hT F hF
  rw [h0, mul_zero, zero_div] at this
  exact_mod_cast this

end ZInQ.Manuscript.RC.AppE
