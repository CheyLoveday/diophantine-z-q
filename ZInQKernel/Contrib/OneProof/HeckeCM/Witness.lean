/-
Copyright (c) 2026 Lucio Patone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE in this directory.
-/
import ZInQKernel.Contrib.OneProof.HeckeCM.AnalyticRankFive
import ZInQKernel.Contrib.HeckeAll.Provider
import ZInQKernel.Hypotheses.PoleManuscript

/-!
# An instance of `ZInQ.Manuscript.AnalyticRankOne`: the curve `y² = x³ − 25x`

`L(C_5, s)` vanishes to order exactly one at `s = 1`, for `C_5 : y² = x³ − 25x`. The curve is not
one of the `E_ℓ` of the manuscript; the theorem only shows that the predicate `AnalyticRankOne`,
with the centre at `s = 1` in Mathlib's normalization of the L-series, has an instance.

The entire continuation is `ZInQ.Contrib.heckeContinuation`; the theta relation is
`CMPoints.thetaCurve_five_inversion`, from the theta kernels of `HeckeFE/Basic.lean`; the
nonvanishing of the derivative is `CMPoints.deriv_ne_zero_curve_five`
(`F'(1) = 4π ∫_A^∞ log(t/A) θ(t) dt` with `A = 1/√800`, and a numerical lower bound).
-/

set_option autoImplicit false

namespace ZInQ.Contrib.HeckeCM

/-- **`C_5 : y² = x³ − 25x` has analytic rank one.** -/
theorem analyticRankOne_curve_five :
    ZInQ.Manuscript.AnalyticRankOne (⟨0, 0, 0, -25, 0⟩ : WeierstrassCurve ℚ) := by
  have hE : (⟨0, 0, 0, -25, 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -((5 : ℕ) : ℚ) ^ 2, 0⟩ := by
    norm_num
  rw [hE]
  obtain ⟨F, hF⟩ := ZInQ.Contrib.heckeContinuation 5 (by norm_num)
  have hF' : CMPoints.IsEntireContinuation
      (⟨0, 0, 0, -((5 : ℕ) : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ) F := hF
  exact ⟨F, hF.1, hF.2, CMPoints.analyticOrderAt_curve_five F hF'⟩

end ZInQ.Contrib.HeckeCM
