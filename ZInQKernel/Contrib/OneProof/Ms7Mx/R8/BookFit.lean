import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.CompactLocality
import ZInQKernel.Contrib.OneProof.RC.Wiring.CalibrationLeafLit

/-!
# The calibration bundle with its compact-locality field from the prints

`calibrationBookProps_of_print` builds the calibration bundle from its other seven fields and
the cited Poitou–Tate tail row, filling the field `nekovarCompactLocality` (exact type) by
`nekovarIntegralCompactLocality_of_print`.

Kinds: PROVED.

Edition 2: the bundle has no field `milneFiniteDegreeBound` any more, so the argument `h₃` is
removed.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R8

open ZInQ.Manuscript.RC.Wiring

/-- The field `nekovarCompactLocality` of the calibration bundle, from the Poitou–Tate tail row
and the bundle's own Milne fields. Kind: PROVED. -/
theorem nekovarCompactLocality_of_book (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (B : CalibrationBookProps) :
    ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralCompactLocality :=
  nekovarIntegralCompactLocality_of_print hPT B.milneGlobalDimensionTwo B.milneLocalDimensionTwo
    B.milneLocalFiniteness

/-- **The calibration bundle with `nekovarCompactLocality` from the prints.**
Kind: PROVED. -/
theorem calibrationBookProps_of_print (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (h₁ : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint)
    (h₂ : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (h₄ : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (h₅ : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (h₆ : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h₇ : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo)
    (h₉ : ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobalDuality) :
    CalibrationBookProps where
  milneLocalDuality := h₁
  milneFiniteLocalDuality := h₂
  milneLocalFiniteness := h₄
  milneGlobalFiniteness := h₅
  milneGlobalDimensionTwo := h₆
  milneLocalDimensionTwo := h₇
  nekovarCompactLocality := nekovarIntegralCompactLocality_of_print hPT h₆ h₇ h₄
  nekovarGlobalDuality := h₉

end ZInQ.Contrib.OneProof.Ms7Mx.R8
