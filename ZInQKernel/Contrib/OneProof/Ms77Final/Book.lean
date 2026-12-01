import ZInQKernel.Contrib.OneProof.Ms7Mx.R11.Book
import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.CompactLocality

/-!
# Theorem 5.3, edition MS7.7: the book inputs, narrowed to four

`CalibrationBookPropsU4` is `Ms7Mx.R11.CalibrationBookPropsU` (the book inputs of edition MS7.6,
local duality in Milne's printed up-to-sign form) without `nekovarCompactLocality`. That field is
PROVED from the cited Poitou–Tate tail row `Ms7Mx.E6.PoitouTateH2Tail` and three Milne inputs the
theorem already has (`Ms7Mx.R8.nekovarIntegralCompactLocality_of_print`): global dimension two (a
field here), local dimension two (from the printed I.2.3 over the hypothesis of p. 26, as in
`Ms76Final.CalibrationBookPropsMS76.toBook`) and local finiteness (the theorem's input `rloc`).

* **`CalibrationBookPropsU4`** (definition, the four remaining book inputs).
* **`CalibrationBookPropsU4.toU`**, **`CalibrationBookPropsU4.toMS76`** (PROVED).

Kinds: definition (PRINT and GLUE inputs); PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ.Contrib.RC53Assist.DerivedKummer
open ZInQ.Contrib.OneProof.Ms7E5.Duality

/-- **The four book inputs of edition MS7.7**: those of `Ms7Mx.R11.CalibrationBookPropsU` without
`nekovarCompactLocality` (PROVED from the Poitou–Tate tail row). The four fields have the types and
the sources of `CalibrationBookPropsU`. Kind: definition (PRINT and GLUE inputs). -/
structure CalibrationBookPropsU4 : Prop where
  /-- Milne, ADT, I.3.4 with I.3.2 and Remark I.3.5, in the printed up-to-sign form. -/
  milneLocalDuality : MilneLocalDualityPrintUpToSign
  /-- As `CalibrationBookPropsMS76.milneFiniteLocalDuality`. -/
  milneFiniteLocalDuality : MilneFiniteLocalDualityPrint
  /-- As `CalibrationBookPropsMS76.milneGlobalDimensionTwo`. -/
  milneGlobalDimensionTwo : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo
  /-- As `CalibrationBookPropsMS76.nekovarGlobalDuality`. -/
  nekovarGlobalDuality : ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobalDuality

/-- **The five book inputs with the printed local duality, from the four**: `nekovarCompactLocality`
from the Poitou–Tate tail row, global dimension two, local dimension two (from `q23`) and local
finiteness. Kind: PROVED. -/
theorem CalibrationBookPropsU4.toU (B : CalibrationBookPropsU4)
    (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (rloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (q23 : Ms7E24.MilneADT_I_2_3_p26) : Ms7Mx.R11.CalibrationBookPropsU where
  milneLocalDuality := B.milneLocalDuality
  milneFiniteLocalDuality := B.milneFiniteLocalDuality
  milneGlobalDimensionTwo := B.milneGlobalDimensionTwo
  nekovarCompactLocality := Ms7Mx.R8.nekovarIntegralCompactLocality_of_print hPT
    B.milneGlobalDimensionTwo (Ms7E24.milneLocalDimensionTwo_calibrationShape_of_p26 q23) rloc
  nekovarGlobalDuality := B.nekovarGlobalDuality

/-- **The book inputs of edition MS7.6 from the four.** Kind: PROVED. -/
theorem CalibrationBookPropsU4.toMS76 (B : CalibrationBookPropsU4)
    (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (rloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (q23 : Ms7E24.MilneADT_I_2_3_p26) : Ms76Final.CalibrationBookPropsMS76 :=
  (B.toU hPT rloc q23).toMS76

end ZInQ.Contrib.OneProof.Ms77Final
