import ZInQKernel.Contrib.OneProof.Ms7E14.GlobalDimBridge
import ZInQKernel.Contrib.OneProof.Ms7E14.LocalPrintsStd
import ZInQKernel.Contrib.OneProof.Ms2Retained.RiRetained
import ZInQKernel.Contrib.OneProof.RC.Wiring.CalibrationLeafLit

/-!
# Adapters for the retained-model prints

`RIPrints` (the field `riPrints` of the final leaves) carries, among others, the inputs
`h410 : MilneADT_I_4_10_totallyComplex`, `h28 : MilneADT_I_2_8` and
`h23 : MilneADT_I_2_3_trivial`. This file builds `RIPrints` with

* `h410` *derived* from `MilneGlobalDimensionTwo`, the field `milneGlobalDimensionTwo` of the
  calibration book `CalibrationBookProps` that the final leaves also carry (one input instead of two
  for Milne ADT I.4.10(c));
* `h28` and `h23` derived from their restatements `MilneADT_I_2_8_std` and
  `MilneADT_I_2_3_trivial_std` in the standard continuous cochains (direct instances of Milne's
  statements).

All declarations are proved.
-/

namespace ZInQ.Contrib.OneProof.Ms7E14

open ZInQ.Contrib.OneProof.Ms2Retained

/-- **`RIPrints` without its own I.4.10(c) input**: the field `h410` is produced from the
calibration book's `milneGlobalDimensionTwo`. -/
theorem riPrints_of_book (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps)
    (h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex)
    (h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8)
    (h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (hS : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount.SilvermanVII_6_3) :
    RIPrints :=
  ⟨milneADT_I_4_10_totallyComplex_of_globalDimensionTwo B.milneGlobalDimensionTwo, h51, h28, h23,
    hlcd, hloc, hglob, hS⟩

/-- **`RIPrints` from the standard-cochain restatements**: `h410` from the calibration book,
`h28` and `h23` from `MilneADT_I_2_8_std` and `MilneADT_I_2_3_trivial_std`. -/
theorem riPrints_of_std (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps)
    (h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8_std) (h23 : MilneADT_I_2_3_trivial_std)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (hS : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount.SilvermanVII_6_3) :
    RIPrints :=
  riPrints_of_book B h51 (milneADT_I_2_8_of_std h28) (milneADT_I_2_3_trivial_of_std h23) hlcd hloc
    hglob hS

/-- The two encodings of Milne ADT I.4.10(c) for totally complex fields: the homogeneous one is a
consequence of the standard one. -/
theorem riPrints_h410_redundant (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps) :
    ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_4_10_totallyComplex :=
  milneADT_I_4_10_totallyComplex_of_globalDimensionTwo B.milneGlobalDimensionTwo

end ZInQ.Contrib.OneProof.Ms7E14
