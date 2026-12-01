import ZInQKernel.Contrib.OneProof.RC.Wiring.CalibrationLeafLit
import ZInQKernel.Contrib.OneProof.Ms7E24.Local.MilneP26

/-!
# Theorem 5.3, edition MS7.6: the book inputs, narrowed

`CalibrationBookPropsMS76` is `RC.Wiring.CalibrationBookProps` without three fields:

* `milneLocalDimensionTwo` (no local cohomology above degree two, a reading of Milne,
  *Arithmetic Duality Theorems*, I.2.3, p. 28) is PROVED from the printed form of I.2.3 over the
  hypothesis of p. 26 (`Ms7E24.milneLocalDimensionTwo_calibrationShape_of_p26`);
* `milneLocalFiniteness` and `milneGlobalFiniteness` are the theorem's own inputs `rloc`, `rglob`
  (the same propositions), so they are not asked twice.

* **`CalibrationBookPropsMS76`** (definition, the five remaining book inputs).
* **`CalibrationBookPropsMS76.toBook`** (PROVED).

Kinds: definition (PRINT and GLUE inputs); PROVED.

Edition 2: the field `milneFiniteDegreeBound` is removed, as it was removed from
`RC.Wiring.CalibrationBookProps`.
-/

namespace ZInQ.Contrib.OneProof.Ms76Final

/-- **The book inputs of edition MS7.6**: `RC.Wiring.CalibrationBookProps` without
`milneLocalDimensionTwo` (PROVED from `Ms7E24.MilneADT_I_2_3_p26`) and without
`milneLocalFiniteness`, `milneGlobalFiniteness` (the theorem's inputs `rloc`, `rglob`). The five
fields are those of `CalibrationBookProps`, with the same types and the same sources. -/
structure CalibrationBookPropsMS76 : Prop where
  /-- Milne, *Arithmetic Duality Theorems*, I.3.4 with I.3.2, I.3.5, I.3.3 (as in
  `CalibrationBookProps.milneLocalDuality`). -/
  milneLocalDuality : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint
  /-- Milne, I.2.3 (p. 28), with the Weil identification (as in
  `CalibrationBookProps.milneFiniteLocalDuality`). -/
  milneFiniteLocalDuality : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint
  /-- Milne, I.4.10(c), p. 57 (as in `CalibrationBookProps.milneGlobalDimensionTwo`). -/
  milneGlobalDimensionTwo : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo
  /-- A reading of Nekovář, *Selmer complexes*, 5.4.1 (as in
  `CalibrationBookProps.nekovarCompactLocality`). -/
  nekovarCompactLocality : ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralCompactLocality
  /-- A reading of Nekovář, *Selmer complexes*, 5.4.3(ii) (as in
  `CalibrationBookProps.nekovarGlobalDuality`). -/
  nekovarGlobalDuality : ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobalDuality

/-- **The full book inputs from the narrowed ones** (PROVED): `milneLocalDimensionTwo` from the
printed I.2.3 over the hypothesis of p. 26, and the two finiteness fields from `rloc`, `rglob`. -/
theorem CalibrationBookPropsMS76.toBook (B : CalibrationBookPropsMS76)
    (rloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (rglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (q23 : Ms7E24.MilneADT_I_2_3_p26) : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps where
  milneLocalDuality := B.milneLocalDuality
  milneFiniteLocalDuality := B.milneFiniteLocalDuality
  milneLocalFiniteness := rloc
  milneGlobalFiniteness := rglob
  milneGlobalDimensionTwo := B.milneGlobalDimensionTwo
  milneLocalDimensionTwo := Ms7E24.milneLocalDimensionTwo_calibrationShape_of_p26 q23
  nekovarCompactLocality := B.nekovarCompactLocality
  nekovarGlobalDuality := B.nekovarGlobalDuality

/-- Every full book input gives the narrowed one (PROVED). -/
theorem CalibrationBookPropsMS76.ofBook (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps) :
    CalibrationBookPropsMS76 where
  milneLocalDuality := B.milneLocalDuality
  milneFiniteLocalDuality := B.milneFiniteLocalDuality
  milneGlobalDimensionTwo := B.milneGlobalDimensionTwo
  nekovarCompactLocality := B.nekovarCompactLocality
  nekovarGlobalDuality := B.nekovarGlobalDuality

end ZInQ.Contrib.OneProof.Ms76Final
