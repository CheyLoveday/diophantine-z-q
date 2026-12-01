import ZInQKernel.Contrib.OneProof.Ms7E5.LocalDualitySign
import ZInQKernel.Contrib.OneProof.Ms76Final.Book

/-!
# The narrowed book inputs with local duality in Milne's printed form

Milne, *Arithmetic Duality Theorems*, 2nd ed., Remark I.3.5 (p. 44): the local pairings of
Corollary I.3.4 "agree with those in (3.4) (up to sign)" with the pairings defined by the
`e_n`-pairing. The field `milneLocalDuality` of `Ms76Final.CalibrationBookPropsMS76` (and of
`Wiring.CalibrationBookProps`) asks for an EXACT compatibility `⟨κ_n p, y⟩ = D(p, π_n y)` with a
perfect pairing `D`. The printed form, `Ms7E5.Duality.MilneLocalDualityPrintUpToSign`, asks for a
perfect pairing `D` and one sign `ε = ±1`, the same for every `n`, `p`, `y`.

* `upToSign_of_milneCompatiblePairings`, `milneLocalDualityPrintUpToSign_iff` (PROVED): the printed
  up-to-sign form and the exact form are equivalent. The pairing is existential data, and `-D` is
  again perfect (`Ms7E5.Duality.milneLocalDualityPrint_of_upToSign`); conversely take `ε = 1`.
* `CalibrationBookPropsU` (definition): the five book inputs of edition MS7.6, with
  `milneLocalDuality` in the printed up-to-sign form and the other four fields verbatim.
* `CalibrationBookPropsU.toMS76`, `CalibrationBookPropsU.ofMS76`, `calibrationBookPropsU_iff`
  (PROVED): the two bundles are equivalent, so the restatement changes no consumer.
* `CalibrationBookPropsU.toBook` (PROVED): the full book inputs, as
  `CalibrationBookPropsMS76.toBook`.

Kinds: definitions and PROVED.

Edition 4: the field `milneFiniteDegreeBound` is removed, as it was removed from
`Ms76Final.CalibrationBookPropsMS76` and `Wiring.CalibrationBookProps`.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R11

open ZInQ.Contrib.RC53Assist.DerivedKummer
open ZInQ.Contrib.OneProof.Ms7E5.Duality

/-- **The exact compatibility gives the printed up-to-sign form**, with `ε = 1`.
Kind: PROVED. -/
theorem upToSign_of_milneCompatiblePairings {F : Type} [Field F] [DecidableEq F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {B : WeierstrassCurve F} [B.IsElliptic] (D : MilneCompatiblePairings B) :
    MilneCompatiblePairingsUpToSign B :=
  ⟨D.duality, 1, Or.inl rfl, fun n hn p y => by rw [D.adjoint n hn p y, one_smul]⟩

/-- **The printed up-to-sign form is equivalent to the exact form of the book input.**
Kind: PROVED. -/
theorem milneLocalDualityPrintUpToSign_iff :
    MilneLocalDualityPrintUpToSign ↔ MilneLocalDualityPrint :=
  ⟨milneLocalDualityPrint_of_upToSign, fun h F _ _ _ _ _ _ B _ =>
    (h F B).elim fun D => upToSign_of_milneCompatiblePairings D⟩

/-- **The five book inputs of edition MS7.6, with local duality in Milne's printed up-to-sign
form** (Milne, ADT, 2nd ed., I.3.4, p. 43, with the diagram of the proof of I.3.2, p. 42, and
Remark I.3.5, p. 44). The other four fields are those of `Ms76Final.CalibrationBookPropsMS76`,
with the same types and the same sources. Kind: definition (PRINT and GLUE inputs). -/
structure CalibrationBookPropsU : Prop where
  /-- Milne, ADT, I.3.4 with I.3.2 and Remark I.3.5, in the printed up-to-sign form. -/
  milneLocalDuality : MilneLocalDualityPrintUpToSign
  /-- As `CalibrationBookPropsMS76.milneFiniteLocalDuality`. -/
  milneFiniteLocalDuality : MilneFiniteLocalDualityPrint
  /-- As `CalibrationBookPropsMS76.milneGlobalDimensionTwo`. -/
  milneGlobalDimensionTwo : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo
  /-- As `CalibrationBookPropsMS76.nekovarCompactLocality`. -/
  nekovarCompactLocality : ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralCompactLocality
  /-- As `CalibrationBookPropsMS76.nekovarGlobalDuality`. -/
  nekovarGlobalDuality : ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobalDuality

/-- **The book inputs of edition MS7.6 from the printed form.** Kind: PROVED. -/
theorem CalibrationBookPropsU.toMS76 (B : CalibrationBookPropsU) :
    Ms76Final.CalibrationBookPropsMS76 where
  milneLocalDuality := milneLocalDualityPrint_of_upToSign B.milneLocalDuality
  milneFiniteLocalDuality := B.milneFiniteLocalDuality
  milneGlobalDimensionTwo := B.milneGlobalDimensionTwo
  nekovarCompactLocality := B.nekovarCompactLocality
  nekovarGlobalDuality := B.nekovarGlobalDuality

/-- **The printed form from the book inputs of edition MS7.6** (the restatement is lossless).
Kind: PROVED. -/
theorem CalibrationBookPropsU.ofMS76 (B : Ms76Final.CalibrationBookPropsMS76) :
    CalibrationBookPropsU where
  milneLocalDuality := milneLocalDualityPrintUpToSign_iff.2 B.milneLocalDuality
  milneFiniteLocalDuality := B.milneFiniteLocalDuality
  milneGlobalDimensionTwo := B.milneGlobalDimensionTwo
  nekovarCompactLocality := B.nekovarCompactLocality
  nekovarGlobalDuality := B.nekovarGlobalDuality

/-- **The two bundles are equivalent.** Kind: PROVED. -/
theorem calibrationBookPropsU_iff : CalibrationBookPropsU ↔ Ms76Final.CalibrationBookPropsMS76 :=
  ⟨CalibrationBookPropsU.toMS76, CalibrationBookPropsU.ofMS76⟩

/-- **The full book inputs from the printed form**, as `CalibrationBookPropsMS76.toBook`.
Kind: PROVED. -/
theorem CalibrationBookPropsU.toBook (B : CalibrationBookPropsU)
    (rloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (rglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (q23 : Ms7E24.MilneADT_I_2_3_p26) : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps :=
  B.toMS76.toBook rloc rglob q23

end ZInQ.Contrib.OneProof.Ms7Mx.R11
