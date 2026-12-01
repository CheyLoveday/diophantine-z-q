import ZInQKernel.Contrib.OneProof.Ms7Mx.CCLIQ.Core
import ZInQKernel.Contrib.OneProof.Ms77Final.Core

/-!
# The core inputs of edition MS7.7 give the guarded ones

`Ms77Final.CoreInputsMS77` asks the Cai–Chen–Liu print over every coefficient field; the guarded
inputs `CoreInputsMS77G` ask it only over an imaginary quadratic field of discriminant `≠ −3, −4`
(at the indices with a companion fact). Here:

* `CoreInputsMS77.toG` (definition): the unguarded inputs give the guarded ones (the print
  weakened; the empty models, the orientation and the start pins verbatim);
* **`coreMS77_toG`** (PROVED, `rfl`): at the unguarded inputs the guarded producer gives exactly the
  core family `Ms75Final.coreMS75 iwasawa K.toE9.toCore` of the inputs of edition MS7.7.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms77Final (CoreInputsMS77)
open ZInQ.Contrib.OneProof.Ms75Final (coreMS75)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
  {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The inputs of edition MS7.7 give the guarded ones** (the print weakened to the guarded
one). Definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms77Final.CoreInputsMS77.toG
    (K : CoreInputsMS77 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS77G D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl ℓ h hadm _ := cclToIQ (K.ccl ℓ h hadm)
  EM := K.EM
  σB := K.σB
  pins := K.pins

/-- **Fit with the inputs of edition MS7.7** (PROVED, `rfl`): at the unguarded inputs the guarded
producer gives exactly `Ms75Final.coreMS75 iwasawa K.toE9.toCore`. -/
theorem coreMS77_toG (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS77 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    coreMS77 iwasawa K.toG = coreMS75 iwasawa K.toE9.toCore :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ
