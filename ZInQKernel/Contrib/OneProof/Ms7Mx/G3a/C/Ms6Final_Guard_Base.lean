import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Base`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms6Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes EvenPlace
open ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Manuscript.RC.MsSourceTable ZInQ.Manuscript.RC.MsAppFLocal ZInQ.Manuscript.RC.Ms2AppFLocal
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG3 GenusConventions genusDataG3
  genusOddInstance_of_leavesG3)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Manuscript.Ms2AppE (AppEGenuineInputs evenScalar32_of_genuine)

section Genus

variable (Lv : GenusLeavesG3) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ)
open scoped Classical in
/-- **The guarded canonical base data** (definition; as `Ms3Interface.base3`): the base
`pre2BaseG D₀ C₀ T` with the genus indices of the genus datum `genusDataG3 Lv ℓ (W0G …) (C₀ ℓ hc.1)`
installed where `Cond3G` holds. -/
def base3GG3 : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  { pre2BaseG D₀ C₀ T ℓ h with
    jgen := if hc : Cond3G D₀ C₀ T ℓ h then
        (genusDataG3 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1)).jgen
      else (pre2BaseG D₀ C₀ T ℓ h).jgen
    jrc := if hc : Cond3G D₀ C₀ T ℓ h then
        (genusDataG3 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1)).jrc
      else (pre2BaseG D₀ C₀ T ℓ h).jrc }

/-- **Where `Cond3G` holds, the pre datum of the guarded canonical data IS the genus datum**
(PROVED; the proof of `Ms3Interface.base3_pre_eq`). -/
theorem base3_pre_eqGG3 {ℓ : ℕ} {h : ℤ} (hc : Cond3G D₀ C₀ T ℓ h) :
    genusDataG3 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1) =
      (dataMG (base3GG3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h := by
  simp only [dataMG, canonDataK, pinLstarG, WData.withHstar, base3GG3]
  rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
  simp only [hc.1, ↓reduceDIte]
  rfl

end Genus

end ZInQ.Contrib.OneProof.Ms6Final
