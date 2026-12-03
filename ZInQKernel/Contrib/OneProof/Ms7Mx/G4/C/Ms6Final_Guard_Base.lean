import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Base`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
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
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG4 GenusConventions genusDataG4
  genusOddInstance_of_leavesG4)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Manuscript.Ms2AppE (AppEGenuineInputs evenScalar32_of_genuine)

section Genus

variable (Lv : GenusLeavesG4) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ)
open scoped Classical in
/-- **The guarded canonical base data** (definition; as `Ms3Interface.base3`): the base
`pre2BaseG D₀ C₀ T` with the genus indices of the genus datum `genusDataG4 Lv ℓ (W0G …) (C₀ ℓ hc.1)`
installed where `Cond3G` holds. -/
def base3GG4 : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  { pre2BaseG D₀ C₀ T ℓ h with
    jgen := if hc : Cond3G D₀ C₀ T ℓ h then
        (genusDataG4 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1)).jgen
      else (pre2BaseG D₀ C₀ T ℓ h).jgen
    jrc := if hc : Cond3G D₀ C₀ T ℓ h then
        (genusDataG4 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1)).jrc
      else (pre2BaseG D₀ C₀ T ℓ h).jrc }

/-- **Where `Cond3G` holds, the pre datum of the guarded canonical data IS the genus datum**
(PROVED; the proof of `Ms3Interface.base3_pre_eq`). -/
theorem base3_pre_eqGG4 {ℓ : ℕ} {h : ℤ} (hc : Cond3G D₀ C₀ T ℓ h) :
    genusDataG4 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1) =
      (dataMG (base3GG4 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h := by
  simp only [dataMG, canonDataK, pinLstarG, WData.withHstar, base3GG4]
  rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
  simp only [hc.1, ↓reduceDIte]
  rfl

end Genus

end ZInQ.Contrib.OneProof.Ms6Final
