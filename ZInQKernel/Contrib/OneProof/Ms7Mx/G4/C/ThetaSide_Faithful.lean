import ZInQKernel.Contrib.OneProof.ThetaSide.Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.ThetaSide.Faithful`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
namespace ZInQ.Manuscript.RC.ThetaBound

open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin

section GenusData

open GenusData OddStagedLeaf
/-- The genus instance from the leaves has a rational scale (PROVED). -/
theorem hr_genusDataG4 (Lv : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) :
    ∃ c : ℚ, (c : ℂ) = (genusOddInstance_of_leavesG4 Lv hℓ W hW N).κ :=
  (paramInputsG4 Lv hℓ W hW N).hr

/-- The genus instance from the leaves selects a datum at every prepared parameter, without a
rank condition (PROVED). -/
theorem sel_genusDataG4 (Lv : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) :
    ∀ D, (genusDataG4 Lv hℓ W hW N).prepared D →
      ((genusOddInstance_of_leavesG4 Lv hℓ W hW N).selG D).isSome := fun D hD =>
  Gz34Instance.selectGenus_isSome _ _ (CMScope.genusValues (paramInputsG4 Lv hℓ W hW N))
    ((genusOddInstance_of_leavesG4 Lv hℓ W hW N).hprep D hD)

end GenusData

end ZInQ.Manuscript.RC.ThetaBound
