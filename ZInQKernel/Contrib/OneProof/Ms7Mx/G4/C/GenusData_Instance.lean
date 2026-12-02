import ZInQKernel.Contrib.OneProof.GenusData.Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.GenusData.Instance`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GenusData

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
/-- **The inputs of the CM-scope assembly from the leaves** (definition). -/
def paramInputsG4 (L : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalization (Ecurve ℓ)) : CMScope.ParamInputs (withLstar W N.Lstar) where
  P := L.P
  hℓ := hℓ
  f := (curveDataG4 L hℓ).f
  hf := (curveDataG4 L hℓ).hf
  Lat := (curveDataG4 L hℓ).Lat
  hLat := (curveDataG4 L hℓ).hLat
  hNC := CurveData.hNCG4 L hℓ _
  κ := ((curveDataG4 L hℓ).κ : ℂ)
  hκ := (curveDataG4 L hℓ).hκ
  hr := ⟨(curveDataG4 L hℓ).κ, rfl⟩
  hCMField := @GenusLeavesG4.cmField L (newformLevel (Ecurve ℓ))
    ⟨(Gz34Instance.curve_form L.P hℓ).1.ne'⟩
  N := N
  hN := rfl
  hElkikMD := hElkikMD_of_leavesG4 L hℓ _ (Gz34Instance.genusPartner_of_support hW.partner
    (Gz34Instance.curve_level_support L.P L.modularNewform hℓ))
  hpartner := hW.partner
  hlevel0 := Gz34Instance.curve_level_support L.P L.modularNewform hℓ
  hS := supportSpec_of_stageSupport hℓ (stageSupport_withLstar hW.support _)
  hprepared := hW.support.preparedSpec
  hstarS := hW.support.support_hstar
  hpreparedLoc := squareAt_of_stageSupport (stageSupport_withLstar hW.support _)
    (Gz34Instance.curve_level_support L.P L.modularNewform hℓ)
  hk0 := hW.finalK.1
  hksq := hW.finalK.2.1
  hk4 := hW.finalK.2.2.1
  hk2N := hW.finalK.2.2.2.1
  hkcop := hW.finalK.2.2.2.2

/-- **The genus data**: `W` with `L_* = N.Lstar` and `j_gen`, `j_rc` read off the selectors. -/
def genusDataG4 (L : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalization (Ecurve ℓ)) : WData ℓ :=
  CMScope.withParamIndices (paramInputsG4 L hℓ W hW N)

/-- **The genus instance of `E_ℓ` from the printed leaves** (definition; PROVED fields, see the
module docstring). -/
def genusOddInstance_of_leavesG4 (L : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) :
    GenusOddInstance (genusDataG4 L hℓ W hW N) :=
  CMScope.genusInstance (paramInputsG4 L hℓ W hW N)

end ZInQ.Manuscript.RC.GenusData
