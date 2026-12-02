import ZInQKernel.Contrib.OneProof.GenusData.Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.GenusData.Instance`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GenusData

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
/-- **The inputs of the CM-scope assembly from the leaves** (definition). -/
def paramInputsG3 (L : GenusLeavesG3) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalization (Ecurve ℓ)) : CMScope.ParamInputs (withLstar W N.Lstar) where
  P := L.P
  hℓ := hℓ
  f := (curveDataG3 L hℓ).f
  hf := (curveDataG3 L hℓ).hf
  Lat := (curveDataG3 L hℓ).Lat
  hLat := (curveDataG3 L hℓ).hLat
  hNC := CurveData.hNCG3 L hℓ _
  κ := ((curveDataG3 L hℓ).κ : ℂ)
  hκ := (curveDataG3 L hℓ).hκ
  hr := ⟨(curveDataG3 L hℓ).κ, rfl⟩
  hCMField := @GenusLeavesG3.cmField L (newformLevel (Ecurve ℓ))
    ⟨(Gz34Instance.curve_form L.P hℓ).1.ne'⟩
  N := N
  hN := rfl
  hElkikMD := hElkikMD_of_leavesG3 L hℓ _ (Gz34Instance.genusPartner_of_support hW.partner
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
def genusDataG3 (L : GenusLeavesG3) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalization (Ecurve ℓ)) : WData ℓ :=
  CMScope.withParamIndices (paramInputsG3 L hℓ W hW N)

/-- **The genus instance of `E_ℓ` from the printed leaves** (definition; PROVED fields, see the
module docstring). -/
def genusOddInstance_of_leavesG3 (L : GenusLeavesG3) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) :
    GenusOddInstance (genusDataG3 L hℓ W hW N) :=
  CMScope.genusInstance (paramInputsG3 L hℓ W hW N)

end ZInQ.Manuscript.RC.GenusData
