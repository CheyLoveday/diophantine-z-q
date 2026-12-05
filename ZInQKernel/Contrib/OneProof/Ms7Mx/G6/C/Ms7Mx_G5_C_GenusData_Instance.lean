import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_CMScope_Selector

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.GenusData_Instance` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.GenusData

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
/-- **The inputs of the CM-scope assembly from the leaves** (definition). -/
def paramInputsNBNC (L : GenusLeavesNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalizationNC (Ecurve ℓ)) : CMScope.ParamInputsNBNC (withLstar W N.Lstar) where
  P := L.P
  hℓ := hℓ
  f := (curveDataNB L hℓ).f
  hf := (curveDataNB L hℓ).hf
  Lat := (curveDataNB L hℓ).Lat
  hLat := (curveDataNB L hℓ).hLat
  hNC := CurveData.hNCNB L hℓ.1 _
  κ := ((curveDataNB L hℓ).κ : ℂ)
  hκ := (curveDataNB L hℓ).hκ
  hr := ⟨(curveDataNB L hℓ).κ, rfl⟩
  hCMField := @GenusLeavesNB.cmField L (newformLevel (Ecurve ℓ))
    ⟨(Gz34Instance.curve_formNB L.P hℓ).1.ne'⟩
  N := N
  hN := rfl
  hElkikMD := hElkikMD_of_leavesNB L hℓ _ (Gz34Instance.genusPartner_of_support hW.partner
    (Gz34Instance.curve_level_supportNB L.P L.modularNewform hℓ))
  hpartner := hW.partner
  hlevel0 := Gz34Instance.curve_level_supportNB L.P L.modularNewform hℓ
  hS := supportSpec_of_stageSupport hℓ.1 (stageSupport_withLstar hW.support _)
  hprepared := hW.support.preparedSpec
  hstarS := hW.support.support_hstar
  hpreparedLoc := squareAt_of_stageSupport (stageSupport_withLstar hW.support _)
    (Gz34Instance.curve_level_supportNB L.P L.modularNewform hℓ)
  hk0 := hW.finalK.1
  hksq := hW.finalK.2.1
  hk4 := hW.finalK.2.2.1
  hk2N := hW.finalK.2.2.2.1
  hkcop := hW.finalK.2.2.2.2

/-- **The genus data**: `W` with `L_* = N.Lstar` and `j_gen`, `j_rc` read off the selectors. -/
def genusDataNBNC (L : GenusLeavesNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalizationNC (Ecurve ℓ)) : WData ℓ :=
  CMScope.withParamIndicesNBNC (paramInputsNBNC L hℓ W hW N)

/-- **The genus instance of `E_ℓ` from the printed leaves** (definition; PROVED fields, see the
module docstring). -/
def genusOddInstance_of_leavesNBNC (L : GenusLeavesNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalizationNC (Ecurve ℓ)) :
    GenusOddInstanceNC (genusDataNBNC L hℓ W hW N) :=
  CMScope.genusInstanceNBNC (paramInputsNBNC L hℓ W hW N)

end ZInQ.Manuscript.RC.GenusData
