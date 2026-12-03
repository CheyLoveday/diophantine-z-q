import ZInQKernel.Contrib.OneProof.GenusData.Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_ModularNewformPrinted
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinUnconditional
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_ElkikMD_Reduction
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Hasse_Final
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CMScope_Values
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Cubes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CMScope_Selector
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Gz34Instance_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Gz34Instance_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinEndpoints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_OddModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate6
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_Artin34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_GenusOdd34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate5Wiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Central
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.GenusData.Instance`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GenusData

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
/-- **The inputs of the CM-scope assembly from the leaves** (definition). -/
def paramInputsNB (L : GenusLeavesNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalization (Ecurve ℓ)) : CMScope.ParamInputsNB (withLstar W N.Lstar) where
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
def genusDataNB (L : GenusLeavesNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalization (Ecurve ℓ)) : WData ℓ :=
  CMScope.withParamIndicesNB (paramInputsNB L hℓ W hW N)

/-- **The genus instance of `E_ℓ` from the printed leaves** (definition; PROVED fields, see the
module docstring). -/
def genusOddInstance_of_leavesNB (L : GenusLeavesNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) :
    GenusOddInstance (genusDataNB L hℓ W hW N) :=
  CMScope.genusInstanceNB (paramInputsNB L hℓ W hW N)

end ZInQ.Manuscript.RC.GenusData
