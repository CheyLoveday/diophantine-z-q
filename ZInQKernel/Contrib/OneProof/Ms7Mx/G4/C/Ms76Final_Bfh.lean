import ZInQKernel.Contrib.OneProof.Ms76Final.Bfh
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3Interface_FinalAll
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
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms76Final.Bfh`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms76Final

open ZInQ.Manuscript.RC.Ms7E21 (AutomorphicGL2)
/-- **`BFHNonvanishing` from Waldspurger's Théorème 5 and the representation of a newform**
(PROVED): the sign `+1` by `Ms7Mx.E26.bfhNonvanishingPos_of_dictionaryE26`, the sign `-1` by
`Ms7E19.bfhNonvanishing_iff_pos`, at `ModularNewform` from the genus leaves and the proved
`HasseConvergence`. -/
theorem bfhNonvanishing_of_waldspurgerG4 (Lv : ZInQ.Manuscript.RC.GenusData.GenusLeavesG4)
    (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5) (hπ : 𝒜.PiOfNewform) :
    ZInQ.Manuscript.RC.Nonvanishing.BFHNonvanishing :=
  (ZInQ.Manuscript.RC.Ms7E19.bfhNonvanishing_iff_pos (Ms3Interface.hM3G4 Lv)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved).mpr
    (Ms7Mx.E26.bfhNonvanishingPos_of_dictionaryE26 𝒜 h5 hπ (Ms3Interface.hM3G4 Lv)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)

end ZInQ.Contrib.OneProof.Ms76Final
