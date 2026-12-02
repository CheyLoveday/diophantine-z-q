import ZInQKernel.Contrib.OneProof.Ms76Final.Bfh
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.Ms76Final.Bfh`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms76Final

open ZInQ.Manuscript.RC.Ms7E21 (AutomorphicGL2)
/-- **`BFHNonvanishing` from Waldspurger's Théorème 5 and the representation of a newform**
(PROVED): the sign `+1` by `Ms7Mx.E26.bfhNonvanishingPos_of_dictionaryE26`, the sign `-1` by
`Ms7E19.bfhNonvanishing_iff_pos`, at `ModularNewform` from the genus leaves and the proved
`HasseConvergence`. -/
theorem bfhNonvanishing_of_waldspurgerG3 (Lv : ZInQ.Manuscript.RC.GenusData.GenusLeavesG3)
    (𝒜 : AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5) (hπ : 𝒜.PiOfNewform) :
    ZInQ.Manuscript.RC.Nonvanishing.BFHNonvanishing :=
  (ZInQ.Manuscript.RC.Ms7E19.bfhNonvanishing_iff_pos (Ms3Interface.hM3G3 Lv)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved).mpr
    (Ms7Mx.E26.bfhNonvanishingPos_of_dictionaryE26 𝒜 h5 hπ (Ms3Interface.hM3G3 Lv)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)

end ZInQ.Contrib.OneProof.Ms76Final
