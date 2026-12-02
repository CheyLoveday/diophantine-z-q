import ZInQKernel.Contrib.OneProof.Ms7E11.Hconj
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Package
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms4Final_Addr_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms7E11.Hconj`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
open NumberField IsDedekindDomain
namespace ZInQ.Contrib.OneProof.Ms7E11

/-- **The producer argument `hconj`** of `EmptyChain.coreFamily6_ofGaps`, of its exact binder
type, with no hypothesis. -/
theorem hconj_provedG4
    (D₀ : (ℓ : ℕ) → ℤ → ZInQ.Manuscript.RC.Wiring.WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (F : ZInQ.Manuscript.RC.Family)
      (hc : ZInQ.Contrib.OneProof.Ms4Final.CharOverG4 serre cmj hadm
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin F),
      ZInQ.Contrib.OneProof.Ms4Address.MovingConjInversion
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCharKG4 hc) := by
  intro ℓ h hadm F hc
  rcases finrank_coreCoefK_eq_one_or_two D₀ kSel ℓ h hadm.left with h1 | h2
  · exact movingConjInversion_of_finrank_eq_one _ h1
  · exact movingConjInversion_of_finrank_eq_two _ h2

end ZInQ.Contrib.OneProof.Ms7E11
