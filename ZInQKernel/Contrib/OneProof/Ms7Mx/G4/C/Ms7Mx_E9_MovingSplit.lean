import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.MovingSplit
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
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.E9.MovingSplit`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar GalQ)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit
  two_le_placesOf_of_good)
open ZInQ.Contrib.OneProof.GenuineSelmerW (sqrtQbar sqrtQbar_sq)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreCoefK coreCharKG4)
open ZInQ.Contrib.OneProof.Ms4Final (CharOverG4)
/-- **The moving primes of the core character split** (tex 3566, 3677, 4066): for every
`(ℓ, h, F)` and every witness `hc` of `CharOverG4`, with the companion fact at `(ℓ, h)`, every
moving prime of `coreCharKG4 hc` has at least two places in `K = ℚ(√k)`. Kind: PROVED. -/
theorem movingPrimesSplit_coreCharKG4 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {ℓ : ℕ} {h : ℤ} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {F : Family}
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hc : CharOverG4 serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) :
    MovingPrimesSplit (C := coreCoefK D₀ kSel ℓ h hℓ.1) (coreCharKG4 hc).toFamily := by
  intro i
  obtain ⟨hk0, hksq, -, -, -, hk4, -⟩ := hcf
  have hIO := (Classical.choose_spec hc).2 i
  have hst : ((coreCharKG4 hc).I i).sqrtD ^ 2 =
      sqrtQbar (idxDataK D₀ kSel ℓ h).toRCData.kfin ^ 2 := by
    rw [((coreCharKG4 hc).I i).sqrtD_sq, sqrtQbar_sq, hIO.1]
  have hg' := goodPrime_of_sq_eq ((coreCharKG4 hc).r_good i) hst
  have hdisc := ZInQ.Contrib.CloudB3E1RingClass.discr_quadField
    (sqrtQbar_sq (idxDataK D₀ kSel ℓ h).toRCData.kfin) hk0 hksq hk4
  exact two_le_placesOf_of_good (sqrtQbar (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (ZInQ.Contrib.OneProof.Ms4Address.finrank_companion hk0) hg'
    (by rw [hdisc]; exact fun hr => hg'.2.2.2.1 (hIO.2 _ hg'.1 hr))

end ZInQ.Contrib.OneProof.Ms7Mx.E9
