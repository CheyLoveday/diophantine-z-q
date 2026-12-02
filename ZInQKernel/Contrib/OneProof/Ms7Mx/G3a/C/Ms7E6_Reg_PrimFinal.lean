import ZInQKernel.Contrib.OneProof.Ms7E6.Reg.PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.Ms7E6.Reg.PrimFinal`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Uniform (Lambda lambdaHalfToFrac)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG3)

section Final

variable {Lv : GenusLeavesG3} {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {serre : SerreThm3} {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
/-- **Regularity at `t = 0` at every character the final theorem reads** (the hypothesis of tex
4153 at the addresses `x` of the final families `F` of the final datum at every guarded index
`(ℓ, h, δ)`). Definition (a Prop). -/
def PrimRegularFinalG3 (Lv : GenusLeavesG3)
    (core : CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3GG3 Lv (coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h)) : Prop :=
  ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
    (_ : ((dataMG (thetaAtG3 Lv (coordBase6 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData.FinalFamilyAt Co Ce F)
    (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.S
      (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin)
    (hc : CharOver serre Lv.cmJ hadm.1 (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin F)
    (x : Addr F.b),
    CorePrimRegularAt core ℓ h hadm hcf F hFa hc x

/-- **The unit identity at every character the final theorem reads with an unused prime**
(tex 4150–4152). Definition (a Prop). -/
def UnitFinalG3 (Lv : GenusLeavesG3)
    (core : CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3GG3 Lv (coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h)) : Prop :=
  ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
    (_ : ((dataMG (thetaAtG3 Lv (coordBase6 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData.FinalFamilyAt Co Ce F)
    (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.S
      (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin)
    (hc : CharOver serre Lv.cmJ hadm.1 (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin F)
    (x : Addr F.b),
    (unusedAt F x).Nonempty → CoreUnitAt core ℓ h hadm hcf F hFa hc x

end Final

end ZInQ.Contrib.OneProof.Ms7E6
