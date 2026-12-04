import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_G5_C_Ms7E6_Reg_PrimChar
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClassStart
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainPin
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.StartPinF
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ProducerV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E2InputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.SelectedCallbackV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainTieV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Ms7SwitchV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLocalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLeafE9V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroPostV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroRepPV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClearV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E3V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClrInputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.All

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E6_Reg_PrimFinal` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `S8`, with the records of the edition. -/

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
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB)
section Addr

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
/-- **The slot address data from the cores, with regularity at the characters read** (tex
3877–3892, 4142–4194, 4385–4451): as `w6hAddrData_ofCore6`, with the core-level regularity
replaced by the regularity (`hP`) and the unit identity at the characters with an unused prime
(`hε`), asked only at the addresses of the final families of the datum. Kind: definition. -/
def w6hAddrData_ofCore6RNBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6NBS8 core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6NBS8 core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      CorePrimRegularAtNBS8 core ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → CoreUnitAtNBS8 core ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction)
    -- S8 (edition 3, adb 18:12Z): the anchor data of the base-zero text at the address `0`
    (anc : letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
      ZInQ.Contrib.OneProof.Ms7Mx.S8.AncS8 (companionCoef ℓ
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin (postSupport3 D kSel ℓ h δ))) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    ZInQ.Contrib.OneProof.Ms7Mx.S8.W6hAddrDataS8 ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hadm
      (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) :=
  letI := pkg2_elliptic hadm.1
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
  ⟨fun Co Ce F hF x =>
    have hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F :=
      w6h_exists_charT_overNB (companionFactSeven_of_companionLeaf companion hodd) hS2N hF.1 serre
        cmj hadm (frobTrace3 hES ℓ)
    ((core ℓ h hadm hcf F hF.1 hc x).retarget
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData).toSlot
      (by
        have key := coordBase6_uPrim_atNBS8 core h hadm hcf hF.1 hc x (hP Co Ce F hF hF.1 hc x)
        rw [← hDp] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uP ((D ℓ h).uPrim F x) at key
        rw [← ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotS8.uP_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key)
      (by
        have hu : CoreUnitAtNBS8 core ℓ h hadm hcf F hF.1 hc x := by
          by_cases hne : (unusedAt F x).Nonempty
          · exact hε Co Ce F hF hF.1 hc x hne
          · exact coreUnitAt_of_nilNBS8 core (Finset.not_nonempty_iff_eq_empty.mp hne)
        have key := coordBase6_uTilde_atNBS8 core h hadm hcf hF.1 hc x (hP Co Ce F hF hF.1 hc x) hu
        rw [← hDt] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uT ((D ℓ h).uTilde F x) at key
        rw [← ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotS8.uT_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key), anc⟩

end Addr

end ZInQ.Contrib.OneProof.Ms7E6
