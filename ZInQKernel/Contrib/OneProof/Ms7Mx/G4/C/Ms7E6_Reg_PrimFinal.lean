import ZInQKernel.Contrib.OneProof.Ms7E6.Reg.PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Package
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Cal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms4Final_Addr_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E6_Reg_PrimChar
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms7E6.Reg.PrimFinal`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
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
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG4)
section Addr

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
/-- **The slot address data from the cores, with regularity at the characters read** (tex
3877–3892, 4142–4194, 4385–4451): as `w6hAddrData_ofCore6`, with the core-level regularity
replaced by the regularity (`hP`) and the unit identity at the characters with an unused prime
(`hε`), asked only at the addresses of the final families of the datum. Kind: definition. -/
def w6hAddrData_ofCore6RG4 (core : CoreFamily6G4 D₀ kSel serre cmj milne iwasawa)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6G4 core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6G4 core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverG4 serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      CorePrimRegularAtG4 core ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverG4 serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → CoreUnitAtG4 core ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    W6hAddrDataEG4 ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hadm
      (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) :=
  letI := pkg2_elliptic hadm.1
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
  fun Co Ce F hF x =>
    have hc : CharOverG4 serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F :=
      w6h_exists_charT_overG4 (companionFactSeven_of_companionLeaf companion hodd) hS2N hF.1 serre
        cmj hadm (frobTrace3 hES ℓ)
    ((core ℓ h hadm hcf F hF.1 hc x).retarget
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData).toSlot
      (by
        have key := coordBase6_uPrim_atG4 core h hadm hcf hF.1 hc x (hP Co Ce F hF hF.1 hc x)
        rw [← hDp] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uP ((D ℓ h).uPrim F x) at key
        rw [← CoreSlot.uP_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key)
      (by
        have hu : CoreUnitAtG4 core ℓ h hadm hcf F hF.1 hc x := by
          by_cases hne : (unusedAt F x).Nonempty
          · exact hε Co Ce F hF hF.1 hc x hne
          · exact coreUnitAt_of_nilG4 core (Finset.not_nonempty_iff_eq_empty.mp hne)
        have key := coordBase6_uTilde_atG4 core h hadm hcf hF.1 hc x (hP Co Ce F hF hF.1 hc x) hu
        rw [← hDt] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uT ((D ℓ h).uTilde F x) at key
        rw [← CoreSlot.uT_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key)

end Addr

section Final

variable {Lv : GenusLeavesG4} {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
/-- **Regularity at `t = 0` at every character the final theorem reads** (the hypothesis of tex
4153 at the addresses `x` of the final families `F` of the final datum at every guarded index
`(ℓ, h, δ)`). Definition (a Prop). -/
def PrimRegularFinalG4 (Lv : GenusLeavesG4)
    (core : CoreFamily6G4 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3GG4 Lv (coordBase6G4 core) C₀ T) C₀ T ℓ h).withHstar h)) : Prop :=
  ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
    (_ : ((dataMG (thetaAtG4 Lv (coordBase6G4 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData.FinalFamilyAt Co Ce F)
    (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.S
      (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin)
    (hc : CharOverG4 serre Lv.cmJ hadm (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin F)
    (x : Addr F.b),
    CorePrimRegularAtG4 core ℓ h hadm hcf F hFa hc x

/-- **The unit identity at every character the final theorem reads with an unused prime**
(tex 4150–4152). Definition (a Prop). -/
def UnitFinalG4 (Lv : GenusLeavesG4)
    (core : CoreFamily6G4 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3GG4 Lv (coordBase6G4 core) C₀ T) C₀ T ℓ h).withHstar h)) : Prop :=
  ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
    (_ : ((dataMG (thetaAtG4 Lv (coordBase6G4 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData.FinalFamilyAt Co Ce F)
    (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.S
      (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin)
    (hc : CharOverG4 serre Lv.cmJ hadm (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData.kfin F)
    (x : Addr F.b),
    (unusedAt F x).Nonempty → CoreUnitAtG4 core ℓ h hadm hcf F hFa hc x

end Final

end ZInQ.Contrib.OneProof.Ms7E6
