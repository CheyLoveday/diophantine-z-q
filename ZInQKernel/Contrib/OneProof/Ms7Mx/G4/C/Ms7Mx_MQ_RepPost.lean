import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RepPost
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_CCLIQ_Chain
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_E9_NoChain_Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Package
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Cal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_E9_NoChain_ProducerProved
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_E10
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms4Final_Addr_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_E9_MovingSplit
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_Small_LevelSupport
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms74Final_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_MQ_RepP
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E7_FinalS
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E11_Hconj
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E6_Reg_PrimChar
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E9_BaseZero_Leaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_CalN_PostF
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_CCLIQ_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_CalN_Post
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E7_Intrinsic_Point
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RepPost`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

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
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Final
open ZInQ.Contrib.OneProof.Ms7Mx.CalN
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM)
section PostP

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}
/-- **The post leaves with the base-zero leaf at the produced package** (definition, data): the
binders and fields of `Ms7Mx.CalN.PostLeavesMS75MFG4`, the division-tower print `hDT` a further
binder, and `rep` asking `BaseZeroLeafE9MxP`. -/
structure PostLeavesMS75MFPG4 (mgl : ModularGaloisLeaves) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrintsM) (hES : EichlerShimuraReduction)
    (hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue) (B : CalibrationBookProps)
    (addr : letI := pkg2_elliptic hℓ.1
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
      W6hAddrDataEG4 ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ))
    (hDT : letI := pkg2_elliptic hℓ.1
      DivTowersAll ℓ) :
    Type 1 where
  /-- as in `PostLeavesMS75MFG4` (Lemma 9.7, Proposition 9.8, tex 5208–5645) -/
  clrIn : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    ∃ dK hK tK : ℕ, Ms7Mx.E3.ClearingInputsE3
      (w6hPkgEG4 (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' serre cmj hℓ) dK hK tK
  /-- base zero at every final family at the slot of the address `0`, the witnesses fixed
  (tex 4330–4376) -/
  rep : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    BaseZeroLeafE9MxP
      (w6hPkgEG4 (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (companionFactSeven_of_companionLeaf companion hodd)
      (Ms7Mx.Small.levelSupport3_of_modularNewform hM) hadm hDT
  /-- as in `PostLeavesMS75MFG4` (Proposition 9.6, tex 4976–5199) -/
  sw : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    SwitchInputsMS7
      (w6hPkgEG4 (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- as in `PostLeavesMS75MFG4` (tex 3987–4141) -/
  cal : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
      ∀ x : Addr F.b, ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x *
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) 0,
        Nonempty (Ms6AddressInputsF
          (w6hPkgEG4 (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
            (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr) B
          (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion
            hodd))
          vL (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' serre cmj hℓ) (cal2_hN hM hadm)
          (w6hPkgE_movingTraceBoundG4 (cal2_hN hM hadm)) w6hPkgE_presentationsG4 hℓ.1 Pr hK1 hMW
          hF x h1 h0)

variable {mgl : ModularGaloisLeaves} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ}
  {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
    p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
  {companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
  {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
  {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
  {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
  {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
  {hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h}
  {hM : ModularNewform} {hadm : Adm ℓ} {Pr : Prints} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {hMW : MordellWeilNumberFieldPrint}
  {riPrints : RIPrintsM} {hES : EichlerShimuraReduction}
  {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue} {B : CalibrationBookProps}
  {addr : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    W6hAddrDataEG4 ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
      milne iwasawa (postSupport3 D kSel ℓ h δ)}
  {hDT : letI := pkg2_elliptic hℓ.1
    DivTowersAll ℓ}
/-- **The post leaves `PostLeavesMS75MFG4` from the new ones** (definition): given the condition
`PackageSlotPk` at the package of the address data, `rep` through `BaseZeroLeafE9MxP.toMx`, every
other field copied. -/
def PostLeavesMS75MFPG4.toMF
    (p : PostLeavesMS75MFPG4 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr hDT)
    (hP : letI := pkg2_elliptic hℓ.1
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
      PackageSlotPk (w6hPkgEG4 (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)) :
    PostLeavesMS75MFG4 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr where
  clrIn := p.clrIn
  rep :=
    letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    BaseZeroLeafE9MxP.toMx hP p.rep
  sw := p.sw
  vL := p.vL
  hvL := p.hvL
  cal := p.cal

end PostP

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
