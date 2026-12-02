import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RepP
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
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RepP`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel CoreSlot CoreFamily6G4)

section Produced

/-- **`PkInStageSupport` at every chain slot of a core family**. Kind: definition (`Prop`). -/
def CoreFamilyPkG4 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : PrintsArith.CMjInteger} {milne : MilneADT_I_2_8}
    {iwasawa : IwasawaGenerators} (core : CoreFamily6G4 D₀ kSel serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) hcf F hFa hc x,
    letI := Ms2Final.pkg2_elliptic hadm.1
    letI := Ms2Final.pkg2_full (Ms3Interface.postSupport3 D₀ kSel ℓ h 0)
      (Ms3Interface.postSupport3_six hadm.1)
    CoreSlotPk (core ℓ h hadm hcf F hFa hc x)

/-- **The produced cores satisfy the condition**: the chain slots of `CCLIQ.coreFamily6GG4` are
`Ms4Repair.addrCoreOf I M …`, whose presentation is `stagedPresentationOf I`. Kind: PROVED. -/
theorem coreFamilyPk_coreMS77G4 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : PrintsArith.CMjInteger} {milne : MilneADT_I_2_8}
    {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA} {hM : PrintsAnalytic.ModularNewform}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.CCLIQ.CoreInputsMS77GG4 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreFamilyPkG4 (Ms7Mx.CCLIQ.coreMS77G4 iwasawa K) := by
  intro ℓ h hadm hcf F hFa hc x
  unfold Ms7Mx.CCLIQ.coreMS77G4 Ms7Mx.CCLIQ.coreFamily6GG4
  split
  · have := Ms2Final.pkg2_elliptic hadm.1
    exact Ms7Mx.E4.pkInStageSupport_stagedPresentationOf _ _
  · trivial

section AddrLemma

open ZInQ ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain ZInQ.Contrib.OneProof.Ms7E6
/-- **The address data built from a core with the condition satisfy it**, at every address
(PROVED). The binders are those of `Ms7E6.w6hAddrData_ofCore6RG4`. -/
theorem slotPk_w6hAddrData_ofCore6RG4 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (core : CoreFamily6G4 D₀ kSel serre cmj milne iwasawa) (hcore : CoreFamilyPkG4 core)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6G4 core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6G4 core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverG4 serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), CorePrimRegularAtG4 core ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverG4 serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), (unusedAt F x).Nonempty → CoreUnitAtG4 core ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    ∀ (Co Ce : ℤ) (F : Family)
      (hF : ((canonDataK D kSel ℓ h).withChoices h δ).FinalFamilyAt Co Ce F) (x : Addr F.b),
      SlotPk (w6hAddrData_ofCore6RG4 core hDp hDt hadm hcf hP hε hodd hS2N companion hES
        Co Ce F hF x) := by
  intro Co Ce F hF x
  have := pkg2_elliptic hadm.1
  exact slotPk_toSlot_retarget _ _ (hcore ℓ h hadm hcf F hF.1 _ x) _ _

/-- **The condition at the produced package of the theorem**: the package of the address data
built from the produced cores `CCLIQ.coreMS77G4 iwasawa K` (the binders of
`Ms7E6.w6hAddrData_ofCore6RG4` at that core). Kind: PROVED. -/
theorem packageSlotPk_ofCoreMS77G4 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
    {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA} {hM : PrintsAnalytic.ModularNewform}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.CCLIQ.CoreInputsMS77GG4 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6G4 (Ms7Mx.CCLIQ.coreMS77G4 iwasawa K) ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6G4 (Ms7Mx.CCLIQ.coreMS77G4 iwasawa K) ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverG4 serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), CorePrimRegularAtG4 (Ms7Mx.CCLIQ.coreMS77G4 iwasawa K) ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverG4 serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), (unusedAt F x).Nonempty →
        CoreUnitAtG4 (Ms7Mx.CCLIQ.coreMS77G4 iwasawa K) ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    PackageSlotPk (w6hPkgEG4 (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj
      hadm (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ)
      (w6hAddrData_ofCore6RG4 (Ms7Mx.CCLIQ.coreMS77G4 iwasawa K) hDp hDt hadm hcf hP hε hodd hS2N
        companion hES)) :=
  fun Co Ce F hF =>
    slotPk_w6hAddrData_ofCore6RG4 _ (coreFamilyPk_coreMS77G4 iwasawa K) hDp hDt hadm hcf hP hε hodd
      hS2N companion hES Co Ce F hF 0

end AddrLemma

end Produced

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
