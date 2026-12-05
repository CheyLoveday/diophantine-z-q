import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_MQ_RepPost
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms74Final_Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7Mx_CalN_PostFG

/-! Copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7Mx_MQ_RepPost` with the names
suffixed `G`: the post leaves `PostLeavesMS75MFPNBNCG` (clearing inputs over the widened source
guard) and `PostLeavesMS75MFPNBNCG.toMF`. Kinds: definitions (data). -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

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
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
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
binders and fields of `Ms7Mx.CalN.PostLeavesMS75MFNBNCG`, the division-tower print `hDT` a further
binder, and `rep` asking `BaseZeroLeafE9MxP`. -/
structure PostLeavesMS75MFPNBNCG (mgl : ModularGaloisLeaves) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstanceNC ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalizationNC (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : SelectionNC C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hadm : Adm ℓ) (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrintsM) (hES : EichlerShimuraReduction)
    (hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue) (B : CalibrationBookProps)
    (addr : letI := pkg2_elliptic hℓ.1
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
      W6hAddrDataENB ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ))
    (hDT : letI := pkg2_elliptic hℓ.1
      DivTowersAll ℓ) :
    Type 1 where
  /-- as in `PostLeavesMS75MFNBNCG` (Lemma 9.7, Proposition 9.8, tex 5208–5645) -/
  clrIn : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    ∃ dK hK tK : ℕ, Ms7Mx.E3.ClearingInputsE3G
      (w6hPkgENB (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' serre cmj hℓ) dK hK tK
  /-- base zero at every final family at the slot of the address `0`, the witnesses fixed
  (tex 4330–4376) -/
  rep : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    BaseZeroLeafE9MxP
      (w6hPkgENB (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (companionFactSeven_of_companionLeaf companion hodd)
      (Ms7Mx.Small.levelSupport3_of_modularNewformNB hM) hadm hDT
  /-- as in `PostLeavesMS75MFNBNCG` (Proposition 9.6, tex 4976–5199) -/
  sw : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    SwitchInputsMS7
      (w6hPkgENB (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- as in `PostLeavesMS75MFNBNCG` (tex 3987–4141) -/
  cal : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
      ∀ x : Addr F.b, ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x *
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) 0,
        Nonempty (Ms6AddressInputsFNB
          (w6hPkgENB (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
            (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr) B
          (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion
            hodd))
          vL (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' serre cmj hℓ) (cal2_hNNB hM hadm)
          (w6hPkgE_movingTraceBoundNB (cal2_hNNB hM hadm)) w6hPkgE_presentationsNB hℓ Pr hK1 hMW
          hF x h1 h0)

variable {mgl : ModularGaloisLeaves} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ}
  {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
    p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
  {companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
  {J : OddStagedInstanceNC ((canonDataK D kSel ℓ h).withChoices h δ)}
  {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalizationNC (Ecurve ℓ)}
  {Sold Tr : Finset ℕ} {hstar : ℤ} {A : SelectionNC C₀ Sold Tr hstar}
  {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
  {hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h}
  {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd} {hadm : Adm ℓ} {Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {hMW : MordellWeilNumberFieldPrint}
  {riPrints : RIPrintsM} {hES : EichlerShimuraReduction}
  {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue} {B : CalibrationBookProps}
  {addr : letI := pkg2_elliptic hℓ.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
    W6hAddrDataENB ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
      milne iwasawa (postSupport3 D kSel ℓ h δ)}
  {hDT : letI := pkg2_elliptic hℓ.1
    DivTowersAll ℓ}
/-- **The post leaves `PostLeavesMS75MFNBNCG` from the new ones** (definition): given the condition
`PackageSlotPk` at the package of the address data, `rep` through `BaseZeroLeafE9MxP.toMx`, every
other field copied. -/
def PostLeavesMS75MFPNBNCG.toMF
    (p : PostLeavesMS75MFPNBNCG mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr hDT)
    (hP : letI := pkg2_elliptic hℓ.1
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ.1)
      PackageSlotPk (w6hPkgENB (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)) :
    PostLeavesMS75MFNBNCG mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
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
