import ZInQKernel.Contrib.OneProof.Ms7Mx.EMN.ProducerNB
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_G5_C_Ms7E6_Reg_PrimFinal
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.AsmChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.AsmNoChainD

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.EMN.ProducerNB` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `S8`, with the records of the edition. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.EMN

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot CoreFamily6NBS8 idxDataK NoChainCore
  coreCoefK coreCharKNB coreHrkKNB corePIKNB coreMDKNB)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2NNB producer_hNNB)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 noChainPresOf coreNCINB ncPrints hsplitProvedNB)
open ZInQ.Contrib.OneProof.Ms7E10 (AddrStepGap chainGapOf)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CCLG cclAt noChainProducerGNB CoreInputsMS77GNB)
attribute [local instance] Classical.propDecidable
variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
/-- **The core family at the restricted model data** (`CCLIQ.coreFamily6G` at `coreMDNNB`): at an
address with an unused prime the address core `addrCoreOf`, at one without the no-chain core.
The orientation `σB` is stated at `coreMDKNB` (the rank tuple is the same, `coreMDN_rNB`).
Definition. -/
def coreFamily6GNNBS8 {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel)
    (E : ChainsE10GNNB (serre := serre) (cmj := cmj) milne bcdt hM hGD h51 h23 hlcd hloc hglob ccl)
    (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit))
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        ZInQ.Contrib.OneProof.Ms7Mx.SlotView.NoChainCoreV (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le)
    (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hML : ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ) :
    CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa :=
  fun ℓ h hadm hcf F hFa hc x =>
    letI := pkg2_elliptic hadm.1
    if hU : (unusedAt F x).Nonempty then
      -- S8 (D3): the chain core is the tied core `T.toCore` of S2's C3-tied chain pin at the tree's
      -- slot inputs (`SPW.exists_chainCoreC3`; start functional = the pin's), never a class carrier
      letI : ∀ s, Fintype (Places (coreCoefK D₀ kSel ℓ h hadm.1).K
          ((ZInQ.Contrib.OneProof.Ms7Mx.SPW.chainTextInputsOf (corePIKNB hcf
            (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa hc hU
            (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc))).textPres.S₀ s)) :=
        fun s => ((ZInQ.Contrib.OneProof.Ms7Mx.SPW.chainTextInputsOf (corePIKNB hcf
          (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa hc hU
          (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc))).textPres_S₀_finite' s).fintype
      .chain
        (Classical.choose (Classical.choose_spec
          (ZInQ.Contrib.OneProof.Ms7Mx.SPW.exists_chainCoreC3 iwasawa
            (corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
              hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc))
            (coreMDNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU)
            (cclAt ccl ℓ h hadm hcf).cp hcf (coreHrkKNB hc)
            (chainGapOf milne iwasawa (E ℓ h hadm hcf F hFa hc x hU)) (σB ℓ h hadm hcf F hFa hc x hU)
            (fun s => ((Lf ℓ h F x : ℤ) : StageRing s)) (ncPrints hGD h51 milne h23 hlcd hloc hglob)
            (ZInQ.Contrib.OneProof.Ms7Mx.E9.hsplitProvedNB ℓ h hadm hcf F hc) hPT hGD hML _
            (fun s => (Classical.choose hc).r_trace s))).2).toCore
    else
      .noChain (noChain ℓ h hadm hcf F hFa hc x (Finset.not_nonempty_iff_eq_empty.mp hU))

/-- **The inputs of the core producer, with the empty-support models PROVED** (definition, data):
the fields of `CCLIQ.CoreInputsMS77GNB` without `EM` and (S8) without the start pins `pins`. -/
structure CoreInputsMS77GNNBS8 (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) : Type 1 where
  /-- PRINT (Cai–Chen–Liu, Theorem 2.15; tex 2914–2936): the guarded coefficient data -/
  ccl : CCLG D₀ kSel
  /-- INTERFACE (tex 3877–3892): the padded index bijection of the core model -/
  σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit)

variable {milne : MilneADT_I_2_8} {bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular}
  {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}
/-- **The core family with the empty-support models PROVED** (definition): `coreFamily6GNNBS8` at the
guarded data `K.ccl`, the step data `chainsE10GNNB`, the orientation `K.σB`, and the no-chain cores
at S2-assembly's C3-tied faithful pins (S8; the start-pin input of the tree is dropped). -/
def coreMS77NNBS8 (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS77GNNBS8 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hML : ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ) :
    CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa :=
  coreFamily6GNNBS8 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl
    (chainsE10GNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl)
    K.σB
    -- S8: the no-chain cores at S2-assembly's C3-tied faithful pins (no remaining part)
    (ZInQ.Contrib.OneProof.Ms7Mx.SPW.headlineNoChainProducerZD bcdt hM K.ccl Lf
      (ncPrints hGD h51 milne h23 hlcd hloc hglob) hPT hGD hML iwasawa)
    hPT hML Lf

end ZInQ.Contrib.OneProof.Ms7Mx.EMN
