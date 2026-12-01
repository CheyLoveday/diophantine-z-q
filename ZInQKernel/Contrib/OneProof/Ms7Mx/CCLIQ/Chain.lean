import ZInQKernel.Contrib.OneProof.Ms7Mx.CCLIQ.Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.ProducerProved
import ZInQKernel.Contrib.OneProof.Ms7Mx.E10

/-!
# The producer chain with the guarded Cai–Chen–Liu data

Every use of the Cai–Chen–Liu data `ccl ℓ h hadm : CCLData …` in the producer chain of the core
family (`Ms6Final.EmptyChain.coreFamily6_ofGaps`, `Ms7E10.ChainsE10`,
`Ms7Mx.chainsE10_of_emptyModels`, `Ms7Mx.E9.noChainProducer`,
`Ms71Final.Conj.coreFamily6_ofGapsMS71`) is at an index with a companion fact `hcf`. Here the
chain is restated over guarded data
`ccl : ∀ ℓ h hadm, CompanionFact … → CCLDataIQ …`, read at `hcf` through `iq_of_companionFact`
(`cclAt`), at the prints and inputs of edition MS7.1 (`producer_hS2N`, `producer_hN`,
`Ms7E11.hconj_proved`):

* `CCLG` (definition): the guarded data at every admissible index with a companion fact;
* `cclAt` (definition): the unconditional data at an index with a companion fact;
* `ChainsE10G`, `chainsE10G_of_emptyModels` (definitions): the step data and their production from
  the empty models (the retention chain `Ms7Mx.addrRetentionChain`, the closedness
  `Ms7Mx.providerClosed_e2`, as in `Ms7Mx.chainsE10_of_emptyModels`);
* `noChainProducerG` (definition): the no-chain cores (`Ms7Mx.E9.noChainCoreOf`, as in
  `Ms7Mx.E9.noChainProducer`, with `hsplit := Ms7Mx.E9.hsplitProved`);
* **`coreFamily6G`** (definition): the core family (`Ms6Final.EmptyChain.coreFamily6_ofGaps` with
  the chains `Ms7E10.chainGapOf` of the step data, as in `Ms7E10.coreFamily6_ofE10`).

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ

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
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot CoreFamily6 idxDataK NoChainCore
  coreCoefK coreCharK coreHrkK corePIK coreMDK)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 noChainPresOf coreNCI ncPrints noChainCoreOf
  hsplitProved)
open ZInQ.Contrib.OneProof.Ms7E10 (AddrStepGap chainGapOf)

attribute [local instance] Classical.propDecidable

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}

variable (D₀ kSel) in
/-- **The guarded Cai–Chen–Liu data of the core coefficients** at every admissible index with a
companion fact. Definition. -/
abbrev CCLG : Type :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CompanionFact (idxDataK D₀ kSel ℓ h).toRCData →
    CCLDataIQ (coreCoefK D₀ kSel ℓ h hadm.1)

/-- **The Cai–Chen–Liu data at an index with a companion fact** (the guard from
`iq_of_companionFact`). Definition. -/
abbrev cclAt (ccl : CCLG D₀ kSel) (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) :
    CCLData (coreCoefK D₀ kSel ℓ h hadm.1) :=
  (ccl ℓ h hadm hcf).toCCLData (iq_of_companionFact hadm.1 hcf)

/-- **The step data over the guarded data** (`Ms7E10.ChainsE10` at the prints of edition MS7.1):
an `AddrStepGap` at every core address with an unused prime. Definition. -/
def ChainsE10G (milne : MilneADT_I_2_8) (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel) :
    Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    AddrStepGap (corePIK hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa hc
        hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc))
      (coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa hc hU
        (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc))
      (cclAt ccl ℓ h hadm hcf).cp (cclAt ccl ℓ h hadm hcf).emb (cclAt ccl ℓ h hadm hcf).κ
      (cclAt ccl ℓ h hadm hcf).print hcf (coreHrkK hc)

/-- **The step data from the empty models** (`Ms7Mx.chainsE10_of_emptyModels` over the guarded
data). Definition. -/
def chainsE10G_of_emptyModels (milne : MilneADT_I_2_8) (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel)
    (EM : Ms7Mx.EmptyModelsE10 milne (h410OfGD hGD) h51 h23 hlcd hloc hglob
      (producer_hS2N bcdt D₀ kSel) (producer_hN hM) (Ms7E11.hconj_proved D₀ kSel serre cmj)) :
    ChainsE10G (serre := serre) (cmj := cmj) milne bcdt hM hGD h51 h23 hlcd hloc hglob ccl :=
  fun ℓ h hadm hcf F hFa hc x hU =>
    letI := pkg2_elliptic hadm.1
    ⟨EM ℓ h hadm hcf F hFa hc x hU, Ms7Mx.addrRetentionChain _ _,
      Ms7Mx.providerClosed_e2 (coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa hc hU
        (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).hpos _⟩

/-- **The no-chain cores over the guarded data** (`Ms7Mx.E9.noChainProducer` with
`hsplit := hsplitProved`): at every core address with `U_x = ∅` the genuine `NoChainCore` of the
retained models of `C_∅`, at the start pins `pins`. Definition. -/
def noChainProducerG (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (pr : ZInQ.Contrib.OneProof.Ms7Mx.E9.NoChainPrints) (ccl : CCLG D₀ kSel)
    (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le :=
  fun ℓ h hadm hcf F hFa hc x h0 =>
    letI := pkg2_elliptic hadm.1
    noChainCoreOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0) (cclAt ccl ℓ h hadm hcf) hcf
      (fun t => coreHrkK hc t) (pins ℓ h hadm hcf F hFa hc x h0) pr
      (hsplitProved ℓ h hadm hcf F hc) famU famU_le

/-- **The core family over the guarded data** (`Ms6Final.EmptyChain.coreFamily6_ofGaps` at the
prints of edition MS7.1, with the chains `chainGapOf` of the step data `E` and the guarded data
read at `hcf`): at an address with an unused prime the address core `addrCoreOf`, at one without
the no-chain core. Definition. -/
def coreFamily6G {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel)
    (E : ChainsE10G (serre := serre) (cmj := cmj) milne bcdt hM hGD h51 h23 hlcd hloc hglob ccl)
    (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit))
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le) :
    CoreFamily6 D₀ kSel serre cmj milne iwasawa :=
  fun ℓ h hadm hcf F hFa hc x =>
    letI := pkg2_elliptic hadm.1
    if hU : (unusedAt F x).Nonempty then
      .chain
        (addrCoreOf (corePIK hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
            hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc))
          (coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
            (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa hc hU
            (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc))
          (cclAt ccl ℓ h hadm hcf).cp (cclAt ccl ℓ h hadm hcf).emb (cclAt ccl ℓ h hadm hcf).κ
          (cclAt ccl ℓ h hadm hcf).print hcf (coreHrkK hc)
          (chainGapOf milne iwasawa (E ℓ h hadm hcf F hFa hc x hU)) (σB ℓ h hadm hcf F hFa hc x hU))
        hU
    else
      .noChain (noChain ℓ h hadm hcf F hFa hc x (Finset.not_nonempty_iff_eq_empty.mp hU))

end ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ
