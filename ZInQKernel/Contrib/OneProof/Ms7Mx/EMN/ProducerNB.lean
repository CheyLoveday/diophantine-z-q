import ZInQKernel.Contrib.OneProof.Ms7Mx.EMN.Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_CCLIQ_Core

/-!
# Edition D copy of lane (c)'s `Ms7Mx.EMN.Producer`: the core family with the empty-support models PROVED

Generated mechanically from lane (c)'s module (route C, tex 4153, 4157–4175, 4391–4406,
4444–4445): its declarations over edition B's copies of the core producer (`CoreFamily6NB`,
`coreMDKNB`, `CCLIQ.CoreInputsMS77GNB`, …) and the narrowed binders `G3b.SerreSL2At`,
`BCNB.OddModular`, `BCNB.ModularNewformOdd` and `CharOverNB … hadm`, each renamed with the suffix
`NB`; every other line verbatim.
-/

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
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot CoreFamily6NB idxDataK NoChainCore
  coreCoefK coreCharKNB coreHrkKNB corePIKNB coreMDKNB)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2NNB producer_hNNB)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 noChainPresOf coreNCINB ncPrints hsplitProvedNB)
open ZInQ.Contrib.OneProof.Ms7E10 (AddrStepGap chainGapOf)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CCLG cclAt noChainProducerGNB CoreInputsMS77GNB)

attribute [local instance] Classical.propDecidable

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}

/-! ### The models and the restricted model data of a core -/

/-- **The empty-support models of a core on a set in the ultrafilter** (tex 4391–4406,
4444–4445): the chosen witness of `nonempty_emptyModelsOn` at the core presentation and its model
data, with `k < 0` from the companion fact and the splitting of the moving primes
`Ms7Mx.E9.hsplitProvedNB`. Definition. -/
def coreEMNB (milne : MilneADT_I_2_8) (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    letI := pkg2_elliptic hadm.1
    EmptyModelsOn (corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
        hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc))
      (coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa hc hU
        (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)) :=
  letI := pkg2_elliptic hadm.1
  emptyModelsOnOf (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf.1
    (hsplitProvedNB ℓ h hadm hcf F hc) _ _

/-- **The model data of a core at the stages of its empty-support models** (tex 4444–4445):
`coreMDKNB` restricted. Definition. -/
abbrev coreMDNNB (milne : MilneADT_I_2_8) (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    letI := pkg2_elliptic hadm.1
    ModelData (corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
        hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)) famU :=
  letI := pkg2_elliptic hadm.1
  (coreEMNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU).md

/-- **The restricted model data keep the rank tuple of `coreMDKNB`.** PROVED (`rfl`). -/
theorem coreMDN_rNB (milne : MilneADT_I_2_8) (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    letI := pkg2_elliptic hadm.1
    (coreMDNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU).r =
      (coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa hc hU
        (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r :=
  rfl

/-! ### The step data and the core family -/

/-- **The step data at the restricted model data** (`CCLIQ.ChainsE10G` at `coreMDNNB`): an
`AddrStepGap` at every core address with an unused prime. Definition. -/
def ChainsE10GNNB (milne : MilneADT_I_2_8) (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel) :
    Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    AddrStepGap (corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa hc
        hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc))
      (coreMDNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU)
      (cclAt ccl ℓ h hadm hcf).cp (cclAt ccl ℓ h hadm hcf).emb (cclAt ccl ℓ h hadm hcf).κ
      (cclAt ccl ℓ h hadm hcf).print hcf (coreHrkKNB hc)

/-- **The step data from the PROVED models** (`CCLIQ.chainsE10G_of_emptyModels` at `coreMDNNB`, no
input): the models `coreEMNB`, the retention chain `Ms7Mx.addrRetentionChain` (weak) and the
closedness `Ms7Mx.providerClosed_e2` (PROVED; the retained stages are positive). Definition. -/
def chainsE10GNNB (milne : MilneADT_I_2_8) (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel) :
    ChainsE10GNNB (serre := serre) (cmj := cmj) milne bcdt hM hGD h51 h23 hlcd hloc hglob ccl :=
  fun ℓ h hadm hcf F hFa hc x hU =>
    letI := pkg2_elliptic hadm.1
    ⟨(coreEMNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU).models,
      Ms7Mx.addrRetentionChain _ _,
      Ms7Mx.providerClosed_e2
        (coreMDNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU).hpos _⟩

/-- **The core family at the restricted model data** (`CCLIQ.coreFamily6G` at `coreMDNNB`): at an
address with an unused prime the address core `addrCoreOf`, at one without the no-chain core.
The orientation `σB` is stated at `coreMDKNB` (the rank tuple is the same, `coreMDN_rNB`).
Definition. -/
def coreFamily6GNNB {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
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
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le) :
    CoreFamily6NB D₀ kSel serre cmj milne iwasawa :=
  fun ℓ h hadm hcf F hFa hc x =>
    letI := pkg2_elliptic hadm.1
    if hU : (unusedAt F x).Nonempty then
      .chain
        (addrCoreOf (corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
            hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc))
          (coreMDNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU)
          (cclAt ccl ℓ h hadm hcf).cp (cclAt ccl ℓ h hadm hcf).emb (cclAt ccl ℓ h hadm hcf).κ
          (cclAt ccl ℓ h hadm hcf).print hcf (coreHrkKNB hc)
          (chainGapOf milne iwasawa (E ℓ h hadm hcf F hFa hc x hU)) (σB ℓ h hadm hcf F hFa hc x hU))
        hU
    else
      .noChain (noChain ℓ h hadm hcf F hFa hc x (Finset.not_nonempty_iff_eq_empty.mp hU))

/-! ### The inputs and the core family -/

/-- **The inputs of the core producer, with the empty-support models PROVED** (definition, data):
the fields of `CCLIQ.CoreInputsMS77GNB` without `EM`. -/
structure CoreInputsMS77GNNB (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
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
  /-- MANUSCRIPT (tex 3705–3876): the start pairing of `C_∅` at every stage -/
  pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0)) s

variable {milne : MilneADT_I_2_8} {bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular}
  {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The core family with the empty-support models PROVED** (definition): `coreFamily6GNNB` at the
guarded data `K.ccl`, the step data `chainsE10GNNB`, the orientation `K.σB`, and the genuine
no-chain cores at the start pins `K.pins`. -/
def coreMS77NNB (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS77GNNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreFamily6NB D₀ kSel serre cmj milne iwasawa :=
  coreFamily6GNNB (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl
    (chainsE10GNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl)
    K.σB (noChainProducerGNB bcdt hM (ncPrints hGD h51 milne h23 hlcd hloc hglob) K.ccl K.pins)

/-- **The old inputs give the new ones** (`EM` forgotten). Definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ.CoreInputsMS77GNB.toN
    (K : CoreInputsMS77GNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS77GNNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl := K.ccl
  σB := K.σB
  pins := K.pins

end ZInQ.Contrib.OneProof.Ms7Mx.EMN
