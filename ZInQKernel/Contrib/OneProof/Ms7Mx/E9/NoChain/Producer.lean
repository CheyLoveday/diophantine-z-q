import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Core
import ZInQKernel.Contrib.OneProof.Ms71Final.Conj
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Core

/-!
# The genuine no-chain cores: adapters to the producer and to `CoreGenuine9`

Manuscript `diophantine_zq.tex`, tex 4142–4155 (the unused-prime step, absent when `U_x = ∅`),
tex 3500–3702 (the moving
character), tex 3705–3876 (the start pairing), tex 4391–4451 (the retained models).

* `coreNCI` (definition): the no-chain inputs of a core address with `U_x = ∅`, from the data of
  the producer (`charNoChainInputs` at the chosen character, with the producer's `hS2N`, `hN` and
  the proved conjugation inversion);
* `ncPrints` (PROVED): the named prints of the models from those of the producer;
* **`noChainProducer`** (definition): a term of the EXACT type of the `noChain` binder of
  `Ms71Final.Conj.coreFamily6_ofGapsMS71`: at every core address with `U_x = ∅` the genuine
  `NoChainCore` of the retained models of `C_∅` (`noChainCoreOf`);
* **`coreGenuine9Of`** (definition): the genuine pins `Ms7E9.CoreGenuine9` of the core family
  `coreFamily6_ofGapsMS71 … noChainProducer …`: `PUnit` at chain slots, `noChainGenuineOf` at the
  no-chain slots.

The two inputs `hsplit` (the moving primes of the chosen character split in `K`; tex 3566, 3677:
`r` is good, hence Frobenius at `r` fixes `√k`; it carries the companion fact, which every use
has in scope) and `pins` (the start pairing of `C_∅` at every stage; tex 3705–3876, 4150) are
discharged in `NoChain/ProducerProved.lean`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField IsDedekindDomain Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms4Repair ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot CoreFamily6 idxDataK NoChainCore
  coreCoefK coreCharK coreHrkK coreFamily6_ofGaps)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (coreFamily6_ofGapsMS71 producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7E9 (CoreGenuine9 CoreSlotGenuine)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}

/-- **The no-chain inputs of a core address with `U_x = ∅`** (tex 2595–2603, 2720, 3500–3702,
4150): `charNoChainInputs` at the chosen character, with the producer's `hS2N` and `hN` and the
proved conjugation inversion. Kind: definition. -/
abbrev coreNCI (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform) (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    NoChainInputs (C := coreCoefK D₀ kSel ℓ h hadm.1) (D := (idxDataK D₀ kSel ℓ h).toRCData)
      (x := x) (coreCharK hc) :=
  letI := pkg2_elliptic hadm.1
  letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
  charNoChainInputs (coreCharK hc) (Classical.choose_spec hc).1 hcf hFa
    (producer_hS2N bcdt D₀ kSel ℓ h hadm) hadm.1 (producer_hN hM ℓ hadm) h0
    (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)

/-- The named prints of the models, from those of the producer. Kind: PROVED. -/
theorem ncPrints (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex) (milne : MilneADT_I_2_8)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) :
    NoChainPrints :=
  ⟨h410OfGD hGD, h51, milne, h23, hlcd, hloc, hglob⟩

/-- **The genuine no-chain cores**, of the EXACT type of the `noChain` binder of
`Ms71Final.Conj.coreFamily6_ofGapsMS71` (tex 4150, 4391–4451): at every core address with
`U_x = ∅` the `NoChainCore` of the retained models of `C_∅`. Inputs: the producer's prints and
Cai–Chen–Liu data (the local count is the tree's proved Mattuck theorem), and the inputs
`hsplit` and `pins` (discharged in `NoChain/ProducerProved.lean`).
Kind: definition. -/
def noChainProducer (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform) (pr : NoChainPrints)
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
    (hsplit : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingPrimesSplit (coreCharK hc).toFamily)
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
    noChainCoreOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0) (ccl ℓ h hadm) hcf
      (fun t => coreHrkK hc t) (pins ℓ h hadm hcf F hFa hc x h0) pr (hsplit ℓ h hadm hcf F hc)
      famU famU_le

/-- **The genuine pins of the core family with the genuine no-chain cores** (tex 4150,
4391–4451): `Ms7E9.CoreGenuine9` of `coreFamily6_ofGapsMS71 … (noChainProducer …)`, with
`noChainGenuineOf` at every no-chain slot. Kind: definition. -/
def coreGenuine9Of {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
    (E : ZInQ.Contrib.OneProof.Ms7E10.ChainsE10 milne
      (h410OfGD hGD) h51 h23 hlcd hloc hglob (producer_hS2N bcdt D₀ kSel) (producer_hN hM) ccl
      (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj))
    (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
          hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 0)
          ⊕ Unit) ⊕
        Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
          hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r
          2) ≃
      Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
          hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 1)
          ⊕
        (Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
          hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r
          3) ⊕ Unit))
    (hsplit : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingPrimesSplit (coreCharK hc).toFamily)
    (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s) :
    CoreGenuine9 (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob
      ccl E σB (noChainProducer bcdt hM (ncPrints hGD h51 milne h23 hlcd hloc hglob) ccl hsplit
        pins)) := by
  intro ℓ h hadm hcf F hFa hc x
  letI := pkg2_elliptic hadm.1
  by_cases hU : (unusedAt F x).Nonempty
  · unfold coreFamily6_ofGapsMS71 ZInQ.Contrib.OneProof.Ms7Final.Conj.coreFamily6_ofGapsMS7
      ZInQ.Contrib.OneProof.Ms7E10.coreFamily6_ofE10 coreFamily6_ofGaps
    simp only [hU, ↓reduceDIte]
    exact PUnit.unit
  · unfold coreFamily6_ofGapsMS71 ZInQ.Contrib.OneProof.Ms7Final.Conj.coreFamily6_ofGapsMS7
      ZInQ.Contrib.OneProof.Ms7E10.coreFamily6_ofE10 coreFamily6_ofGaps
    simp only [hU, ↓reduceDIte]
    exact noChainGenuineOf _ _ _ _ _ _ _ _ _

end ZInQ.Contrib.OneProof.Ms7Mx.E9
