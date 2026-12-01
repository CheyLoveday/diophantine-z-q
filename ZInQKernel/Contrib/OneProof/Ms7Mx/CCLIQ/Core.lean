import ZInQKernel.Contrib.OneProof.Ms7Mx.CCLIQ.Chain
import ZInQKernel.Contrib.OneProof.Ms75Final.WithE9

/-!
# The core family of edition MS7.7 (G2 item 1): guarded Cai–Chen–Liu data

* `CoreInputsMS77G` (data): the inputs of the core producer of edition MS7.5 with the genuine
  no-chain cores (`Ms75Final.CoreInputsMS75WithE9`), with the Cai–Chen–Liu data guarded
  (`CCLG`: the print asked only at an imaginary quadratic coefficient field of discriminant
  `≠ −3, −4`, which every index with a companion fact has, `iq_of_companionFact`) and the moving
  primes' splitting no longer an input (`Ms7Mx.E9.hsplitProved`). The start pins `pins` stay an
  explicit input;
* **`coreMS77`** (definition): the produced core family, of the codomain of `Ms75Final.coreMS75`;
* `CoreInputsMS75WithE9.toMS77G` (definition): the old inputs give the new ones (the print
  weakened to the guarded one);
* **`coreMS77_toMS77G`** (PROVED, `rfl`): at the old inputs the new producer gives exactly the
  core family of the old call site, `Ms75Final.coreMS75 iwasawa K.toCore`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreFamily6 idxDataK coreCoefK coreMDK)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 noChainPresOf coreNCI ncPrints)
open ZInQ.Contrib.OneProof.Ms75Final (CoreInputsMS75WithE9 coreMS75)

/-- **The inputs of the core producer, edition MS7.7 (G2 item 1)** (definition, data): the
fields of `Ms75Final.CoreInputsMS75WithE9` with the Cai–Chen–Liu data guarded (`CCLG`) and
without `hsplit` (PROVED, `Ms7Mx.E9.hsplitProved`). -/
structure CoreInputsMS77G (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : SerreThm3) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) : Type 1 where
  /-- PRINT (Cai–Chen–Liu, Theorem 2.15; tex 2914–2936): the coefficient data of the core
  coefficients, the print asked only over an imaginary quadratic field of discriminant `≠ −3, −4`,
  at the indices with a companion fact -/
  ccl : CCLG D₀ kSel
  /-- MANUSCRIPT (tex 4391–4406): the empty models at every retained stage of the chains -/
  EM : Ms7Mx.EmptyModelsE10 milne (h410OfGD hGD) h51 h23 hlcd hloc hglob
    (producer_hS2N bcdt D₀ kSel) (producer_hN hM) (Ms7E11.hconj_proved D₀ kSel serre cmj)
  /-- INTERFACE (tex 3877–3892): the padded index bijection of the core model -/
  σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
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
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit)
  /-- MANUSCRIPT (tex 3705–3876): the start pairing of `C_∅` at every stage -/
  pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
  {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The core family of edition MS7.7 (G2 item 1)** (definition): `coreFamily6G` at the guarded
data `K.ccl`, the step data from the empty models `K.EM`, the orientation `K.σB`, and the
genuine no-chain cores at the start pins `K.pins`. -/
def coreMS77 (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS77G D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreFamily6 D₀ kSel serre cmj milne iwasawa :=
  coreFamily6G (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl
    (chainsE10G_of_emptyModels milne bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl K.EM)
    K.σB (noChainProducerG bcdt hM (ncPrints hGD h51 milne h23 hlcd hloc hglob) K.ccl K.pins)

/-- **The old inputs give the new ones** (the print weakened to the guarded one; `hsplit`
dropped). Definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms75Final.CoreInputsMS75WithE9.toMS77G
    (K : CoreInputsMS75WithE9 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS77G D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl ℓ h hadm _ := cclToIQ (K.ccl ℓ h hadm)
  EM := K.EM
  σB := K.σB
  pins := K.pins

/-- **Fit with the old call site** (PROVED, `rfl`): at the old inputs the new producer gives
exactly the core family `Ms75Final.coreMS75 iwasawa K.toCore` of the MS7.6 headline. -/
theorem coreMS77_toMS77G (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS75WithE9 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    coreMS77 iwasawa K.toMS77G = coreMS75 iwasawa K.toCore :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ
