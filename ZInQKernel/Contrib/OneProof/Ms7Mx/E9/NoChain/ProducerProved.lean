import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Sat
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.MovingSplit

/-!
# The genuine no-chain cores with the split and start-pin inputs discharged

Manuscript `diophantine_zq.tex`, tex 3566, 3677 (the moving primes split), tex 3705–3876 and 4150
(the start pairing), tex 4391–4451 (the retained models).

* `hsplitProved` (PROVED): the split input of `noChainProducer`, from
  `movingPrimesSplit_coreCharK` (the moving primes of the chosen character are good, the sign of
  the square root does not matter, and `disc ℚ(√k) = k`);
* `pinsZero` (definition): the start-pin input, filled with the zero pairing (`startPin0_zero`).
  **Weak pin:** the tree's `Ms7E9.StartPairing0` admits the zero pairing, so this input carries
  no information about the manuscript's pairing `PD(−, j⁻¹c(z))`; it is satisfied, not faithful;
* **`noChainProducerP`** (definition): a term of the EXACT type of the `noChain` binder of
  `Ms71Final.Conj.coreFamily6_ofGapsMS71`, from the producer's prints and Cai–Chen–Liu data and
  the local count alone (no `hsplit`, no `pins` binder);
* **`coreGenuine9OfP`** (definition): `Ms7E9.CoreGenuine9` of the core family with these cores.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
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
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (NoChainCore coreCoefK coreCharK idxDataK)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (coreFamily6_ofGapsMS71 producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7E9 (CoreGenuine9)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}

/-- **The split input, PROVED** (tex 3566, 3677): every moving prime of the chosen character has
two places in `K`, from the companion fact. Kind: PROVED. -/
theorem hsplitProved : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
    MovingPrimesSplit (coreCharK hc).toFamily :=
  fun _ _ _ hcf _ hc => movingPrimesSplit_coreCharK hcf hc

/-- **The start-pin input, with the zero pairing** (tex 3705–3876, 4150). **Weak:** the tree's
start pairing admits the zero pairing, so this is a satisfying instance, not the manuscript's
pairing. Kind: definition. -/
def pinsZero (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s :=
  fun _ _ hadm _ _ _ _ _ _ =>
    letI := pkg2_elliptic hadm.1
    fun s => startPin0_zero _ s

/-- **The genuine no-chain cores with `hsplit` and `pins` discharged**, of the EXACT type of the
`noChain` binder of `Ms71Final.Conj.coreFamily6_ofGapsMS71` (tex 4150, 4391–4451). Kind:
definition. -/
def noChainProducerP (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform) (pr : NoChainPrints)
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1)) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le :=
  noChainProducer bcdt hM pr ccl hsplitProved (pinsZero bcdt hM)

/-- **The genuine pins of the core family with the cores of `noChainProducerP`** (tex 4150,
4391–4451). Kind: definition. -/
def coreGenuine9OfP {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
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
          3) ⊕ Unit)) :
    CoreGenuine9 (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob
      ccl E σB (noChainProducerP bcdt hM (ncPrints hGD h51 milne h23 hlcd hloc hglob) ccl)) :=
  coreGenuine9Of bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB hsplitProved (pinsZero bcdt hM)

end ZInQ.Contrib.OneProof.Ms7Mx.E9
