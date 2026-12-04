import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ProducerV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.AsmNoChain

/-!
# S2 assembly, no-chain: the pins at every producer address and the producer on `zL`

Manuscript `diophantine_zq.tex`, tex 4150 (no chain when `U_x = ∅`), tex 3705–3722,
3837–3872 (the start pin), 3843–3848 (C3).

* `Asm.PendingNC` (structure): the remaining parts at every no-chain producer address — the
  non-triviality `hκ` of the restricted conjugations (`Asm.KappaAt`; main has no lemma) and the
  bundle `⟨b, datT⟩` (S2-datT) — as explicit, named data. The old-place data are S2-OP's
  `OP.dat` / `OP.datU` (from the counted `hI : IwasawaGenerators`), the split moving primes are
  main's `E9.hsplitProvedNB` and a3-ii's functional part is its `nv2_startPin0F` (all PROVED).
* **`exists_pinsC3`** (PROVED from the named inputs): at **every** no-chain address of SV1's
  producer (`I := coreNCINB …`), a faithful pin `P : StartPin0F I` with C3 for a2's `tauSel` and
  G-E's `zL` at the multiplier `Lf ℓ h F x` (a parameter; S8 sets it). This is also the
  non-vacuity witness (rule 7) at the headline's no-chain data.
* **`zLCycles`** (definition): G-E's `zL` as closed stage classes (`SlotView.StageCycles0`).
* **`headlineNoChainProducerZ`** (definition): SV1's class-generic `noChainProducerGNBVOf` over
  the pins of `exists_pinsC3`, at the C3 class `zL` (the pin's λ is the paired functional of its C3
  class, so the core's class must be that class).

Kinds: definitions; PROVED from the named inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreCoefK coreHrkKNB coreCharKNB)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs NoChainPrints coreNCINB noChainPresOf)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CCLG cclAt)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (StartPin0F NoChainCoreV StageCycles0
  noChainProducerGNBVOf zL zL_closed)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
  (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)

/-- **The remaining parts at every no-chain producer address** (data): the non-triviality `hκ` of
the restricted conjugations (main has no lemma for it) and the bundle `⟨b, datT⟩` (S2-datT;
active places via a3-ii's `LocPlaceT.ofActive`), each of its owner's export type at the use
site. -/
structure Asm.PendingNC : Type 1 where
  /-- the non-triviality of the restricted conjugations (S2-OP's `DatInputs.ofNoChainInputs`) -/
  hκ : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅),
    letI := pkg2_elliptic hadm.1
    Asm.KappaAt (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0)
  /-- S2-datT (moving) / a3-ii (active): the bound and the localized Frobenius data -/
  bT : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅),
    letI := pkg2_elliptic hadm.1
    Asm.DatTB (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0)

variable (ccl : CCLG D₀ kSel) (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ)

/-- **The faithful pins with C3 at every no-chain producer address** (tex 3705–3722, 3837–3872,
3843–3848). Kind: PROVED from the counted inputs and the remaining parts `Q`. -/
theorem exists_pinsC3 (pr : NoChainPrints) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators)
    (Q : Asm.PendingNC (serre := serre) (cmj := cmj) (D₀ := D₀) (kSel := kSel) bcdt hM) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∃ P : StartPin0F (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0),
        P.C3Tie (tauSel (noChainPresOf (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0)))
          (zL (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0) (cclAt ccl ℓ h hadm hcf) hcf
            (fun t => coreHrkKNB hc t) (Lf ℓ h F x)) :=
  fun ℓ h hadm hcf F hFa hc x h0 =>
    letI := pkg2_elliptic hadm.1
    exists_startPin0F _ pr hPT hGD hML hcf (E9.hsplitProvedNB ℓ h hadm hcf F hc)
      (cclAt ccl ℓ h hadm hcf) (fun t => coreHrkKNB hc t) (Lf ℓ h F x) hI
      (Q.hκ ℓ h hadm hcf F hFa hc x h0) (Q.bT ℓ h hadm hcf F hFa hc x h0)

/-- **G-E's `zL` as closed stage classes** (SV1's `StageCycles0`), at every no-chain producer
address. Definition. -/
def zLCycles :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      StageCycles0 (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0) :=
  fun ℓ h hadm hcf F hFa hc x h0 =>
    letI := pkg2_elliptic hadm.1
    ⟨zL (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0) (cclAt ccl ℓ h hadm hcf) hcf
        (fun t => coreHrkKNB hc t) (Lf ℓ h F x),
      zL_closed (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0) (cclAt ccl ℓ h hadm hcf) hcf
        (fun t => coreHrkKNB hc t) (Lf ℓ h F x)⟩

/-- **The headline-level no-chain producer**: SV1's class-generic `noChainProducerGNBVOf` over
the C3-tied pins of `exists_pinsC3`, at the C3 class `zL`. Definition. -/
def headlineNoChainProducerZ (pr : NoChainPrints) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators)
    (Q : Asm.PendingNC (serre := serre) (cmj := cmj) (D₀ := D₀) (kSel := kSel) bcdt hM) :=
  noChainProducerGNBVOf bcdt hM
    (fun ℓ h hadm hcf F hFa hc x h0 =>
      letI := pkg2_elliptic hadm.1
      Classical.choose
        (exists_pinsC3 bcdt hM ccl Lf pr hPT hGD hML hI Q ℓ h hadm hcf F hFa hc x h0))
    (zLCycles bcdt hM ccl Lf)

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
