import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.AsmProducer
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.DattNC

/-!
# S2 assembly, no-chain: the two remaining parts discharged

Manuscript `diophantine_zq.tex`, tex 3705–3722, 3756–3768, 3837–3872 (the start pin at a no-chain
address), on top of S2-assembly CP-A1″ (`AsmNoChain`, `AsmProducer`, add-only):

* `Asm.kappaAt` (PROVED): the non-triviality of the restricted conjugations is main's
  `E9.NoChainInputs.Cc_ne` (`conjOnSr` keeps `κ := (I.Cc s).κ`);
* `Asm.datTBOf` (definition): `Asm.DatTB I` is S2-datT's `Datt.datTB` (CP-1), with the moving
  primes' good-prime facts from the genuine family (`r_good`) and trace bounds `hTB`;
* `exists_startPin0F_D` (PROVED): CP-A1″'s `exists_startPin0F` with both discharged;
* `exists_pinsC3D` (PROVED), `headlineNoChainProducerZD` (definition): at **every** no-chain
  producer address, with no remaining part: `hsplit` is main's `E9.hsplitProvedNB` and the trace
  bounds are the producer character's `r_trace`.

Kinds: definitions; PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreHrkKNB coreCharKNB)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs NoChainPrints coreNCINB noChainPresOf)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CCLG cclAt)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (StartPin0F noChainProducerGNBVOf zL)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)

section Pin

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

omit [(Ecurve ℓ).IsElliptic] in
/-- **The non-triviality of the restricted conjugations** at a no-chain address: main's
`NoChainInputs.Cc_ne`. PROVED. -/
theorem Asm.kappaAt (I : NoChainInputs (D := D) (x := x) G) : Asm.KappaAt I :=
  fun s => I.Cc_ne s

/-- **The bound and the localized Frobenius data at a no-chain address**: S2-datT's
`Datt.datTB` on S2-OP's `DatInputs`. Definition. -/
def Asm.datTBOf (I : NoChainInputs (D := D) (x := x) G)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (hsplit : MovingPrimesSplit G.toFamily)
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (G.r s)) :
    Asm.DatTB I :=
  Datt.datTB (noChainPresOf I) (OP.DatInputs.ofNoChainInputs I hI (Asm.kappaAt I)) hsplit
    (fun s => ⟨(G.r_good s).1, (G.r_good s).2.1, (G.r_good s).2.2.1⟩) cE hTB

/-- **The faithful no-chain start pin with C3**, both remaining parts discharged. PROVED from the
counted inputs and the trace bounds. -/
theorem exists_startPin0F_D (I : NoChainInputs (D := D) (x := x) G) (pr : NoChainPrints)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign) (hcomp : CompanionFact D)
    (hsplit : MovingPrimesSplit G.toFamily) (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (L : ℤ)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators)
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (G.r s)) :
    ∃ P : StartPin0F I, P.C3Tie (tauSel (noChainPresOf I)) (zL I cd hcomp hrk L) :=
  exists_startPin0F I pr hPT hGD hML hcomp hsplit cd hrk L hI (Asm.kappaAt I)
    (Asm.datTBOf I hI hsplit cE hTB)

end Pin

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : _}
  (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
  (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
  (ccl : CCLG D₀ kSel) (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ)

/-- **The faithful pins with C3 at every no-chain producer address**, with no remaining part: the
moving primes split by main's `E9.hsplitProvedNB` and the trace bounds are the producer
character's `r_trace`. PROVED from the counted inputs. -/
theorem exists_pinsC3D (pr : NoChainPrints) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) :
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
  fun ℓ h hadm hcf F _ hc x _ =>
    letI := pkg2_elliptic hadm.1
    exists_startPin0F_D _ pr hPT hGD hML hcf (E9.hsplitProvedNB ℓ h hadm hcf F hc)
      (cclAt ccl ℓ h hadm hcf) (fun t => coreHrkKNB hc t) (Lf ℓ h F x) hI _
      (fun s => (Classical.choose hc).r_trace s)

/-- **The headline-level no-chain producer, with no remaining part**: SV1's class-generic
`noChainProducerGNBVOf` over the pins of `exists_pinsC3D`, at the C3 class `zL`. Definition. -/
def headlineNoChainProducerZD (pr : NoChainPrints) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) :=
  noChainProducerGNBVOf (cmj := cmj) bcdt hM
    (fun ℓ h hadm hcf F hFa hc x h0 =>
      letI := pkg2_elliptic hadm.1
      Classical.choose
        (exists_pinsC3D bcdt hM ccl Lf pr hPT hGD hML hI ℓ h hadm hcf F hFa hc x h0))
    (zLCycles (serre := serre) bcdt hM ccl Lf)

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
