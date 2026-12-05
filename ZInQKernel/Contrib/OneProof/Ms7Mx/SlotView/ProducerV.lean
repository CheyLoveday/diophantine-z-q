import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.StartPinF
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_CCLIQ_Chain

/-!
# The no-chain producer from the faithful pins

Manuscript `diophantine_zq.tex`, tex 4150 (no chain when `U_x = ∅`), tex 4385–4451 (one
nonprincipal ultrafilter), tex 3705–3722 and 3837–3872 (the start pin).

As `Ms7Mx.CCLIQ.noChainProducerGNB`, with the no-chain core built on the faithful pin's own
retained models (`StartPin0F.toCoreV`) instead of the retained models of the per-stage pins.

* `noChainCoreFOf` (definition): the pin-free fields of the no-chain core (`Ms7Mx.E9.noChainCoreOf`'s
  `hU0`, `hprime`, `hgood`, `f`, `hf`);
* **`noChainProducerGNBV`** (definition): at every core address with `U_x = ∅`, the no-chain core
  over the faithful pin at that address.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreCoefK coreHrkKNB)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs coreNCINB nc_hprime)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CCLG cclAt)
open ZInQ.Contrib.OneProof.Ms7E9 (cx0)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (noChainPresOf)

/-- **The pin-free fields of the no-chain core** (tex 4143, 4150): no unused prime, the
graph-prime facts and the leaf Frobenius data of the empty chain, as in
`Ms7Mx.E9.noChainCoreOf`. Definition. -/
def noChainCoreFOf {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : @NoChainInputs ℓ C D F x G) : NoChainCoreF (ℓ := ℓ) C F x where
  hU0 := I.hU0
  hprime := nc_hprime I
  hgood := fun _ hq => ZInQ.Contrib.OneProof.Ms4Address.goodAt_of_admissible I.hF I.hS2N I.hN hq
  f := leafFrobΛ C F x []
  hf := leafFrob_leafFrobΛ C F x (nc_hprime I) (by rw [I.hU0]; rfl)

section Cycles

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **Closed stage classes of `C_∅`** at a no-chain presentation: a stage cycle at every stage.
Definition (data). -/
def StageCycles0 (I : @NoChainInputs ℓ C D F x G) : Type :=
  {z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1) // ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0}

/-- The tree's stage classes `E9.ncZ` as closed stage classes. Definition. -/
def ncZCycles (I : @NoChainInputs ℓ C D F x G) (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : CompanionFact D) (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) :
    StageCycles0 I :=
  ⟨ZInQ.Contrib.OneProof.Ms7Mx.E9.ncZ I cd hcomp hrk, ZInQ.Contrib.OneProof.Ms7Mx.E9.ncZ_closed I cd hcomp hrk⟩

end Cycles

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}

/-- **The no-chain cores over the guarded data, from the faithful pins** (as
`CCLIQ.noChainProducerGNB`): at every core address with `U_x = ∅`, the no-chain core over the
faithful pin `pins …` at that address, on the pin's retained models at `famU`. Definition. -/
def noChainProducerGNBV (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (ccl : CCLG D₀ kSel)
    (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      StartPin0F (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0)) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCoreV (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le :=
  fun ℓ h hadm hcf F hFa hc x h0 =>
    letI := pkg2_elliptic hadm.1
    (pins ℓ h hadm hcf F hFa hc x h0).toCoreV (cclAt ccl ℓ h hadm hcf) hcf
      (fun t => coreHrkKNB hc t) (noChainCoreFOf (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0))

/-- **The no-chain cores over the guarded data, from the faithful pins, at given stage classes**:
as `noChainProducerGNBV`, with closed stage classes `zf` of `C_∅` at every core address supplied
(a multiple of the tree's classes, say). Definition. -/
def noChainProducerGNBVOf (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      StartPin0F (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0))
    (zf : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      StageCycles0 (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0)) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCoreV (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le :=
  fun ℓ h hadm hcf F hFa hc x h0 =>
    letI := pkg2_elliptic hadm.1
    (pins ℓ h hadm hcf F hFa hc x h0).toCoreVOf (zf ℓ h hadm hcf F hFa hc x h0).1
      (zf ℓ h hadm hcf F hFa hc x h0).2
      (noChainCoreFOf (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0))

/-- **The producer at the tree's classes is the class-generic one at `E9.ncZ`.** PROVED (`rfl`). -/
theorem noChainProducerGNBV_eq (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (ccl : CCLG D₀ kSel)
    (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      StartPin0F (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0)) :
    noChainProducerGNBV bcdt hM ccl pins =
      noChainProducerGNBVOf bcdt hM pins (fun ℓ h hadm hcf F hFa hc x h0 =>
        letI := pkg2_elliptic hadm.1
        ncZCycles (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0) (cclAt ccl ℓ h hadm hcf) hcf
          (fun t => coreHrkKNB hc t)) :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
