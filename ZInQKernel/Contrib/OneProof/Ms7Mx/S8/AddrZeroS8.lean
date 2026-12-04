import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_EMN_ProducerNB
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.AsmNoChainD

/-!
# The no-chain cores of the S8 headline, unfolded

Manuscript `diophantine_zq.tex`, the start pin at a no-chain address (tex 3705–3722, 3756–3768,
3837–3872), the common coordinate (tex 4142–4194; no chain when `U_x = ∅`, tex 4150–4153).

* **`coreMS77NNBS8_noChain`** (PROVED): at an address with no unused prime, the S8 core of the headline
  (`EMN.coreMS77NNBS8`) is the no-chain core of S2-assembly's C3-tied faithful start pin
  (`SPW.exists_pinsC3D`), built by `StartPin0F.toCoreVOf` at G-E's class `zL` with the multiplier
  `Lf ℓ h F x`.

Kind: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreHrkKNB)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (coreNCINB)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (cclAt)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zL zL_closed noChainCoreFOf)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular}
  {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The headline's S8 core at a no-chain address** is the no-chain core of S2-assembly's C3-tied
faithful start pin at G-E's class `zL` with the multiplier `Lf ℓ h F x`. PROVED. -/
theorem coreMS77NNBS8_noChain (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GNNBS8 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hML : ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    letI := pkg2_elliptic hadm.1
    Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf ℓ h hadm hcf F hFa hc x =
      ZInQ.Contrib.OneProof.Ms7Mx.SlotView.CoreSlotV2.noChain ((Classical.choose (ZInQ.Contrib.OneProof.Ms7Mx.SPW.exists_pinsC3D bcdt hM K.ccl Lf
          (Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc hglob) hPT hGD hML iwasawa ℓ h hadm hcf F
          hFa hc x h0)).toCoreVOf
        (zL (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0) (cclAt K.ccl ℓ h hadm hcf) hcf
          (fun t => coreHrkKNB hc t) (Lf ℓ h F x))
        (zL_closed (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0) (cclAt K.ccl ℓ h hadm hcf) hcf
          (fun t => coreHrkKNB hc t) (Lf ℓ h F x))
        (noChainCoreFOf (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0))) := by
  have hU : ¬ (unusedAt F x).Nonempty := by
    rw [h0]
    exact Finset.not_nonempty_empty
  unfold Ms7Mx.EMN.coreMS77NNBS8 Ms7Mx.EMN.coreFamily6GNNBS8
  split
  · exact absurd ‹(unusedAt F x).Nonempty› hU
  · rfl

end ZInQ.Contrib.OneProof.Ms7Mx.S8
