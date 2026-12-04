import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrZeroS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_G5_C_Ms7E6_Reg_PrimFinal

/-!
# The headline's address slot at a no-chain address

Manuscript `diophantine_zq.tex`, the common coordinate (tex 4142–4194; no chain when `U_x = ∅`,
tex 4150–4153) and the start pin at a no-chain address (tex 3705–3722, 3837–3872).

* `toSlot_retarget_noChainS8` (PROVED): a retargeted no-chain core slot is the no-chain view;
* **`w6hAddrData_slot_noChainS8`** (PROVED): at an address with no unused prime, the slot of the
  headline's address data (`w6hAddrData_ofCore6RNBS8` at `EMN.coreMS77NNBS8`) is the view of
  S2-assembly's C3-tied faithful no-chain core at G-E's class `zL` with the multiplier `Lf ℓ h F x`
  (`S8.coreMS77NNBS8_noChain`).

Kind: PROVED.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (CoreSlotV2 AddrSlotV2 NoChainCoreV zL zL_closed noChainCoreFOf)

/-- A retargeted no-chain core slot is the no-chain view. PROVED. -/
theorem toSlot_retarget_noChainS8 {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
    {D : RCData ℓ} {F : Family} {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} (A : CoreSlotV2 C D F x Ψ U hU)
    (D' : RCData ℓ) (N : NoChainCoreV C F x U hU) (hA : A = .noChain N) (p₁ p₂) :
    ∃ hp ht, (Ms7Mx.S8.CoreSlotV2.retargetS8 D' A).toSlot p₁ p₂ = AddrSlotV2.noChain (N.toView hp ht) := by
  subst hA
  exact ⟨p₁, p₂, rfl⟩

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular}
  {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The headline's address slot at a no-chain address** is the view of S2-assembly's C3-tied
faithful no-chain core at G-E's `zL` with the multiplier `Lf ℓ h F x`. PROVED. -/
theorem w6hAddrData_slot_noChainS8 (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GNNBS8 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hML : ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ) {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf) ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf) ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData) (hP hε)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit) (hS2N)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) (anc) (Co Ce : ℤ) (F : Family)
    (hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    let hc := w6h_exists_charT_overNB (companionFactSeven_of_companionLeaf companion hodd) hS2N hF.1
      serre cmj hadm (frobTrace3 hES ℓ)
    let I := Ms7Mx.E9.coreNCINB bcdt hM ℓ h hadm hcf F hF.1 hc x h0
    let cd := Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf
    ∃ hp ht, (w6hAddrData_ofCore6RNBS8 (Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf) hDp hDt hadm hcf
      hP hε hodd hS2N companion hES anc).slot Co Ce F hF x =
      AddrSlotV2.noChain (((Classical.choose (Ms7Mx.SPW.exists_pinsC3D bcdt hM K.ccl Lf
        (Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc hglob) hPT hGD hML iwasawa ℓ h hadm hcf F hF.1
        hc x h0)).toCoreVOf (zL I cd hcf (fun t => coreHrkKNB hc t) (Lf ℓ h F x))
        (zL_closed I cd hcf (fun t => coreHrkKNB hc t) (Lf ℓ h F x))
        (noChainCoreFOf I)).toView hp ht) := by
  intros
  have := pkg2_elliptic hadm.1
  have := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
  exact toSlot_retarget_noChainS8 _ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData _
    (Ms7Mx.S8.coreMS77NNBS8_noChain iwasawa K hPT hML Lf ℓ h hadm hcf F hF.1 _ x h0) _ _

end ZInQ.Contrib.OneProof.Ms7E6
