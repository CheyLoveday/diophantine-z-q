import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Post
import ZInQKernel.Contrib.OneProof.Ms7E3.Callbacks
import ZInQKernel.Contrib.OneProof.Ms7Final.Switch
import ZInQKernel.Contrib.OneProof.Ms7E9.BaseZero.Leaf
import ZInQKernel.Contrib.OneProof.Ms7E5.Cal.Adapter
import ZInQKernel.Contrib.OneProof.Ms7E13.Adapter

/-!
# The post leaves of the final edition

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446), Proposition 9.6 (tex 4834–5205),
base zero (tex 4330–4376), the clearing (Lemma 9.7, Proposition 9.8, tex 5208–5645) and the
calibration (tex 3987–4141).

`PostLeavesMS7` has the binders of `Ms6Final.EmptyChain.PostLeavesMS6` and the fields:

* `clr`: the rank-correct clearing construction `Ms7E3.ClearingConstructionLeafE3` over the slot
  package (two local coordinates per new place), in place of `ClearingLeafS6` (which is empty at
  every nonempty final graph); the assembly reads it through the predicate `Ms7E3.ClrConstructionE3`
  and the callback `Ms7E3.constructionClearingCallback`;
* `rep`: base zero with MS4's derivation restored at chain slots (`Ms7E9.BaseZeroLeafE9`, read
  through `Ms7E9.BaseZeroLeafE9.toE_w6h`); the stage inverse inside it can be supplied by the disk
  splitting of Lemma 8.8 (`Ms7E4.StageDiskInput.toInverse`);
* `sw`: `SwitchInputsMS7` — the selected switching source `Ms7E2.ChosenSwitchAt` at chain slots
  (in place of the raw switching leaves, refuted at nonterminal starts) and the genuinely tied
  no-chain switching chains (`Ms7E9.NoChainSwitchLeaves9`) at no-chain slots; the assembly reads
  the generic regularity callback `Ms7E2.ms7e2_prim_regular_selected`;
* `vL`, `hvL` as before; the torsion bound `c = 4` with `hc` PROVED by elementary 2-descent
  (`Ms7E13.hc_elem`: `E_ℓ^{(d)}(ℚ)[2^∞]` has order at most `8` for `ℓ > 0`, `d ≠ 0`);
* `cal`: the per-address inputs with the central point pinned to the ring-class point
  (`Ms7E5.Cal.PinnedAddressInputs`), read through `Ms7E5.Cal.cal_of_pinned`.

* `PostLeavesMS7` (definition, data); **`PostLeavesMS7.toPostLeavesTCE`** (PROVED): the post
  leaves `PostLeavesTCE ClrConstructionE3` of the generic assembly.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Calibration (TwistTorsionUniform ms3_rankOne
  KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves of the final edition** (definition, data): at the binders of
`PostLeavesMS6`, the rank-correct clearing construction (`clr`), base zero over the slot (`rep`),
the selected switching source (`sw`), the valuation `vL` of the fixed multiplier, and the pinned
per-address calibration inputs (`cal`). -/
structure PostLeavesMS7 (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints) (serre : SerreThm3) (cmj : CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrints) (hES : EichlerShimuraReduction)
    (hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue) (B : CalibrationBookProps)
    (addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
      W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ)) :
    Type 1 where
  /-- MANUSCRIPT (Lemma 9.7, Proposition 9.8, tex 5355–5645): the rank-correct clearing
  construction over the slot package -/
  clr : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    Ms7E3.ClearingConstructionLeafE3
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (cEE serre cmj hℓ)
  /-- base zero at every final family at the slot of the address `0`: at a chain slot MS4's inputs
  over the slot's own address package (the Heegner majority orientation, the fibre stages and the
  repaired fibre derived again), at a no-chain slot the model of `C_∅` (tex 4330–4376) -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    Ms7E9.BaseZeroLeafE9
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (companionFactSeven_of_companionLeaf companion hodd)
  /-- MANUSCRIPT (Proposition 9.6, tex 4976–5194): the selected switching source at the chain
  slots and the genuinely tied no-chain switching chains at the no-chain slots -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    SwitchInputsMS7
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the per-address calibration inputs with the central point pinned to the ring-class point
  (tex 3987–4141, 2411–2416) -/
  cal : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
      ∀ x : Addr F.b, ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x *
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) 0,
        Nonempty (Ms7E5.Cal.PinnedAddressInputs
          (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
            (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr) B
          (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion
            hodd))
          vL (cEE serre cmj hℓ) (cal2_hN hM hadm)
          (w6hPkgE_movingTraceBound (cal2_hN hM hadm)) w6hPkgE_presentations hℓ Pr hK1 hMW
          hF x h1 h0)

/-- **The post leaves of the assembly from `PostLeavesMS7`** (PROVED): as
`PostLeavesMS6.toPostLeavesTCE`, with the regularity from the selected switching source
(`ms7e2_prim_regular_selected`), the clearing predicate `ClrConstructionE3` (its guards `Adm ℓ`,
`h_* ≠ 0`, ellipticity supplied), the torsion bound by elementary 2-descent
(`Ms7E13.hc_elem`, `c = 4`)
and the per-address inputs from the pinned ones (`cal_of_pinned`). -/
theorem PostLeavesMS7.toPostLeavesTCE {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
    {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
    {companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
    {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
    {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
    {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
    {hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h}
    {hM : ModularNewform} {hadm : Adm ℓ} {Pr : Prints} {serre : SerreThm3} {cmj : CMjInteger}
    {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {hMW : MordellWeilNumberFieldPrint}
    {riPrints : RIPrints} {hES : EichlerShimuraReduction}
    {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue} {B : CalibrationBookProps}
    {addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
      W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ)}
    (p : PostLeavesMS7 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr)
    (hh : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.hstar ≠ 0)
    (oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
      (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar)
    (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    (milne38 : MilneADT_I_3_8_GoodReduction)
    (milne65 : ∀ S t, MilneADT_I_6_5_FixedLevelReading
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin S (curve t))
    (hCe : ∀ S t, KcEmbeddingComparison
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin S (curve t))
    (hCS : ∀ S t, KcPlaceComparisonS
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin S (curve t))
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) :
    PostLeavesTCE Ms7E3.ClrConstructionE3 ((canonDataK D kSel ℓ h).withChoices h δ) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
  { companion := companion
    address := fun _ =>
      addressDensityLeaf_at hWN hW hR hB ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
        (GlueSweep.Ana.levelSupport_of_modularNewform hM)
        (canonCoordInputsK D hK hℓ companion hodd J hJB) C₀ hC companion hodd oddModels
        (fun hk G =>
          ⟨w7c_models hK mgl hℓ hodd companion J hJB A hkA hS
              (ms4_postEven hK hθ hU hℓ hodd companion J hJB A hkA hS) hk G,
            w7c_kSplitSeed hK mgl hℓ hodd companion J hJB A hkA hS
              (ms4_postHalf hK hθ hU hℓ hodd companion J hJB) hk G⟩)
    calibration := cal6_calibrationTarget hM hadm Pr (ms3_rankOne _ milne38 milne65 hCe hCS)
      hTr hIn hH ⟨B, p.vL, p.hvL, 4, Ms7E13.hc_elem hℓ,
        Ms7E5.Cal.cal_of_pinned p.cal⟩
    common_coordinate := w6hPkgE_toNF addr
    prim_regular := Ms7E2.ms7e2_prim_regular_selected _ (chosenSwitchInputsE_of_MS7 p.sw)
    clearing := ⟨hadm, hh, inferInstance,
      w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N
        serre cmj hℓ (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr,
      cEE serre cmj hℓ, p.clr⟩
    base_zero := (Ms7E9.BaseZeroLeafE9.toE_w6h p.rep).toText }

end Post

end ZInQ.Contrib.OneProof.Ms7Final
