import ZInQKernel.Contrib.OneProof.Ms75Final.Post
import ZInQKernel.Contrib.OneProof.Ms7Mx.RSV.Retained

/-!
# The post leaves of edition MS7.5 on `RIPrintsM`

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446), base zero (tex 4330–4376), the
clearing (Lemma 9.7, Proposition 9.8, tex 5208–5645), Proposition 9.6 (tex 4834–5205) and the
calibration (tex 3987–4141).

The parameter `riPrints : RIPrints` of `Ms75Final.PostLeavesMS75` (and of `Ms7Final.PostLeavesMS7`)
is read by no field and by no proof: `Ms7Final.PostLeavesMS7.toPostLeavesTCE` uses the fields
`clr`, `rep`, `sw`, `vL`, `hvL`, `cal` only. Here the same post leaves with
`riPrints : RIPrintsM`:

* `PostLeavesMS75M` (definition, data): the binders and fields of `Ms75Final.PostLeavesMS75`,
  binder for binder, with `riPrints : RIPrintsM`;
* `PostLeavesMS75M.clr` (PROVED): the clearing construction from the clearing inputs
  (`Ms7Mx.E3.clearingConstructionLeafE3_of_inputs`), as in `Ms75Final.PostLeavesMS75.toMS7`;
* **`PostLeavesMS75M.toPostLeavesTCE`** (PROVED): the post leaves `PostLeavesTCE ClrConstructionE3`
  of the generic assembly, by the proof of `Ms7Final.PostLeavesMS7.toPostLeavesTCE`, with base
  zero read through `Ms75Final.BaseZeroLeafE9Mx.toE9`; the explicit arguments are those of
  `p.toMS7.toPostLeavesTCE` at the old call site (`Ms75Final.RCLeavesMS75.postAt`);
* `postLeavesMS75M_of` (definition): the post leaves of edition MS7.5 give the ones here at
  `riPrintsM_of_riPrints riPrints` (every field copied), so nothing more is asked;
* `toPostLeavesTCE_fit` (PROVED): at the old call site the new consumer has the type of the old
  composite `p.toMS7.toPostLeavesTCE` (an equation between the two, by `rfl`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.RSV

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
open ZInQ.Contrib.OneProof.Ms7Final
open ZInQ.Contrib.OneProof.Ms75Final (BaseZeroLeafE9Mx PostLeavesMS75)

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves of edition MS7.5 on `RIPrintsM`** (definition, data): the binders and the
fields of `Ms75Final.PostLeavesMS75`, with `riPrints : RIPrintsM` (read by no field): the clearing
inputs (`clrIn`), base zero at chain slots with the stage comparisons built (`rep`), the selected
switching source (`sw`), the valuation `vL` of the fixed multiplier and the pinned per-address
calibration inputs (`cal`). -/
structure PostLeavesMS75M (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrintsM) (hES : EichlerShimuraReduction)
    (hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue) (B : CalibrationBookProps)
    (addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
      W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ)) :
    Type 1 where
  /-- MANUSCRIPT (Lemma 9.7, Proposition 9.8, tex 5208–5645): the clearing inputs over the slot
  package (the source, the budget (5.7) and the transport), for some budget constants -/
  clrIn : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ∃ dK hK tK : ℕ, Ms7Mx.E3.ClearingInputsE3
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (cEE serre cmj hℓ) dK hK tK
  /-- base zero at every final family at the slot of the address `0`, with the stage comparisons
  at chain slots built from the cited leaf (tex 4330–4376) -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    BaseZeroLeafE9Mx
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (companionFactSeven_of_companionLeaf companion hodd)
      (Ms7Mx.Small.levelSupport3_of_modularNewform hM) hadm
  /-- MANUSCRIPT (Proposition 9.6, tex 4976–5199): as in `PostLeavesMS7` -/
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

variable {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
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
  {hES : EichlerShimuraReduction}
  {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue} {B : CalibrationBookProps}
  {addr : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
      milne iwasawa (postSupport3 D kSel ℓ h δ)}

/-- **The clearing construction from the clearing inputs** (Lemma 9.7, Proposition 9.8), as in
`Ms75Final.PostLeavesMS75.toMS7` (`Ms7Mx.E3.clearingConstructionLeafE3_of_inputs`).
Kind: PROVED. -/
theorem PostLeavesMS75M.clr {riPrints : RIPrintsM}
    (p : PostLeavesMS75M mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr) :
    letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    Ms7E3.ClearingConstructionLeafE3
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (cEE serre cmj hℓ) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
  by
    obtain ⟨_, _, _, H⟩ := p.clrIn
    exact Ms7Mx.E3.clearingConstructionLeafE3_of_inputs H

variable (hK : KSpec kSel)

/-- **The post leaves of the assembly from `PostLeavesMS75M`** (PROVED): the proof of
`Ms7Final.PostLeavesMS7.toPostLeavesTCE`, with the clearing construction `PostLeavesMS75M.clr` and
base zero through `Ms75Final.BaseZeroLeafE9Mx.toE9`. -/
theorem PostLeavesMS75M.toPostLeavesTCE {riPrints : RIPrintsM}
    (p : PostLeavesMS75M mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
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
    base_zero := (Ms7E9.BaseZeroLeafE9.toE_w6h (BaseZeroLeafE9Mx.toE9 p.rep)).toText }

/-- **The post leaves of edition MS7.5 give the ones here** (definition): at
`riPrintsM_of_riPrints riPrints`, every field copied. -/
def postLeavesMS75M_of {riPrints : RIPrints}
    (p : PostLeavesMS75 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr) :
    PostLeavesMS75M mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW (riPrintsM_of_riPrints riPrints) hES hK1 B addr where
  clrIn := p.clrIn
  rep := p.rep
  sw := p.sw
  vL := p.vL
  hvL := p.hvL
  cal := p.cal

/-- **Fit at the old call site** (PROVED): the new consumer, on the post leaves of edition MS7.5,
has the type of the old composite `p.toMS7.toPostLeavesTCE` with the same explicit arguments. -/
theorem toPostLeavesTCE_fit {riPrints : RIPrints}
    (p : PostLeavesMS75 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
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
    (postLeavesMS75M_of p).toPostLeavesTCE hK hh oddModels hWN hW hR hB hC hθ hU milne38
        milne65 hCe hCS hTr hIn hH =
      p.toMS7.toPostLeavesTCE hK hh oddModels hWN hW hR hB hC hθ hU milne38 milne65 hCe hCS
        hTr hIn hH :=
  rfl

end Post

end ZInQ.Contrib.OneProof.Ms7Mx.RSV
