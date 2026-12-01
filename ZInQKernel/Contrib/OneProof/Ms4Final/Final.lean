import ZInQKernel.Contrib.OneProof.Ms3OddMin.FinalB
import ZInQKernel.Contrib.OneProof.Ms3AppE.FinalAdapter
import ZInQKernel.Contrib.OneProof.Ms4Final.Assembly
import ZInQKernel.Contrib.OneProof.Ms4Final.Cal
import ZInQKernel.Contrib.OneProof.Ms4Final.Even
import ZInQKernel.Contrib.OneProof.Ms4Final.Rep
import ZInQKernel.Contrib.OneProof.Ms4Final.Clr
import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.Base

/-!
# Theorem 5.3 combining every third-wave route

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603).

`restrictedConverseGenuine_of_leavesMS4` concludes `RestrictedConverseGenuine`. It runs the
add-only assembly `restrictedConverseGenuine_of_leavesBrOC` (the odd minimum `δ_o` on the
intrinsic odd filter, the calibration read as its target) over the canonical base
`base3 Lv D₀ C₀ T` and the pinned stage setups `Θ` of the interface lane, and combines:

* the interface fixes (`Ms3Interface`): the canonical base, the pinned setups, the pinned support
  `postSupport3`, the Frobenius traces from `EichlerShimuraReduction`, the corrected clearing
  predicate `ClrLeafS3`, the reduced (3.5) inputs `Eq35InputsAll` with the outer input
  `OuterPinnedLarge`, the sieved odd route and the switches on the empty chain support
  (`SwitchLeaves … false`);
* the intrinsic odd minimum (`Ms3OddMin`): `oddPre` before the minimum, no minimum statement;
* the weight-`3/2` discharges (`Ms3HalfWeight`) and the derived even data (`Ms3AddrEven`): the
  post fields `even` and `half` are no longer inputs (`ms4_postEven`, `ms4_postHalf`), from the
  two printed leaves `ThetaMultiplierLaw`, `ShimuraUnaryTheta`;
* the reduced App E (`Ms3AppE`): `appE := appEOfT3 Lv.P C₀ appET3`;
* the Lemma 8.8 stage maps (`Ms3StageMaps`): the base-zero repaired data and its pin from the
  stage inputs (`BaseZeroInputs4`), the clearing repaired data pinned to the stage models
  (`ClearingLeafS4`), and the calibration comparison `link` from the tie (`Ms4AddressInputs.tie`);
* the central calibration (`Ms3Calibration`): the central primitive model, the place dictionary
  (`ms3_rankOne`) and the per-address construction, with the faithful orders and the derived shape
  of the interface lane (`Ms4AddressInputs`, `cal3ModelLeafCoreC_of_ms4`);
* the Heegner coherence (`Ms3Coherence`, with the fixed orientation of `Ms4Final.Heegner`): no
  `hcoh` and no orientation pin (`BaseZeroInputs4.toO`, `W6hBaseZeroInputsO.toLeaf`).

* `PostLeavesMS4` (definition, data); **`PostLeavesMS4.toPostLeavesTC`** (PROVED);
* `RCLeavesMS4` (definition, data); `RCLeavesMS4.X`, `RCLeavesMS4.auxEven`,
  `RCLeavesMS4.toRCLeavesBrO` (definitions);
* **`restrictedConverseGenuine_of_leavesMS4`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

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
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevel neZero_level isElliptic_EcurveZ)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.GenuineSelmerW (hS2N_of_avoidSet_subset)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Clearing (ClrLeafS3 clrLeafS3_target)
open ZInQ.Contrib.OneProof.Ms3Calibration (PostLeavesTC TwistTorsionUniform cal3_calibrationTarget
  ms3_rankOne KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs appEOfT3)
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOdd extraRows_hSunit SievedConstituentInputs
  intrinsicData)

/-! ## The post leaves -/

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves of the combined route**, at the binders of `Ms3Interface.PostLeavesMS3`, the
book statements `B` and the address data `addr` at the pinned support (a parameter: in the
final theorem it is BUILT from the address cores, `ms4_postAddr`): the pinned clearing
leaf (`clr4`), the base-zero inputs at the fixed orientation with the repaired data from the
stage maps (`rep`), the switches on the empty chain support (`sw`), and the calibration data:
the multiplier valuation `vL ≥ 0`, the uniform torsion bound `c`, and at every address of a final
family with analytic ranks `(1, 0)` the combined per-address inputs (`cal`). The fields `even`,
`half`, `rankOne` of the earlier post leaves are no longer inputs. Kind: definition (data). -/
structure PostLeavesMS4 (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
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
      W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ)) :
    Type 1 where
  /-- the corrected clearing leaf with the Lemma 8.8 data pinned to the stage models -/
  clr4 : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ClearingLeafS4
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (cEE serre cmj hℓ)
  /-- the base-zero inputs at every final family: the fixed orientation, repaired data from the
  stage maps (`BaseZeroInputs4`) -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    SelmerCorankOneOverK ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin →
      AnalyticRank (Etw ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family,
        ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
          Nonempty (BaseZeroInputs4
            (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
              (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr) hF
            (companionFactSeven_of_companionLeaf companion hodd)
            (w6h_inputsOverCompanion Co Ce F hF))
  /-- the switching leaves of Proposition 9.6 on the empty chain support (tex 4834–5205) -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    Ms3Switches.SwitchLeaves (GenuineSelmerPackageK.toGenuineSelmerPackage
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)) false
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the uniform bound of the `2`-primary rational torsion of the twists -/
  c : ℕ
  /-- the uniform torsion bound (tex 4110–4111) -/
  hc : TwistTorsionUniform ℓ c
  /-- the combined per-address calibration inputs (tex 3987–4141) -/
  cal : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
      ∀ x : Addr F.b, ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x *
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) 0,
        Nonempty (Ms4AddressInputs
          (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
            (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr) B
          (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion
            hodd))
          vL (cEE serre cmj hℓ) (cal2_hN hM hadm)
          (w6h_packageMovingTraceBound (cal2_hN hM hadm)) w6h_packagePresentations hℓ Pr hK1 hMW
          hF x h1 h0)

/-- **The post leaves of the assembly from `PostLeavesMS4`** (PROVED), at the package `w6hPkg`
over the pinned support: the even models and the `K`-split seed from `ms4_postEven`,
`ms4_postHalf`; the clearing from `ClearingLeafS4.toS3`; base zero from
`W6hBaseZeroInputsO.toLeaf` at `BaseZeroInputs4.toO`; the regularity from the switches; the
calibration target from `cal3_calibrationTarget` at
`ms3_rankOne` and `cal3ModelLeafCoreC_of_ms4`. -/
theorem PostLeavesMS4.toPostLeavesTC {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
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
      W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ)}
    (p : PostLeavesMS4 mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr)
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
    PostLeavesTC ClrLeafS3 ((canonDataK D kSel ℓ h).withChoices h δ) :=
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
    calibration := cal3_calibrationTarget
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      (cEE serre cmj hℓ) hM hadm Pr
      (ms3_rankOne _ milne38 milne65 hCe hCS)
      (w6h_packageMovingTraceBound (cal2_hN hM hadm)) w6h_packagePresentations hMW
      (cal3ModelLeafCoreC_of_ms4 hℓ hTr hIn hH Pr hK1 hMW B p.vL p.hvL p.c p.hc p.cal)
    common_coordinate_sr := (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N
      serre cmj hℓ (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ)
      addr).toGenuineSelmerPackage.toGenuineSR
    prim_regular := (pkg2_prim_regular_of_switchPrimesRegular _
      (Ms3Switches.switchPrimesRegular_of_switchLeaves p.sw)).toHPK
    clearing := ⟨inferInstance, w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N
      serre cmj hℓ (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr,
      cEE serre cmj hℓ, p.clr4.toS3⟩
    base_zero := (W6hBaseZeroInputsO.toLeaf ⟨w6h_inputsOverCompanion,
      fun hs h0 Co Ce F hF => (p.rep hs h0 Co Ce F hF).map (·.toO)⟩).toText }

end Post

/-! ## The leaves and the theorem -/

/-- **The leaves of Theorem 5.3 combining every third-wave route**, over the canonical base
`base3 Lv D₀ C₀ T` and the pinned stage setups `Θ`: the global prints of `RCLeavesMS3b` with
`appE` replaced by the reduced App E inputs (`appET3`), the two weight-`3/2` printed leaves, the
place-dictionary statements of `rankOne`, the Frobenius, inertia and Hasse prints and the book
statements of the calibration; the rows, the (3.5) inputs and `oddPre` as in `RCLeavesMS3b`; and
at every `δ` that is the least visible depth over the intrinsic filter, `PostLeavesMS4` and the
odd App F leaves `Ms3OddAppFLeavesB`. Kind: definition (data). -/
structure RCLeavesMS4 (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3 Lv D₀ C₀ T Θ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hℓ : 0 < ℓ)
      (hodd : ¬ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
            h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ)),
      letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ
          h).rep) C₀)
        (kSelection C₀ T) ℓ h δ)
        (postSupport3_six hℓ)
      W6hAddrData ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ
            h).rep) C₀)
        (kSelection C₀ T) ℓ h δ)) : Type 1 where
  /-- PRINT: Hoffstein–Luo -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- PRINT: Mordell–Weil over number fields -/
  hMW : MordellWeilNumberFieldPrint
  /-- PRINT: the Milne and Silverman statements of the retained models (Lemma 9.1) -/
  riPrints : RIPrints
  /-- PRINT: the modular Galois representations of the constituent models -/
  mgl : ModularGaloisLeaves
  /-- PRINT: Miyake, Theorem 4.6.17 -/
  miyake : MiyakeThm4617
  /-- PRINT: Casselman's oldspace statement for principal series -/
  oldspacePS : CasselmanOldspacePS
  /-- the rank-one Kummer statement (tex 1098–1104) -/
  hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue
  /-- the reduced App E inputs at every admissible `ℓ` (`appE := appEOfT3`) -/
  appET3 : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
    @AppET3Inputs (Ecurve ℓ) (pre2_isElliptic hadm) (EvenUpperText.N₀ ℓ) (ms2_level Lv.P ℓ hadm)
      (C₀ ℓ)
  /-- PRINT (UNREAD): the theta multiplier law (Shimura 1973 §1; Serre–Stark 1977 §1) -/
  hθ : ThetaMultiplierLaw
  /-- PRINT (UNREAD): unary theta series of weight `3/2` (Shimura 1973 §2) -/
  hU : ShimuraUnaryTheta
  /-- PRINT (UNREAD): Milne ADT I.3.8 at good reduction -/
  milne38 : MilneADT_I_3_8_GoodReduction
  /-- READING (UNREAD): the fixed-level reading of Milne ADT I.6.5, at every `k` -/
  milne65 : ∀ (k : ℤ) S t, MilneADT_I_6_5_FixedLevelReading k S (curve t)
  /-- GLUE: comparison data at every embedding, at every `k` -/
  hCe : ∀ (k : ℤ) S t, KcEmbeddingComparison k S (curve t)
  /-- GLUE: bijective comparison data above every place of the support, at every `k` -/
  hCS : ∀ (k : ℤ) S t, KcPlaceComparisonS k S (curve t)
  /-- PRINT (UNREAD): the Tate trace of Frobenius (Silverman AEC V.2.3.1, VII.3.1(b)) -/
  hTr : FrobeniusTateTracePrint
  /-- PRINT (UNREAD): inertia acts trivially at good reduction (Silverman AEC VII.7.1) -/
  hIn : TateInertiaTrivialPrint
  /-- PRINT (UNREAD): the Hasse bound (Silverman AEC V.1.1) -/
  hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound
  /-- PRINT (UNREAD): the book statements of the calibration -/
  B : CalibrationBookProps
  /-- as `RCLeavesMS3b.rows` -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ,
    ∀ hG : IsGenusPartner ℓ h,
    Ms3OddRowLeaves Lv.P (hM3 Lv) hadm (Θ ℓ h) (hr3 Lv.P pins hadm.1 hG)
      (sel3 Lv.P pins hadm.1 hG) (@tame3 Lv D₀ C₀ T Θ pins ℓ h (neZero_level Lv.P hadm.1))
  /-- as `RCLeavesMS3b.eq35` -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    @Eq35InputsAll ℓ (pre2_isElliptic hadm)
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
      riPrints (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm)
  /-- as `RCLeavesMS3b.oddPre` -/
  oddPre : ∀ (ℓ : ℕ) (_ : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    OddPreLeaves3
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)
  /-- the post leaves and the odd App F leaves at every `δ` that is the least visible depth over
  the intrinsic odd filter -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (AppGEndpoints.DepthSet
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
        h).withHstar h).stages
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
        h).withHstar h).aθ θ Dd))
      (oddI_canon Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
        (base3 Lv D₀ C₀ T) C₀ T Θ
        (fun ℓ hadm hSel h hG => ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves)
        ℓ hadm hSel h hG)) δ →
    ∀ (hodd : ¬ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
        h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ))
      (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
        h).withChoices h δ).kfin = (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelection C₀ T) ℓ h),
      Nonempty (PostLeavesMS4 mgl hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd2_odd Lv.P (hM3 Lv) Lv.shimuraEmbeddings
          Lv.carayolEulerFactors Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ
          (fun ℓ hadm hSel h hG => ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves) ℓ hadm
          hSel h hG))
        (odd2_odd_B Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
          Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ
          (fun ℓ hadm hSel h hG => ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves)
          (fun ℓ _ _ h _ => hB3 pins ℓ h) ℓ hadm hSel h hG)
        (Classical.choice hA) hkA hS (hM3 Lv) hadm Lv.P serre Lv.cmJ milne iwasawa hMW
        riPrints hES hK1 B (addrF ℓ h δ hℓ hodd hS2N c)) ∧
      Nonempty (Ms3OddAppFLeavesB (P := Lv.P) (hM := hM3 Lv) (shim := Lv.shimuraEmbeddings)
        (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (D := base3 Lv D₀ C₀ T)
        (C₀ := C₀) (T := T) (Θ' := Θ) (kSpecM Lv.P C₀ T)
        (fun ℓ hadm hSel h hG => ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves)
        (fun ℓ _ _ h _ => hB3 pins ℓ h) hadm hSel hG hodd hℓ c
        (selOdd3 Lv.P pins hadm.1 hG))

variable {Lv : GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)}
  {pins : SetupPins3 Lv D₀ C₀ T Θ} {serre : SerreThm3} {milne : MilneADT_I_2_8}
  {iwasawa : IwasawaGenerators} {hES : EichlerShimuraReduction}
  {addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hℓ : 0 < ℓ)
      (hodd : ¬ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
            h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ)),
      letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ
          h).rep) C₀)
        (kSelection C₀ T) ℓ h δ)
        (postSupport3_six hℓ)
      W6hAddrData ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ
            h).rep) C₀)
        (kSelection C₀ T) ℓ h δ)}

/-- The theta-side leaves of `Odd2Leaves` from the rows (definition). -/
def RCLeavesMS4.X
    (L : RCLeavesMS4 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF) :
    ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves Lv.P (hM3 Lv) hadm.1 (Θ ℓ h) :=
  fun ℓ hadm hSel h hG => ((L.rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves

/-- The inputs of the auxiliary factor and the even upper estimate (definition): (3.2) from the
reduced App E inputs (`appEOfT3`). -/
def RCLeavesMS4.auxEven
    (L : RCLeavesMS4 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF) :
    W2fInputs (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T where
  prints := Lv.P
  modular := hM3 Lv
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := w8a_scalar32 (ms2_level Lv.P) (appEOfT3 Lv.P C₀ L.appET3)
  joint := L.mgl.carayol
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  partition := fun _ hadm h _ => partition3 Lv D₀ C₀ T Θ hadm.1 h

/-- **The leaves of the assembly from `RCLeavesMS4`** (definition): the construction of
`RCLeavesMS3b.toRCLeavesBrO`, with the post leaves `PostLeavesTC` from
`PostLeavesMS4.toPostLeavesTC` and the even models and seeds of the address leaf from
`ms4_postEven`, `ms4_postHalf`. -/
def RCLeavesMS4.toRCLeavesBrO
    (L : RCLeavesMS4 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h) :
    RCLeavesBrO Eq35LeafS3 (fun _ W => PostLeavesTC ClrLeafS3 W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := Lv.shimuraEmbeddings
  carayolEulerFactors := Lv.carayolEulerFactors
  faltingsRigidity := Lv.faltingsRigidity
  data := dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T
  pre ℓ hadm hSel h hG :=
    { stage_support := stageSupport_canonDataK
        (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀)
        (kSpecM Lv.P C₀ T) ℓ h
      aux_factor := w2f_aux_factor L.auxEven ℓ hadm hSel h hG
      even_upper := w2f_even_upper L.auxEven ℓ hadm hSel h hG
      odd_staged := ⟨odd2_odd Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ L.X ℓ hadm hSel h hG⟩
      eq35 := @Eq35InputsAll.toLeaf ℓ (pre2_isElliptic hadm) _ _ _ (L.eq35 ℓ hadm hSel h hG) }
  oddI := oddI_canon Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
    Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ L.X
  odd_sub ℓ hadm hSel h hG := oddI_canon_sub L.X hadm hSel hG
  odd_F5 ℓ hadm hSel h hG :=
    ⟨_, f5_intrinsic_at (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
      (fal := Lv.faltingsRigidity) L.X hadm hSel hG
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).δo) hadm.1
      (L.oddPre ℓ hadm hSel h hG).h33 (L.oddPre ℓ hadm hSel h hG).h35⟩
  post ℓ hadm hSel h hG δ hδ hU := by
    have hM := hM3 Lv
    have c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices
          h δ) :=
      companionLeaf_canonDataK
        (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀)
        (kSpecM Lv.P C₀ T)
        (Nonvanishing.FromRC8.hoffsteinLuo_of_curve
          (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint hM
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved))
        (Nonvanishing.FromRC8.bfhTwistSign_of_curve
          (TwistDictionary.twistedRootNumberCurve_of_print
            PrintsAnalytic.twistedFunctionalEquation_proved hM
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
          (GlueSweep.Ana.levelSupport_of_modularNewform hM))
        Lv.P.bcdt
        (fun _ hA => PrintsAnalytic.exists_rootNumber hM
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
        hadm.1 (rootNumberNode_proof Lv.P ℓ hadm hSel) hG
        ⟨odd2_odd Lv.P hM Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
          (base3 Lv D₀ C₀ T) C₀ T Θ L.X ℓ hadm hSel h hG⟩ δ
    have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ).toRCData.S :=
      hS2N_of_avoidSet_subset Lv.P.bcdt hadm.1 (avoidSet_subset_supportOfK (kSelection C₀ T) ℓ h)
    obtain ⟨hA, hkS, -⟩ := exists_selection_kSelection (C₀ := C₀) (T := T) (h := h) hadm.1
      (rootNumberNode_proof Lv.P ℓ hadm hSel) hM
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR
      (pre2_h9 Lv.P (w8a_scalar32 (ms2_level Lv.P) (appEOfT3 Lv.P C₀ L.appET3)) ℓ hadm)
      (fun p hp => avoidSet_prime p (hTa ℓ h hp))
    obtain ⟨⟨p⟩, ⟨o⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hadm.1 hS2N c hA hkS
      (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
    have hmods := oddModels_intrinsic (shim := Lv.shimuraEmbeddings)
      (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecM Lv.P C₀ T) L.X
      (fun ℓ _ _ h _ => hB3 pins ℓ h) hadm hSel hG hU hadm.1 c
      (L.oddPre ℓ hadm hSel h hG).h33 (L.oddPre ℓ hadm hSel h hG).h35 hδ
      (selOdd3 Lv.P pins hadm.1 hG) o.refsOdd o.hdata
    refine ⟨p.toPostLeavesTC (kSpecM Lv.P C₀ T) hmods hWN hW hR Lv.P.bcdt rfl L.hθ L.hU
      L.milne38 (L.milne65 _) (L.hCe _) (L.hCS _) L.hTr L.hIn L.hH, ?_⟩
    exact
      { vis := ⟨0, vis_intrinsic_at (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
          (fal := Lv.faltingsRigidity) L.X hadm hSel hG δ hadm.1⟩
        sqfree := fun _ _ hd => hd.1.2.1
        address := fun _ =>
          addressDensityLeafI_at hWN hW hR Lv.P.bcdt
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
            (GlueSweep.Ana.levelSupport_of_modularNewform hM)
            (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep)
              C₀) (kSpecM Lv.P C₀ T) hadm.1 c hU
              (oddStagedWithChoices δ (odd2_odd Lv.P hM Lv.shimuraEmbeddings
                Lv.carayolEulerFactors Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ L.X ℓ hadm
                hSel h hG))
              (odd2_odd_B Lv.P hM Lv.shimuraEmbeddings Lv.carayolEulerFactors
                Lv.faltingsRigidity (base3 Lv D₀ C₀ T) C₀ T Θ L.X (fun ℓ _ _ h _ => hB3 pins ℓ h)
                ℓ hadm hSel h hG))
            (C₀ ℓ) rfl c hU hmods
            (fun hk G => ⟨w7c_models (kSpecM Lv.P C₀ T) L.mgl hadm.1 hU c _ _
                (Classical.choice hA) hkS (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
                (ms4_postEven (kSpecM Lv.P C₀ T) L.hθ L.hU hadm.1 hU c _ _ (Classical.choice hA)
                  hkS (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)) hk G,
              w7c_kSplitSeed (kSpecM Lv.P C₀ T) L.mgl hadm.1 hU c _ _
                (Classical.choice hA) hkS (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
                (ms4_postHalf (kSpecM Lv.P C₀ T) L.hθ L.hU hadm.1 hU c _ _) hk G⟩) }

/-- **Theorem 5.3 combining every third-wave route, at given address data** (PROVED): the assembly
`restrictedConverseGenuine_of_leavesBrOC` (`δ_o` on the intrinsic odd filter, the calibration
target read directly) at `RCLeavesMS4.toRCLeavesBrO`, with (3.5) from `Eq35LeafS3.toTarget` and
the clearing target from `Ms3Clearing.clrLeafS3_target`, over the canonical base
`base3 Lv D₀ C₀ T` and the pinned stage setups `Θ`, for any address data `addrF`. -/
theorem restrictedConverseGenuine_of_leavesMS4gen (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3 Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hℓ : 0 < ℓ)
      (hodd : ¬ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
            h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ)),
      letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ
          h).rep) C₀)
        (kSelection C₀ T) ℓ h δ)
        (postSupport3_six hℓ)
      W6hAddrData ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ
          h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstar (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ
            h).rep) C₀)
        (kSelection C₀ T) ℓ h δ))
    (L : RCLeavesMS4 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrOC Lv.P (L.toRCLeavesBrO hBFH hTa)
    (fun _ _ h => Eq35LeafS3.toTarget h) (fun ℓ W h h1 => clrLeafS3_target ℓ W h h1)
    (fun _ _ h => h)

/-- **Theorem 5.3 combining every third-wave route** (PROVED): `…MS4gen` over the base data
`coordBase C₀ T core`, whose coordinates `u_prim`, `ũ` are DEFINED as the `t`-expansions of the
limit coordinates of the address cores (tex 3877–3892, 4147–4153), with the address data BUILT
from the cores (`ms4_postAddr`: the pins `hprim`, `hret`, `hnil` PROVED). The address cores
`core` and their regularity at `t = 0` (`hreg`, tex 4153–4155) replace the free coordinates and
the address input. -/
theorem restrictedConverseGenuine_of_leavesMS4 (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (core : CoreFamily C₀ T D₀ serre Lv.cmJ milne iwasawa) (hreg : CoreRegular core)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ,
      ThetaSetup ((dataM (base3 Lv (coordBase C₀ T core) C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3 Lv (coordBase C₀ T core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS4 Lv hWN hW hR (coordBase C₀ T core) C₀ T Θ pins serre milne iwasawa hES
      (fun ℓ h δ hℓ hodd hS2N c =>
        ms4_postAddr (ℓ := ℓ) (h := h) (δ := δ) Lv core hreg Θ hℓ hodd hS2N c hES)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS4gen Lv hBFH hWN hW hR (coordBase C₀ T core) C₀ T Θ pins
    hTa serre milne iwasawa hES _ L

end ZInQ.Contrib.OneProof.Ms4Final
