import ZInQKernel.Contrib.OneProof.Ms74Final.Final
import ZInQKernel.Contrib.OneProof.Ms75Final.Eq35
import ZInQKernel.Contrib.OneProof.Ms75Final.Post
import ZInQKernel.Contrib.OneProof.Ms7E20.Global.EulerTC
import ZInQKernel.Contrib.OneProof.Ms7E24.GoodReduction.Adapters

/-!
# Theorem 5.3, edition MS7.5: the leaves

The leaves `Ms74Final.RCLeavesMS74` of edition MS7.4, with these changes:

* `hmb` is no longer asked: the level support at the primes of `3ℓ` is PROVED from the genus
  leaves (`Ms7Mx.Small.hmb3_of_genusLeaves`, through `ModularNewform`);
* `hOst` is no longer asked: Ostrowski's place from an embedding is PROVED
  (`Ms7E20.ostrowskiPlaceFromEmbedding_proof`, `Ms7E20.hLC_proof`);
* `eq35` asks `Eq35InputsMS75` (the narrowed base `E6BaseN`: the duality in degrees `3` and `0`,
  the central comparison split into the comparison on the core and the central fibre facts);
* `eq35I` asks only what its consumer reads: (3.5) on the intrinsic odd filter (`Eq35Target`);
* `p38` asks Milne ADT Prop. I.3.8 (good-reduction clause) at the completion `K_v` with the
  hypothesis of p. 26 (`Ms7E24.MilneADT_I_3_8_GoodReduction_Kv`);
* the global Euler characteristic (Milne ADT Thm I.5.1) is asked for totally complex fields only
  (`Ms7E20.MilneADT_I_5_1_tc`); with the finiteness prints `rloc`, `rglob` and the book statements
  `B` it is a parameter of the leaves, since the producer of the core family reads it too;
* the post leaves are `PostLeavesMS75` (the clearing inputs in place of the clearing
  construction; at chain slots, the stage comparisons built from the cited leaf
  `KummerUnramifiedGoodOdd`).

The book prints of Milne ADT I.2.3 and I.2.8 and the Iwasawa generators are parameters, as in
edition MS7.4.

* `RCLeavesMS75Core`, `RCLeavesMS75` (definitions, data).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevel neZero_level isElliptic_EcurveZ)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves genusOddInstance_of_leaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7
open ZInQ.Contrib.OneProof.Ms71Final (ModularGaloisLeavesE)
open ZInQ.Contrib.OneProof.Ms74Final
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

/-- **The core leaves of Theorem 5.3, edition MS7.5** (definition, data): the fields of
`Ms74Final.RCLeavesMS74Core` without `hmb` and `hOst` (PROVED), with `eq35` at `Eq35InputsMS75`,
`eq35I` at its target `Eq35Target`, `p38` at Milne ADT I.3.8 over `K_v`, and the prints `p51`
(Milne ADT I.5.1, totally complex fields), `rloc`, `rglob` and `B` as parameters. -/
structure RCLeavesMS75Core (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins74 Lv D₀ C₀ T Θ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataE
        ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ)) : Type 1 where
  /-- PRINT: Hoffstein–Luo -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- PRINT: Weil 1929, §20 (the rational virtual systems of degree 0 on an elliptic curve over a
  number field form a group of finite basis); Mordell–Weil is PROVED from it -/
  hWeil : Ms7MW.WeilBaseFinie
  /-- PRINT: Silverman AEC VII.6.3 -/
  rSV : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount.SilvermanVII_6_3
  /-- PRINT: the modular Galois representations of the constituent models, Carayol in the
  coefficient form of the print -/
  mglE : ModularGaloisLeavesE
  /-- PRINT: Miyake, Theorem 4.6.17 -/
  miyake : MiyakeThm4617
  /-- PRINT: Casselman's oldspace statement for principal series -/
  oldspacePS : CasselmanOldspacePS
  /-- (3.2) at the pinned level `3ℓ` at every admissible `ℓ`, at the normalization `C₀ ℓ hadm.1`
  (tex 1832–1844; supplied by the assembled App E theorem at `N := 3ℓ`) -/
  h3 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), Even.EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1)
  /-- PRINT (UNREAD): the theta multiplier law (Shimura 1973 §1; Serre–Stark 1977 §1) -/
  hθ : ThetaMultiplierLaw
  /-- PRINT (UNREAD): unary theta series of weight `3/2` (Shimura 1973 §2) -/
  hU : ShimuraUnaryTheta
  /-- PRINT: Milne ADT Prop. I.3.8, good-reduction clause, at the completion `K_v` with the
  hypothesis of p. 26; the consumed form is PROVED from it
  (`Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv`) -/
  p38 : Ms7E24.MilneADT_I_3_8_GoodReduction_Kv
  /-- READING (UNREAD): the fixed-level reading of Milne ADT I.6.5, at every `k` -/
  milne65 : ∀ (k : ℤ) S t, MilneADT_I_6_5_FixedLevelReading k S (curve t)
  /-- PRINT (UNREAD): inertia acts trivially at good reduction (Silverman AEC VII.7.1) -/
  hIn : TateInertiaTrivialPrint
  /-- PRINT (UNREAD): the Hasse bound (Silverman AEC V.1.1) -/
  hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound
  /-- the theta rows at the guarded setup, detection by complex points at the Hecke pair only -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, ∀ hSel : SelmerCorankOne (Ecurve ℓ), ∀ h : ℤ,
    ∀ hG : IsGenusPartner ℓ h,
    OddRowLeaves74 Lv.P (hM3 Lv) hadm (Θ ℓ h hadm hSel hG)
      (hr3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
      (sel3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
      (@tame74 Lv D₀ C₀ T ℓ h (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
        (neZero_level Lv.P hadm.1))
  /-- the reduced (3.5) inputs at the guarded index, on the narrowed base -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    @Eq35InputsMS75 ℓ (pre2_isElliptic hadm)
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (Ms7E14.riPrints_of_book B (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
        milne h23 hlcd rloc rglob rSV)
      (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm) hadm.1
  /-- (3.5) on the intrinsic odd filter at the fixed support (tex 2441–2447): the target its
  consumer `oddPreE7` reads -/
  eq35I : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    Eq35Target
      (intrinsicDataE7 ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
        (avoidSet ℓ h) (hSA (Θ ℓ h hadm hSel hG) hadm.1))

/-- **The leaves of Theorem 5.3, edition MS7.5** (definition, data): the core fields and the
narrowed post leaves `PostLeavesMS75`, read at the odd-side leaves `OddRowLeaves74.toOdd2Leaves`
and the support inclusion `hB74`. -/
structure RCLeavesMS75 (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins74 Lv D₀ C₀ T Θ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataE
        ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ)) : Type 1
    extends RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob
      p51 B hES addrF where
  /-- the narrowed post leaves over the slot and the odd App F leaves -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (AppGEndpoints.DepthSet
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
        ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik))) δ →
    ∀ (hodd : ¬ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf
        ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (Selection (C₀ ℓ hadm.1) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).kfin =
        (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelectionG C₀ T) ℓ h),
      Nonempty (PostLeavesMS75 mglE.toMGL hadm.1 hodd hS2N c
        (oddStagedWithChoices δ (odd2_oddP Lv.P (hM3 Lv) Lv.shimuraEmbeddings
          Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)))
        (odd2_odd_BP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)
          (hB74 (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)))
        (Classical.choice hA) hkA hS (hM3 Lv) hadm Lv.P serre Lv.cmJ milne iwasawa
        (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)
        (Ms7E14.riPrints_of_book B (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
          milne h23 hlcd rloc rglob rSV) hES
        (Ms7E12.kummerCorankOneGlue_of_mordellWeil
          (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)) B
        (addrF ℓ h δ hadm
          (idx_companionFactK_of_leaf (kSel := kSelectionG C₀ T) (D₀ := D₀) (hM3 Lv) hadm.1
            (C₀ ℓ hadm.1) (pinLstarG_Lstar _ C₀ hadm.1 h) hodd c)
          hSel hG hodd hS2N c)) ∧
      Nonempty (Ms3OddAppFLeavesE7 (P := Lv.P) (hM := hM3 Lv) (shim := Lv.shimuraEmbeddings)
        (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecMG Lv.P C₀ T)
        (Θ ℓ h hadm hSel hG) hadm hSel ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)
        (hB74 (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)) hodd hadm.1 c
        (selOdd3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG))

end ZInQ.Contrib.OneProof.Ms75Final
