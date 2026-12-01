import ZInQKernel.Contrib.OneProof.Ms6Final.Final
import ZInQKernel.Contrib.OneProof.Ms7E12.Kummer.CorankOne

/-!
# Adapters: the rank-one Kummer statement is no longer an input

`KummerCorankOneGlue` (tex 1098–1104) is PROVED from the Mordell–Weil print
(`kummerCorankOneGlue_of_mordellWeil`). Its consumers:

* `RCLeavesMS6.hK1_eq_of_mordellWeil`: the field `hK1` of the leaves of Theorem 5.3 is the
  proof obtained from their own field `hMW`;
* `RCLeavesE12`: the leaves of Theorem 5.3 with the field `hK1` removed (every other field
  verbatim; the post leaves read the proved statement), `RCLeavesE12.toMS6`, and
  **`restrictedConverseGenuine_of_leavesE12`**, the final theorem over these leaves.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E12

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
open ZInQ.Manuscript.RC.GenusData (GenusLeaves genusOddInstance_of_leaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Calibration (TwistTorsionUniform KcEmbeddingComparison
  KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOdd SievedConstituentInputs intrinsicData)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final

/-! ## The leaves of Theorem 5.3 -/

/-- The field `hK1` of the MS6 leaves is the proof obtained from their own Mordell–Weil field.
PROVED. -/
theorem RCLeavesMS6.hK1_eq_of_mordellWeil {Lv : GenusLeaves}
    {hWN : PrintsAnalytic.WaldspurgerNonvanishing} {hW : PrintsAnalytic.WaldspurgerCor2}
    {hR : AppE.RamseyAlgebraicModel} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG}
    {T : ℕ → ℤ → Finset ℕ} {Θ : ThetaFamG Lv D₀ C₀ T} {pins : SetupPins3G Lv D₀ C₀ T Θ}
    {serre : SerreThm3} {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    {hES : EichlerShimuraReduction} {addrF : _}
    (L : RCLeavesMS6 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF) :
    L.hK1 = kummerCorankOneGlue_of_mordellWeil L.hMW :=
  rfl

/-- **The leaves of Theorem 5.3 without the rank-one Kummer field** (definition, data): the
fields of `RCLeavesMS6` except `hK1`, verbatim; the post leaves read the PROVED
`kummerCorankOneGlue_of_mordellWeil hMW`. -/
structure RCLeavesE12 (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins3G Lv D₀ C₀ T Θ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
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
  /-- the reduced App E inputs at every admissible `ℓ`, at the normalization `C₀ ℓ hadm.1` -/
  appET3 : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
    @AppET3Inputs (Ecurve ℓ) (pre2_isElliptic hadm) (EvenUpperText.N₀ ℓ) (ms2_level Lv.P ℓ hadm)
      (C₀ ℓ hadm.1)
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
  /-- the theta rows at the guarded setup -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, ∀ hSel : SelmerCorankOne (Ecurve ℓ), ∀ h : ℤ,
    ∀ hG : IsGenusPartner ℓ h,
    Ms3OddRowLeaves Lv.P (hM3 Lv) hadm (Θ ℓ h hadm hSel hG)
      (hr3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
      (sel3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
      (@tame3P Lv D₀ C₀ T ℓ h (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
        (neZero_level Lv.P hadm.1))
  /-- the reduced (3.5) inputs at the guarded index -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    @Eq35InputsAll ℓ (pre2_isElliptic hadm)
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      riPrints (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm)
  /-- (F.3) and (3.5) on the intrinsic filter at the guarded index -/
  oddPre : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    OddPreLeaves3 ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)
  /-- the post leaves over the slot and the odd App F leaves at every `δ` that is the least
  visible depth over the intrinsic odd filter of the guarded setup -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (AppGEndpoints.DepthSet
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
        ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves)) δ →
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
      Nonempty (EmptyChain.PostLeavesMS6 mgl hadm.1 hodd hS2N c
        (oddStagedWithChoices δ (odd2_oddP Lv.P (hM3 Lv) Lv.shimuraEmbeddings
          Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves))
        (odd2_odd_BP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves
          (hB3P (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)))
        (Classical.choice hA) hkA hS (hM3 Lv) hadm Lv.P serre Lv.cmJ milne iwasawa hMW
        riPrints hES (kummerCorankOneGlue_of_mordellWeil hMW) B
        (addrF ℓ h δ hadm
          (idx_companionFactK_of_leaf (kSel := kSelectionG C₀ T) (D₀ := D₀) (hM3 Lv) hadm.1
            (C₀ ℓ hadm.1) (pinLstarG_Lstar _ C₀ hadm.1 h) hodd c)
          hSel hG hodd hS2N c)) ∧
      Nonempty (Ms3OddAppFLeavesBP (P := Lv.P) (hM := hM3 Lv) (shim := Lv.shimuraEmbeddings)
        (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecMG Lv.P C₀ T)
        (Θ ℓ h hadm hSel hG) hadm hSel ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves
        (hB3P (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)) hodd hadm.1 c
        (selOdd3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG))

/-- The MS6 leaves from the leaves without `hK1`. Kind: definition. -/
def RCLeavesE12.toMS6 {Lv : GenusLeaves}
    {hWN : PrintsAnalytic.WaldspurgerNonvanishing} {hW : PrintsAnalytic.WaldspurgerCor2}
    {hR : AppE.RamseyAlgebraicModel} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG}
    {T : ℕ → ℤ → Finset ℕ} {Θ : ThetaFamG Lv D₀ C₀ T} {pins : SetupPins3G Lv D₀ C₀ T Θ}
    {serre : SerreThm3} {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    {hES : EichlerShimuraReduction} {addrF : _}
    (L : RCLeavesE12 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF) :
    RCLeavesMS6 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF :=
  { L with hK1 := kummerCorankOneGlue_of_mordellWeil L.hMW }

/-- **Theorem 5.3 over the leaves without the rank-one Kummer field** (PROVED):
`restrictedConverseGenuine_of_leavesMS6` at `L.toMS6`. -/
theorem restrictedConverseGenuine_of_leavesE12 (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (core : EmptyChain.CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (hP : EmptyChain.CorePrimRegular6 core) (hε : EmptyChain.CoreUnitIdentity6 core)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (EmptyChain.coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3G Lv (EmptyChain.coordBase6 core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesE12 Lv hWN hW hR (EmptyChain.coordBase6 core) C₀ T Θ pins serre milne
      iwasawa hES
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        ms6_postAddr (ℓ := ℓ) (h := h) (δ := δ) Lv core
          (EmptyChain.coreRegular6_of_unit core hP hε) Θ hadm hcf hSel hG hodd hS2N c hES)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS6 Lv hBFH hWN hW hR C₀ T D₀ serre milne iwasawa hES core hP hε
    Θ pins hTa L.toMS6

end ZInQ.Contrib.OneProof.Ms7E12
