import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Core
import ZInQKernel.Contrib.OneProof.Ms5Final.Final

/-!
# Theorem 5.3 with the central normalizations asked only at `ℓ > 0`

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603), Proposition F.2
(tex 8366–8368), Lemma `ex:arith-common-coordinate` (tex 4142–4155).

The assembly of `Ms5Final.Final` over the guarded canonical data: the family of central
normalizations is `C₀ : ∀ ℓ, 0 < ℓ → CentralNormalization (Ecurve ℓ)` (`CNG`), read only at
`ℓ > 0` (every read is at an admissible `ℓ`, so `hadm.1` supplies the guard). The address data
are those of `Ms5Final` (`W6hAddrData`); the pad-free edition is in `Ms6Final.Final`.

* `ThetaFamG`, `thetaData`, `thetaAt` (definitions); `thetaData_at`, `dataMG_thetaData_at`
  (PROVED); `SetupPins3G` (Prop); `partitionPt` (PROVED);
* `RCLeavesC0` (definition, data); `RCLeavesC0.toRCLeavesBrO` (definition);
* **`restrictedConverseGenuine_of_leavesC0gen`** (PROVED), for any address data;
* `c0_postAddr` (definition); **`restrictedConverseGenuine_of_leavesC0`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final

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
open ZInQ.Contrib.OneProof.Ms3Clearing (ClrLeafS3 clrLeafS3_target)
open ZInQ.Contrib.OneProof.Ms3Calibration (PostLeavesTC TwistTorsionUniform cal3_calibrationTarget
  ms3_rankOne KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOdd SievedConstituentInputs intrinsicData)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)

/-! ## The guarded stage setups and the bound base data -/

section Guard

variable (Lv : GenusLeaves) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ)

/-- **A family of stage setups at the indices where the text has one**, over the guarded
canonical base (definition). -/
abbrev ThetaFamG : Type 1 :=
  ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
    ThetaSetup ((dataMG (base3G Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)

open scoped Classical in
/-- **The guarded canonical base bound by the guarded setups** (definition). -/
def thetaData (Θ : ThetaFamG Lv D₀ C₀ T) : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  if hc : Adm ℓ ∧ SelmerCorankOne (Ecurve ℓ) ∧ IsGenusPartner ℓ h then
    withTheta (base3G Lv D₀ C₀ T ℓ h) (Θ ℓ h hc.1 hc.2.1 hc.2.2).rep
  else base3G Lv D₀ C₀ T ℓ h

/-- **The reduction at a guarded index** (definition). -/
abbrev thetaAt (Θ : ThetaFamG Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  thetaPt (base3G Lv D₀ C₀ T) (Θ ℓ h hadm hSel hG).rep

variable {Lv D₀ C₀ T}

/-- **At a guarded index the bound base is the reduction** (PROVED, `dite_eq_left`). -/
theorem thetaData_at (Θ : ThetaFamG Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    thetaData Lv D₀ C₀ T Θ ℓ h = thetaAt Lv D₀ C₀ T Θ hadm hSel hG ℓ h := by
  unfold thetaData
  rw [dite_eq_left ⟨hadm, hSel, hG⟩]

/-- **… and so is its canonical datum** (PROVED). -/
theorem dataMG_thetaData_at (Θ : ThetaFamG Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    dataMG (thetaData Lv D₀ C₀ T Θ) C₀ T ℓ h =
      dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h := by
  unfold dataMG canonDataK pinLstarG
  rw [thetaData_at Θ hadm hSel hG]

variable (Lv D₀ C₀ T) in
/-- **The pins of the guarded stage setups** (Prop, a specification of `Θ`; tex 8366–8368). -/
structure SetupPins3G (Θ : ThetaFamG Lv D₀ C₀ T) : Prop where
  hI : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h) (hc : Cond3G D₀ C₀ T ℓ h),
    HEq (Θ ℓ h hadm hSel hG).I
      (genusOddInstance_of_leaves Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1))
  hB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h),
    (Θ ℓ h hadm hSel hG).s.B = supportOfK (kSelectionG C₀ T) ℓ h ∪
      (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors

/-- **The partition bridge on the guarded base bound by one representative** (PROVED). -/
theorem partitionPt (r : ℕ → ℤ → ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    pre2Gap_partition ((dataMG (thetaPt (base3G Lv D₀ C₀ T) r) C₀ T ℓ h).withHstar h)
      (pre2_supportSpecG (thetaPt (base3G Lv D₀ C₀ T) r) C₀ T hℓ h) := by
  funext d
  show (if hℓ : 0 < ℓ then _ else _) = _
  simp only [hℓ, ↓reduceDIte]
  rfl

end Guard

/-! ## The leaves and the theorem -/

/-- **The leaves of Theorem 5.3 at the guarded stage setups and normalizations** (definition,
data): the fields of `Ms5Final.RCLeavesMS5` over the guarded canonical data; `appET3` at
`C₀ ℓ hadm.1`. -/
structure RCLeavesC0 (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins3G Lv D₀ C₀ T Θ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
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
      W6hAddrData ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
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
  /-- the rank-one Kummer statement (tex 1098–1104) -/
  hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue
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
  /-- the post leaves and the odd App F leaves at every `δ` that is the least visible depth over
  the intrinsic odd filter of the guarded setup -/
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
      Nonempty (PostLeavesMS4 mgl hadm.1 hodd hS2N c
        (oddStagedWithChoices δ (odd2_oddP Lv.P (hM3 Lv) Lv.shimuraEmbeddings
          Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves))
        (odd2_odd_BP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves
          (hB3P (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)))
        (Classical.choice hA) hkA hS (hM3 Lv) hadm Lv.P serre Lv.cmJ milne iwasawa hMW
        riPrints hES hK1 B
        (addrF ℓ h δ hadm
          (idx_companionFactK_of_leaf (kSel := kSelectionG C₀ T) (D₀ := D₀) (hM3 Lv) hadm.1
            (C₀ ℓ hadm.1) (pinLstarG_Lstar _ C₀ hadm.1 h) hodd c)
          hSel hG hodd hS2N c)) ∧
      Nonempty (Ms3OddAppFLeavesBP (P := Lv.P) (hM := hM3 Lv) (shim := Lv.shimuraEmbeddings)
        (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecMG Lv.P C₀ T)
        (Θ ℓ h hadm hSel hG) hadm hSel ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves
        (hB3P (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)) hodd hadm.1 c
        (selOdd3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG))

variable {Lv : GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
  {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ThetaFamG Lv D₀ C₀ T}
  {pins : SetupPins3G Lv D₀ C₀ T Θ} {serre : SerreThm3} {milne : MilneADT_I_2_8}
  {iwasawa : IwasawaGenerators} {hES : EichlerShimuraReduction}
  {addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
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
      W6hAddrData ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ)}

/-- The theta-side leaves at a guarded setup, from the rows (definition). -/
abbrev RCLeavesC0.X
    (L : RCLeavesC0 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) : Odd2Leaves Lv.P (hM3 Lv) hadm.1 (Θ ℓ h hadm hSel hG) :=
  ((L.rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves

/-- The inputs of the auxiliary factor and the even upper estimate over the guarded base bound by
one representative (definition). -/
def RCLeavesC0.auxEvenP
    (L : RCLeavesC0 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    (r : ℕ → ℤ → ℤ) : W2fInputsG (thetaPt (base3G Lv D₀ C₀ T) r) C₀ T where
  prints := Lv.P
  modular := hM3 Lv
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := w8a_scalar32G (ms2_level Lv.P) (appEOfT3G Lv.P C₀ L.appET3)
  joint := L.mgl.carayol
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  partition := fun _ hadm h _ => partitionPt r hadm.1 h

/-- **The pre leaves at a guarded index, at the reduction** (PROVED). -/
theorem RCLeavesC0.preAt
    (L : RCLeavesC0 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    PreLeavesT Eq35LeafS3
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h) :=
  { stage_support := stageSupport_canonDataK
      (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSpecMG Lv.P C₀ T) ℓ h
    aux_factor := w2f_aux_factorG (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    even_upper := w2f_even_upperG (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    odd_staged := ⟨odd2_oddP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩
    eq35 := @Eq35InputsAll.toLeaf ℓ (pre2_isElliptic hadm) _ _ _ (L.eq35 ℓ hadm hSel h hG) }

/-- **The post leaves at a guarded index, at the reduction** (PROVED). -/
theorem RCLeavesC0.postAt
    (L : RCLeavesC0 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (δ : ℤ)
    (hδ : IsLeast (AppGEndpoints.DepthSet
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG))) δ)
    (hU : ¬ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit) :
    PostLeavesTC ClrLeafS3
        ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) ∧
      IntrinsicFinalLeaves
        ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
          Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)) := by
  have hM := hM3 Lv
  have hBp : supportOfK (kSelectionG C₀ T) ℓ h ⊆ (Θ ℓ h hadm hSel hG).s.B :=
    hB3P (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
  have c : CompanionLeaf
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) :=
    companionLeaf_canonDataK
      (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSpecMG Lv.P C₀ T)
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
      ⟨odd2_oddP Lv.P hM Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
        (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩ δ
  have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S :=
    hS2N_of_avoidSet_subset Lv.P.bcdt hadm.1
      (avoidSet_subset_supportOfK (kSelectionG C₀ T) ℓ h)
  obtain ⟨hA, hkS, -⟩ := exists_selection_kSelectionG (C₀ := C₀) (T := T) (h := h) hadm.1
    (rootNumberNode_proof Lv.P ℓ hadm hSel) hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR
    (pre2_h9G C₀ Lv.P (w8a_scalar32G (ms2_level Lv.P) (appEOfT3G Lv.P C₀ L.appET3)) ℓ hadm)
    (fun p hp => avoidSet_prime p (hTa ℓ h hp))
  have hC : (C₀ ℓ hadm.1).Lstar =
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).Lstar :=
    dataMG_Lstar _ C₀ T hadm.1 h δ
  obtain ⟨⟨p⟩, ⟨o⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hS2N c hA hkS
    (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
  have hmods := oddModels_intrinsicP (shim := Lv.shimuraEmbeddings)
    (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecMG Lv.P C₀ T)
    (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp hU hadm.1 c
    (L.oddPre ℓ hadm hSel h hG).h33 (L.oddPre ℓ hadm hSel h hG).h35 hδ
    (selOdd3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG) o.refsOdd o.hdata
  refine ⟨p.toPostLeavesTC (kSpecMG Lv.P C₀ T) hmods hWN hW hR Lv.P.bcdt hC L.hθ L.hU
    L.milne38 (L.milne65 _) (L.hCe _) (L.hCS _) L.hTr L.hIn L.hH, ?_⟩
  exact
    { vis := ⟨0, vis_intrinsic_atP (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
        (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) δ
        hadm.1⟩
      sqfree := fun _ _ hd => hd.1.2.1
      address := fun _ =>
        addressDensityLeafI_at hWN hW hR Lv.P.bcdt
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
          (GlueSweep.Ana.levelSupport_of_modularNewform hM)
          (canonCoordInputsK (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
            (kSpecMG Lv.P C₀ T) hadm.1 c hU
            (oddStagedWithChoices δ (odd2_oddP Lv.P hM Lv.shimuraEmbeddings
              Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
              (L.X hadm hSel hG)))
            (odd2_odd_BP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
              Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp))
          (C₀ ℓ hadm.1) hC c hU hmods
          (fun hk G => ⟨w7c_models (kSpecMG Lv.P C₀ T) L.mgl hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
              (ms4_postEven (kSpecMG Lv.P C₀ T) L.hθ L.hU hadm.1 hU c _ _ (Classical.choice hA)
                hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)) hk G,
            w7c_kSplitSeed (kSpecMG Lv.P C₀ T) L.mgl hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
              (ms4_postHalf (kSpecMG Lv.P C₀ T) L.hθ L.hU hadm.1 hU c _ _) hk G⟩) }

/-- **The leaves of the assembly from `RCLeavesC0`** (definition): the data is the guarded
canonical datum of the base bound by the guarded setups; at every guarded index each field is the
field at the reduction, transported by `dataMG_thetaData_at`. -/
def RCLeavesC0.toRCLeavesBrO
    (L : RCLeavesC0 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h) :
    RCLeavesBrO Eq35LeafS3 (fun _ W => PostLeavesTC ClrLeafS3 W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := Lv.shimuraEmbeddings
  carayolEulerFactors := Lv.carayolEulerFactors
  faltingsRigidity := Lv.faltingsRigidity
  data := dataMG (thetaData Lv D₀ C₀ T Θ) C₀ T
  pre ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_at Θ hadm hSel hG]
    exact L.preAt hadm hSel hG
  oddI ℓ hadm hSel h hG := oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
    Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_sub ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_at Θ hadm hSel hG]
    exact oddI_canon_subP (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_F5 ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_at Θ hadm hSel hG]
    exact ⟨_, f5_intrinsic_atP (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
      (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).δo) hadm.1
      (L.oddPre ℓ hadm hSel h hG).h33 (L.oddPre ℓ hadm hSel h hG).h35⟩
  post ℓ hadm hSel h hG δ hδ hU := by
    rw [dataMG_thetaData_at Θ hadm hSel hG] at hδ hU ⊢
    exact L.postAt hBFH hTa hadm hSel hG δ hδ hU

/-- **Theorem 5.3 at the guarded stage setups and normalizations, at given address data**
(PROVED). -/
theorem restrictedConverseGenuine_of_leavesC0gen (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins3G Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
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
      W6hAddrData ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ))
    (L : RCLeavesC0 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrOC Lv.P (L.toRCLeavesBrO hBFH hTa)
    (fun _ _ h => Eq35LeafS3.toTarget h) (fun ℓ W h h1 => clrLeafS3_target ℓ W h h1)
    (fun _ _ h => h)

/-! ## The address data from the cores, and the theorem -/

section Addr

variable {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The address data at a guarded index from the cores** (definition). -/
def c0_postAddr (Lv : GenusLeaves)
    (core : CoreFamilyK (kSelectionG C₀ T) D₀ serre cmj milne iwasawa)
    (hreg : CoreRegularK core)
    (Θ : ThetaFamG Lv (coordBaseK (kSelectionG C₀ T) core) C₀ T)
    {ℓ : ℕ} {h δ : ℤ} (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK (coordBaseK (kSelectionG C₀ T) core) (kSelectionG C₀ T) ℓ
      h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
    (hodd : ¬ ((dataMG (thetaAt Lv (coordBaseK (kSelectionG C₀ T) core) C₀ T Θ hadm hSel hG)
      C₀ T ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((dataMG (thetaAt Lv (coordBaseK (kSelectionG C₀ T) core) C₀ T Θ hadm hSel hG) C₀ T ℓ
        h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((dataMG (thetaAt Lv (coordBaseK (kSelectionG C₀ T) core) C₀ T
      Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 (pinLstarG (thetaAt Lv (coordBaseK (kSelectionG C₀ T) core)
      C₀ T Θ hadm hSel hG) C₀) (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
    W6hAddrData ((dataMG (thetaAt Lv (coordBaseK (kSelectionG C₀ T) core) C₀ T Θ hadm hSel hG)
        C₀ T ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hadm.1
      (frobTrace3 hES ℓ) milne iwasawa
      (postSupport3 (pinLstarG (thetaAt Lv (coordBaseK (kSelectionG C₀ T) core) C₀ T Θ hadm hSel
        hG) C₀) (kSelectionG C₀ T) ℓ h δ) :=
  w6hAddrData_ofCoreK core hreg
    (D := pinLstarG (thetaAt Lv (coordBaseK (kSelectionG C₀ T) core) C₀ T Θ hadm hSel hG) C₀)
    rfl rfl hadm hcf hodd hS2N companion hES

end Addr

/-- **Theorem 5.3 at the guarded stage setups and normalizations, over the address cores**
(PROVED): `…C0gen` over `coordBaseK (kSelectionG C₀ T) core`, with the address data built from
the cores and the regularity of the cores from `CorePrimRegularK` and `CoreUnitIdentityK`. -/
theorem restrictedConverseGenuine_of_leavesC0 (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (core : CoreFamilyK (kSelectionG C₀ T) D₀ serre Lv.cmJ milne iwasawa)
    (hP : CorePrimRegularK core) (hε : CoreUnitIdentityK core)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (coordBaseK (kSelectionG C₀ T) core) C₀ T) C₀ T ℓ
        h).withHstar h))
    (pins : SetupPins3G Lv (coordBaseK (kSelectionG C₀ T) core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesC0 Lv hWN hW hR (coordBaseK (kSelectionG C₀ T) core) C₀ T Θ pins serre milne
      iwasawa hES
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        c0_postAddr (ℓ := ℓ) (h := h) (δ := δ) Lv core (coreRegularK_of_unit core hP hε) Θ
          hadm hcf hSel hG hodd hS2N c hES)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesC0gen Lv hBFH hWN hW hR (coordBaseK (kSelectionG C₀ T) core)
    C₀ T Θ pins hTa serre milne iwasawa hES _ L

end ZInQ.Contrib.OneProof.Ms6Final
