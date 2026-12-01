import ZInQKernel.Contrib.OneProof.Ms4Final.Final
import ZInQKernel.Contrib.OneProof.Ms5Final.ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms5Final.Core

/-!
# Theorem 5.3 with the stage setups and the address cores asked only where the text has them

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603), Proposition F.2
(tex 8366–8368), Lemma `ex:arith-common-coordinate` (tex 4142–4155).

The stage setups are a family `Θ ℓ h hadm hSel hG` over the admissible `ℓ` with corank-one Selmer
group and the genus partners `h`: a setup carries a genus instance, which needs `E_ℓ` elliptic and
`h_* < 0`, so a family over every `ℓ` and `h` would be empty. The base data bound by `Θ` is
`thetaData`: at those indices `withTheta (base3 …) (Θ …).rep`, elsewhere `base3 …`
(`thetaData_at`, `dataM_thetaData_at`: the reduction by `dite_eq_left`). The leaves at a guarded index
are stated at that reduction (`thetaAt`).

* `ThetaFamG`, `thetaData`, `thetaAt` (definitions); `thetaData_at`, `dataM_thetaData_at`
  (PROVED);
* `SetupPins3G` (Prop): the pins `hI`, `hB` at the guarded indices;
* `RCLeavesMS5` (definition, data); `RCLeavesMS5.toRCLeavesBrO` (definition);
* **`restrictedConverseGenuine_of_leavesMS5gen`** (PROVED), for any address data;
* `ms5_postAddr` (definition): the address data from the cores of `CoreFamily5`;
* **`restrictedConverseGenuine_of_leavesMS5`** (PROVED): over `coordBase5 C₀ T core`, with the
  address data built from the cores, and the regularity input reduced to `CorePrimRegular5` and
  `CoreUnitIdentity5` (the unit identity at the addresses with an unused prime).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms5Final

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
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Clearing (ClrLeafS3 clrLeafS3_target)
open ZInQ.Contrib.OneProof.Ms3Calibration (PostLeavesTC TwistTorsionUniform cal3_calibrationTarget
  ms3_rankOne KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs appEOfT3)
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOdd SievedConstituentInputs intrinsicData)
open ZInQ.Contrib.OneProof.Ms4Final

/-! ## The guarded stage setups and the bound base data -/

section Guard

variable (Lv : GenusLeaves) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
  (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)

/-- **A family of stage setups at the indices where the text has one** (definition): at every
admissible `ℓ` with `Sel` of corank one and every genus partner `h`, a stage setup of the pre
datum of the canonical base. -/
abbrev ThetaFamG : Type 1 :=
  ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
    ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)

open scoped Classical in
/-- **The canonical base bound by the guarded setups** (definition): the theta coefficient is the
bound representative of the setup at the guarded indices; elsewhere the base is unchanged. -/
def thetaData (Θ : ThetaFamG Lv D₀ C₀ T) : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  if hc : Adm ℓ ∧ SelmerCorankOne (Ecurve ℓ) ∧ IsGenusPartner ℓ h then
    withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h hc.1 hc.2.1 hc.2.2).rep
  else base3 Lv D₀ C₀ T ℓ h

/-- **The reduction at a guarded index** (definition): the canonical base bound by the setup at
that index. -/
abbrev thetaAt (Θ : ThetaFamG Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  thetaPt (base3 Lv D₀ C₀ T) (Θ ℓ h hadm hSel hG).rep

variable {Lv D₀ C₀ T}

/-- **At a guarded index the bound base is the reduction** (PROVED, `dite_eq_left`). -/
theorem thetaData_at (Θ : ThetaFamG Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    thetaData Lv D₀ C₀ T Θ ℓ h = thetaAt Lv D₀ C₀ T Θ hadm hSel hG ℓ h := by
  unfold thetaData
  rw [dite_eq_left ⟨hadm, hSel, hG⟩]

/-- **… and so is its canonical datum** (PROVED). -/
theorem dataM_thetaData_at (Θ : ThetaFamG Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    dataM (thetaData Lv D₀ C₀ T Θ) C₀ T ℓ h =
      dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h := by
  unfold dataM canonDataK pinLstar
  rw [thetaData_at Θ hadm hSel hG]

variable (Lv D₀ C₀ T) in
/-- **The pins of the guarded stage setups** (Prop, a specification of `Θ`), at the guarded
indices: `hI`, the genus instance of the setup is the one from the printed leaves (where `Cond3`
holds); `hB`, the exclusion set of the stages is the support together with the primes of
`N φ(N)` (tex 8366–8368). -/
structure SetupPins3G (Θ : ThetaFamG Lv D₀ C₀ T) : Prop where
  hI : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h) (hc : Cond3 D₀ C₀ T ℓ h),
    HEq (Θ ℓ h hadm hSel hG).I (genusOddInstance_of_leaves Lv hc.1 (W0 D₀ C₀ T ℓ h) hc.2 (C₀ ℓ))
  hB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h),
    (Θ ℓ h hadm hSel hG).s.B = supportOfK (kSelection C₀ T) ℓ h ∪
      (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors

/-- **The partition bridge on the base bound by one representative** (PROVED; the proof of
`Ms3Interface.partition3`). -/
theorem partitionPt (r : ℕ → ℤ → ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    pre2Gap_partition ((dataM (thetaPt (base3 Lv D₀ C₀ T) r) C₀ T ℓ h).withHstar h)
      (pre2_supportSpec (thetaPt (base3 Lv D₀ C₀ T) r) C₀ T hℓ h) := by
  funext d
  show (if hℓ : 0 < ℓ then _ else _) = _
  simp only [hℓ, ↓reduceDIte]
  rfl

end Guard

/-! ## The leaves and the theorem -/

/-- **The leaves of Theorem 5.3 at the guarded stage setups** (definition, data): the fields of
`Ms4Final.RCLeavesMS4`, with the rows, the (3.5) inputs, `oddPre` and the post leaves asked at the
guarded indices, at the setup `Θ ℓ h hadm hSel hG` and its reduction `thetaAt`, and the address
data `addrF` at an admissible `ℓ` whose index datum has the companion fact. -/
structure RCLeavesMS5 (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins3G Lv D₀ C₀ T Θ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstar (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelection C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      W6hAddrData ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstar (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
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
  /-- the reduced App E inputs at every admissible `ℓ` -/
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
  /-- the theta rows at the guarded setup (as `RCLeavesMS4.rows`) -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, ∀ hSel : SelmerCorankOne (Ecurve ℓ), ∀ h : ℤ,
    ∀ hG : IsGenusPartner ℓ h,
    Ms3OddRowLeaves Lv.P (hM3 Lv) hadm (Θ ℓ h hadm hSel hG)
      (hr3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
      (sel3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
      (@tame3P Lv D₀ C₀ T ℓ h (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
        (neZero_level Lv.P hadm.1))
  /-- the reduced (3.5) inputs at the guarded index (as `RCLeavesMS4.eq35`) -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    @Eq35InputsAll ℓ (pre2_isElliptic hadm)
      ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      riPrints (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm)
  /-- (F.3) and (3.5) on the intrinsic filter at the guarded index (as `RCLeavesMS4.oddPre`) -/
  oddPre : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    OddPreLeaves3 ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)
  /-- the post leaves and the odd App F leaves at every `δ` that is the least visible depth over
  the intrinsic odd filter of the guarded setup -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (AppGEndpoints.DepthSet
      ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
        ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves)) δ →
    ∀ (hodd : ¬ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf
        ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).kfin =
        (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelection C₀ T) ℓ h),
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
          (idx_companionFact_of_leaf (C₀ := C₀) (T := T) (D₀ := D₀) (hM3 Lv) hadm.1 hodd c)
          hSel hG hodd hS2N c)) ∧
      Nonempty (Ms3OddAppFLeavesBP (P := Lv.P) (hM := hM3 Lv) (shim := Lv.shimuraEmbeddings)
        (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecM Lv.P C₀ T)
        (Θ ℓ h hadm hSel hG) hadm hSel ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves
        (hB3P (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)) hodd hadm.1 c
        (selOdd3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG))

variable {Lv : GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ThetaFamG Lv D₀ C₀ T}
  {pins : SetupPins3G Lv D₀ C₀ T Θ} {serre : SerreThm3} {milne : MilneADT_I_2_8}
  {iwasawa : IwasawaGenerators} {hES : EichlerShimuraReduction}
  {addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstar (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelection C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      W6hAddrData ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstar (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelection C₀ T) ℓ h δ)}

/-- The theta-side leaves at a guarded setup, from the rows (definition). -/
abbrev RCLeavesMS5.X
    (L : RCLeavesMS5 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) : Odd2Leaves Lv.P (hM3 Lv) hadm.1 (Θ ℓ h hadm hSel hG) :=
  ((L.rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves

/-- The inputs of the auxiliary factor and the even upper estimate over the base bound by one
representative (definition; as `RCLeavesMS4.auxEven`). -/
def RCLeavesMS5.auxEvenP
    (L : RCLeavesMS5 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    (r : ℕ → ℤ → ℤ) : W2fInputs (thetaPt (base3 Lv D₀ C₀ T) r) C₀ T where
  prints := Lv.P
  modular := hM3 Lv
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := w8a_scalar32 (ms2_level Lv.P) (appEOfT3 Lv.P C₀ L.appET3)
  joint := L.mgl.carayol
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  partition := fun _ hadm h _ => partitionPt r hadm.1 h

/-- **The pre leaves at a guarded index, at the reduction** (PROVED; the field `pre` of
`RCLeavesMS4.toRCLeavesBrO` at one setup). -/
theorem RCLeavesMS5.preAt
    (L : RCLeavesMS5 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    PreLeavesT Eq35LeafS3
      ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h) :=
  { stage_support := stageSupport_canonDataK
      (pinLstar (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSpecM Lv.P C₀ T) ℓ h
    aux_factor := w2f_aux_factor (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    even_upper := w2f_even_upper (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    odd_staged := ⟨odd2_oddP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩
    eq35 := @Eq35InputsAll.toLeaf ℓ (pre2_isElliptic hadm) _ _ _ (L.eq35 ℓ hadm hSel h hG) }

/-- **The post leaves at a guarded index, at the reduction** (PROVED; the field `post` of
`RCLeavesMS4.toRCLeavesBrO` at one setup). -/
theorem RCLeavesMS5.postAt
    (L : RCLeavesMS5 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (δ : ℤ)
    (hδ : IsLeast (AppGEndpoints.DepthSet
      ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG))) δ)
    (hU : ¬ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit) :
    PostLeavesTC ClrLeafS3
        ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) ∧
      IntrinsicFinalLeaves
        ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
          Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)) := by
  have hM := hM3 Lv
  have hBp : supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h hadm hSel hG).s.B :=
    hB3P (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
  have c : CompanionLeaf
      ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) :=
    companionLeaf_canonDataK
      (pinLstar (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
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
      ⟨odd2_oddP Lv.P hM Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
        (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩ δ
  have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S :=
    hS2N_of_avoidSet_subset Lv.P.bcdt hadm.1 (avoidSet_subset_supportOfK (kSelection C₀ T) ℓ h)
  obtain ⟨hA, hkS, -⟩ := exists_selection_kSelection (C₀ := C₀) (T := T) (h := h) hadm.1
    (rootNumberNode_proof Lv.P ℓ hadm hSel) hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR
    (pre2_h9 Lv.P (w8a_scalar32 (ms2_level Lv.P) (appEOfT3 Lv.P C₀ L.appET3)) ℓ hadm)
    (fun p hp => avoidSet_prime p (hTa ℓ h hp))
  obtain ⟨⟨p⟩, ⟨o⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hS2N c hA hkS
    (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
  have hmods := oddModels_intrinsicP (shim := Lv.shimuraEmbeddings)
    (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecM Lv.P C₀ T)
    (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp hU hadm.1 c
    (L.oddPre ℓ hadm hSel h hG).h33 (L.oddPre ℓ hadm hSel h hG).h35 hδ
    (selOdd3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG) o.refsOdd o.hdata
  refine ⟨p.toPostLeavesTC (kSpecM Lv.P C₀ T) hmods hWN hW hR Lv.P.bcdt rfl L.hθ L.hU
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
          (canonCoordInputsK (pinLstar (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
            (kSpecM Lv.P C₀ T) hadm.1 c hU
            (oddStagedWithChoices δ (odd2_oddP Lv.P hM Lv.shimuraEmbeddings
              Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
              (L.X hadm hSel hG)))
            (odd2_odd_BP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
              Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp))
          (C₀ ℓ) rfl c hU hmods
          (fun hk G => ⟨w7c_models (kSpecM Lv.P C₀ T) L.mgl hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
              (ms4_postEven (kSpecM Lv.P C₀ T) L.hθ L.hU hadm.1 hU c _ _ (Classical.choice hA)
                hkS (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)) hk G,
            w7c_kSplitSeed (kSpecM Lv.P C₀ T) L.mgl hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
              (ms4_postHalf (kSpecM Lv.P C₀ T) L.hθ L.hU hadm.1 hU c _ _) hk G⟩) }

/-- **The leaves of the assembly from `RCLeavesMS5`** (definition): the data is the canonical
datum of the base bound by the guarded setups (`thetaData`); at every guarded index each field is
the field at the reduction (`preAt`, `postAt`, …), transported by `dataM_thetaData_at`. -/
def RCLeavesMS5.toRCLeavesBrO
    (L : RCLeavesMS5 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h) :
    RCLeavesBrO Eq35LeafS3 (fun _ W => PostLeavesTC ClrLeafS3 W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := Lv.shimuraEmbeddings
  carayolEulerFactors := Lv.carayolEulerFactors
  faltingsRigidity := Lv.faltingsRigidity
  data := dataM (thetaData Lv D₀ C₀ T Θ) C₀ T
  pre ℓ hadm hSel h hG := by
    rw [dataM_thetaData_at Θ hadm hSel hG]
    exact L.preAt hadm hSel hG
  oddI ℓ hadm hSel h hG := oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
    Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_sub ℓ hadm hSel h hG := by
    rw [dataM_thetaData_at Θ hadm hSel hG]
    exact oddI_canon_subP (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_F5 ℓ hadm hSel h hG := by
    rw [dataM_thetaData_at Θ hadm hSel hG]
    exact ⟨_, f5_intrinsic_atP (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
      (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
      ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).δo) hadm.1
      (L.oddPre ℓ hadm hSel h hG).h33 (L.oddPre ℓ hadm hSel h hG).h35⟩
  post ℓ hadm hSel h hG δ hδ hU := by
    rw [dataM_thetaData_at Θ hadm hSel hG] at hδ hU ⊢
    exact L.postAt hBFH hTa hadm hSel hG δ hδ hU

/-- **Theorem 5.3 at the guarded stage setups, at given address data** (PROVED): the assembly
`restrictedConverseGenuine_of_leavesBrOC` at `RCLeavesMS5.toRCLeavesBrO`. -/
theorem restrictedConverseGenuine_of_leavesMS5gen (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins3G Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstar (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelection C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      W6hAddrData ((dataM (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstar (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelection C₀ T) ℓ h δ))
    (L : RCLeavesMS5 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrOC Lv.P (L.toRCLeavesBrO hBFH hTa)
    (fun _ _ h => Eq35LeafS3.toTarget h) (fun ℓ W h h1 => clrLeafS3_target ℓ W h h1)
    (fun _ _ h => h)

/-! ## The address data from the cores, and the final theorem -/

section Addr

variable {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The address data at a guarded index from the cores**: `w6hAddrData_ofCore5` at the
reduction of the base `base3 Lv (coordBase5 C₀ T core) C₀ T`, with `hDp`, `hDt` by `rfl`.
Kind: definition. -/
def ms5_postAddr (Lv : GenusLeaves) (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa)
    (hreg : CoreRegular5 core) (Θ : ThetaFamG Lv (coordBase5 C₀ T core) C₀ T)
    {ℓ : ℕ} {h δ : ℤ} (hadm : Adm ℓ)
    (hcf : CompanionFact (idxData C₀ T (coordBase5 C₀ T core) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
    (hodd : ¬ ((dataM (thetaAt Lv (coordBase5 C₀ T core) C₀ T Θ hadm hSel hG) C₀ T ℓ
      h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((dataM (thetaAt Lv (coordBase5 C₀ T core) C₀ T Θ hadm hSel hG) C₀ T ℓ
        h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((dataM (thetaAt Lv (coordBase5 C₀ T core) C₀ T Θ hadm hSel hG)
      C₀ T ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 (pinLstar (thetaAt Lv (coordBase5 C₀ T core) C₀ T Θ hadm hSel
      hG) C₀) (kSelection C₀ T) ℓ h δ) (postSupport3_six hadm.1)
    W6hAddrData ((dataM (thetaAt Lv (coordBase5 C₀ T core) C₀ T Θ hadm hSel hG) C₀ T ℓ
        h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hadm.1
      (frobTrace3 hES ℓ) milne iwasawa
      (postSupport3 (pinLstar (thetaAt Lv (coordBase5 C₀ T core) C₀ T Θ hadm hSel hG) C₀)
        (kSelection C₀ T) ℓ h δ) :=
  w6hAddrData_ofCore5 core hreg
    (D := pinLstar (thetaAt Lv (coordBase5 C₀ T core) C₀ T Θ hadm hSel hG) C₀)
    rfl rfl hadm hcf hodd hS2N companion hES

end Addr

/-- **Theorem 5.3 at the guarded stage setups, over the address cores at the admissible indices
with a companion** (PROVED): `…MS5gen` over `coordBase5 C₀ T core`, with the address data built
from the cores (`ms5_postAddr`; the companion fact of the index datum read off the companion leaf
by `post`), and the regularity of the cores from `CorePrimRegular5` and `CoreUnitIdentity5`
(`coreRegular5_of_unit`; at the addresses with no unused prime the unit identity is PROVED). -/
theorem restrictedConverseGenuine_of_leavesMS5 (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (core : CoreFamily5 C₀ T D₀ serre Lv.cmJ milne iwasawa)
    (hP : CorePrimRegular5 core) (hε : CoreUnitIdentity5 core)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataM (base3 Lv (coordBase5 C₀ T core) C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3G Lv (coordBase5 C₀ T core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS5 Lv hWN hW hR (coordBase5 C₀ T core) C₀ T Θ pins serre milne iwasawa hES
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        ms5_postAddr (ℓ := ℓ) (h := h) (δ := δ) Lv core (coreRegular5_of_unit core hP hε) Θ
          hadm hcf hSel hG hodd hS2N c hES)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS5gen Lv hBFH hWN hW hR (coordBase5 C₀ T core) C₀ T Θ pins
    hTa serre milne iwasawa hES _ L

end ZInQ.Contrib.OneProof.Ms5Final
