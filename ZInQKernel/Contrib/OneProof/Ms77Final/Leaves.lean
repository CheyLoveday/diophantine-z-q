import ZInQKernel.Contrib.OneProof.Ms75Final.Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.AllE2

/-!
# Theorem 5.3, edition MS7.7: the leaves with Carayol's Théorème (A) from DDT

`RCLeavesMS77Core`, `RCLeavesMS77` are `Ms75Final.RCLeavesMS75Core`, `RCLeavesMS75` with the shared
modular leaves `mglE : Ms71Final.ModularGaloisLeavesE` replaced by `mglR : ModularGaloisLeavesER`,
the same fields without `carayolE`. That field, Carayol 1986, Théorème (A) in the coefficient
form, is PROVED from Darmon–Diamond–Taylor, Thm 3.1 (a), (e), with the local–global decomposition
PROVED (`Ms7Mx.CarayolE.carayolThmAJointDetE_of_ddtThm31ae`); the print `hD : DDTThm31ae` is a
parameter of the leaves. Every other field is that of edition MS7.5, verbatim.

* `ModularGaloisLeavesER`, `ModularGaloisLeavesER.toE` (definition; PROVED);
* `RCLeavesMS77Core`, `RCLeavesMS77` (definitions, data), `RCLeavesMS77.toMS75` (definition).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms77Final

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

open ZInQ.Manuscript.RC.Ms2Constituents
open ZInQ.Contrib.OneProof.Ms75Final

/-- **The shared modular leaves without Carayol's Théorème (A)** (each field UNREAD): the fields of
`Ms71Final.ModularGaloisLeavesE` without `carayolE`. Kind: definition (PRINT inputs). -/
structure ModularGaloisLeavesER : Prop where
  /-- As `ModularGaloisLeavesE.coeffFinite`. -/
  coeffFinite : DSCoeffExt.EigenformCoeffFieldFinite
  /-- As `ModularGaloisLeavesE.thetaProduct`. -/
  thetaProduct : ShimuraThetaProduct
  /-- As `ModularGaloisLeavesE.newformBasis`. -/
  newformBasis : AtkinLehnerLiBasis
  /-- As `ModularGaloisLeavesE.eisensteinBasis`. -/
  eisensteinBasis : EisensteinBasisWt2

/-- **The shared modular leaves from those without Carayol and the DDT print** (PROVED). -/
theorem ModularGaloisLeavesER.toE (m : ModularGaloisLeavesER)
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae) : ModularGaloisLeavesE where
  coeffFinite := m.coeffFinite
  carayolE := Ms7Mx.CarayolE.carayolThmAJointDetE_of_ddtThm31ae hD
  thetaProduct := m.thetaProduct
  newformBasis := m.newformBasis
  eisensteinBasis := m.eisensteinBasis

/-- **The core leaves of Theorem 5.3, edition MS7.7** (definition, data): the fields of
`Ms75Final.RCLeavesMS75Core` with `mglE` replaced by `mglR`. -/
structure RCLeavesMS77Core (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins74 Lv D₀ C₀ T Θ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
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
  /-- PRINT: the modular Galois representations of the constituent models, without Carayol's
  Théorème (A), which is PROVED from `hD` (`ModularGaloisLeavesER.toE`) -/
  mglR : ModularGaloisLeavesER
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

/-- **The leaves of Theorem 5.3, edition MS7.7** (definition, data): the core fields and the
narrowed post leaves of edition MS7.5, read at `(mglR.toE hD).toMGL`. -/
structure RCLeavesMS77 (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins74 Lv D₀ C₀ T Θ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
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
    extends RCLeavesMS77Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob
      p51 B hES hD addrF where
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
      Nonempty (PostLeavesMS75 (mglR.toE hD).toMGL hadm.1 hodd hS2N c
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

/-- **The leaves of edition MS7.5 from those of edition MS7.7** (definition): `mglE` is
`mglR.toE hD`; every other field is copied. -/
def RCLeavesMS77.toMS75 {Lv : GenusLeaves} {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
    {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
    {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG}
    {T : ℕ → ℤ → Finset ℕ} {Θ : ThetaFamG Lv D₀ C₀ T} {pins : SetupPins74 Lv D₀ C₀ T Θ}
    {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3} {milne : MilneADT_I_2_8}
    {iwasawa : IwasawaGenerators} {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
    {rloc : MilneLocalFiniteness} {rglob : MilneGlobalFiniteness} {p51 : Ms7E20.MilneADT_I_5_1_tc}
    {B : CalibrationBookProps} {hES : EichlerShimuraReduction}
    {hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
    {addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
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
          (kSelectionG C₀ T) ℓ h δ)}
    (L : RCLeavesMS77 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES
      hD addrF) :
    RCLeavesMS75 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES
      addrF where
  hlPrint := L.hlPrint
  hWeil := L.hWeil
  rSV := L.rSV
  mglE := L.mglR.toE hD
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  h3 := L.h3
  hθ := L.hθ
  hU := L.hU
  p38 := L.p38
  milne65 := L.milne65
  hIn := L.hIn
  hH := L.hH
  rows := L.rows
  eq35 := L.eq35
  eq35I := L.eq35I
  post := L.post

end ZInQ.Contrib.OneProof.Ms77Final
