import ZInQKernel.Contrib.OneProof.Ms78Final.LeavesN2
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.All
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Thread

/-!
# Theorem 5.3, edition MS7.7, second part: the leaves over the genus leaves with Shimura's rows at
their consumed instances, with the moving congruence, Serre's theorem at the curves `E_ℓ` and the
restored leaf at the canonical package data

`RCLeavesMS78N4Core`, `RCLeavesMS78N4` are the leaves `RCLeavesMS78N4Core`, `RCLeavesMS78N4` with
these changes:

* the parameter `Lv` is `GenusLeavesG4`: the genus leaves with Shimura's row 6 asked as
  `G3a.ShimuraMatchingRational` and row 9 as `G3a.ShimuraThm1AtCurve`; every declaration over the
  leaves is the `…G4` copy (`Ms7Mx/G4/C`);
* the parameter `serre` is `G3b.SerreSL2At`: Serre's open image theorem asked only at the curves
  `E_ℓ`, `ℓ` admissible, in the form it is read (`Γ_d ≤ ρ_T(G_{ℚ(μ_{2^∞})})` for some `d ≥ 2`,
  tex 3597–3605; App E's row `SerreOpenImage2` at these curves gives it, `G3b.serreSL2At_of_appERest`);
* `eq35` asks `G3a.Eq35InputsMS77MCQ … (G3b.cEE' serre Lv.cmJ hadm)`: the moving inputs with the
  congruence `r_s ≡ 1 (mod 2^{2s})` at the moving constant of the fixed Tate image;
* `post` asks the post leaves `MQ.PostLeavesMS75MFPG4 … (hDT ℓ hadm)`: the restored leaf `rep` at the
  canonical package data (`BaseZeroLeafE9MxP`: the full torsion and Kummer-unramified slots PROVED
  from the division towers `hDT`), and only the row references of the odd App F leaves
  (`Ms7E7.Ms3OddAppFLeavesE7R`; their stage forms are PROVED).

Every other field is that of `RCLeavesMS78N4Core`, `RCLeavesMS78N4`, verbatim.

* `RCLeavesMS78N4Core`, `RCLeavesMS78N4` (definitions, data).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final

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
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG4 genusOddInstance_of_leavesG4)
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

/-- **The core leaves of Theorem 5.3, edition MS7.7, second part, over the genus leaves with
Shimura's rows at their consumed instances, with the moving congruence and Serre's theorem at the
curves `E_ℓ`** (definition, data). -/
structure RCLeavesMS78N4Core (Lv : GenusLeavesG4) (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamGG4 Lv D₀ C₀ T) (pins : SetupPins74G4 Lv D₀ C₀ T Θ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataEG4
        ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ)) : Type 1 where
  /-- PRINT: Hoffstein–Luo -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- PRINT: Weil 1929, §20 (the rational virtual systems of degree 0 on an elliptic curve over a
  number field form a group of finite basis); Mordell–Weil is PROVED from it -/
  hWeil : Ms7MW.WeilBaseFinie
  /-- PRINT: the modular Galois representations of the constituent models, without Carayol's
  Théorème (A) and the fields PROVED on main (`ModularGaloisLeavesER78.toE`) -/
  mglR : ModularGaloisLeavesER78
  /-- PRINT: Miyake, Theorem 4.6.17 -/
  miyake : MiyakeThm4617
  /-- (3.2) at the pinned level `3ℓ` at every admissible `ℓ`, at the normalization `C₀ ℓ hadm.1`
  (tex 1832–1844; supplied by the assembled App E theorem at `N := 3ℓ`) -/
  h3 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), Even.EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1)
  /-- PRINT: Milne ADT Prop. I.3.8, good-reduction clause, at the completion `K_v` with the
  hypothesis of p. 26; the consumed form is PROVED from it
  (`Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv`) -/
  p38 : Ms7E24.MilneADT_I_3_8_GoodReduction_Kv
  /-- READING (UNREAD): the fixed-level reading of Milne ADT I.6.5, at every `k` -/
  milne65 : ∀ (k : ℤ) S t, MilneADT_I_6_5_FixedLevelReading k S (curve t)
  /-- PRINT (UNREAD): inertia acts trivially at good reduction (Silverman AEC VII.7.1) -/
  hIn : TateInertiaTrivialPrint
  /-- the theta rows at the guarded setup, detection by complex points at the Hecke pair only -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, ∀ hSel : SelmerCorankOne (Ecurve ℓ), ∀ h : ℤ,
    ∀ hG : IsGenusPartner ℓ h,
    OddRowLeaves74 Lv.P (hM3G4 Lv) hadm (Θ ℓ h hadm hSel hG)
      (hr3PG4 Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
      (sel3PG4 Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
      (@tame74G4 Lv D₀ C₀ T ℓ h (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
        (neZero_level Lv.P hadm.1))
  /-- the reduced (3.5) inputs at the guarded index, on Route B, over the retained prints
  without Silverman VII.6.3, with the ring-instance calibration read through its fields and
  Milne's identity at the finiteness of Ш, with the moving congruence at the moving constant of the
  fixed Tate image -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    @Ms7Mx.G3a.Eq35InputsMS77MCQ ℓ (pre2_isElliptic hadm)
      ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (Ms7Mx.RSV.riPrintsM_of_book B (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
        milne h23 hlcd rloc rglob)
      (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm) hadm.1 B.milneGlobalDimensionTwo hPT
      (@Ms7Mx.G3.nosInertiaTwoPower_of_divTowers ℓ (pre2_isElliptic hadm)
        (levelSupport3_of_minimalBad3 (Ms7Mx.Small.hmb3_of_genusLeavesG4 Lv)) hadm (hDT ℓ hadm))
      (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' serre Lv.cmJ hadm)
  /-- (3.5) on the intrinsic odd filter at the fixed support (tex 2441–2447): the target its
  consumer `oddPreE7` reads -/
  eq35I : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    Eq35Target
      (intrinsicDataE7 ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
        (avoidSet ℓ h) (hSA (Θ ℓ h hadm hSel hG) hadm.1))

/-- **The leaves of Theorem 5.3, edition MS7.7, second part, over the genus leaves with
Shimura's rows at their consumed instances and Serre's theorem at the curves `E_ℓ`** (definition,
data): the core fields and the post leaves `MQ.PostLeavesMS75MFPG4` (the restored leaf at the
canonical package data), read at `(mglR.toE hD).toMGL`. -/
structure RCLeavesMS78N4 (Lv : GenusLeavesG4) (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamGG4 Lv D₀ C₀ T) (pins : SetupPins74G4 Lv D₀ C₀ T Θ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataEG4
        ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ)) : Type 1
    extends RCLeavesMS78N4Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob
      p51 B hES hD hPT hDT addrF where
  /-- the narrowed post leaves over the slot, with the per-address calibration inputs asked
  directly, Milne's identity at the finiteness of Ш and the restored leaf at the canonical package
  data, and the row references of the odd App F leaves -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (AppGEndpoints.DepthSet
      ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonPG4 Lv.P (hM3G4 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
        ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik))) δ →
    ∀ (hodd : ¬ ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf
        ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (Selection (C₀ ℓ hadm.1) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataMG (thetaAtG4 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).kfin =
        (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelectionG C₀ T) ℓ h),
      Nonempty (Ms7Mx.MQ.PostLeavesMS75MFPG4 (mglR.toE hD).toMGL hadm hodd hS2N c
        (oddStagedWithChoices δ (odd2_oddPG4 Lv.P (hM3G4 Lv) Lv.shimuraEmbeddings
          Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)))
        (odd2_odd_BPG4 Lv.P (hM3G4 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)
          (hB74G4 (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)))
        (Classical.choice hA) hkA hS (hM3G4 Lv) hadm Lv.P serre Lv.cmJ milne iwasawa
        (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)
        (Ms7Mx.RSV.riPrintsM_of_book B (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
          milne h23 hlcd rloc rglob) hES
        (Ms7E12.kummerCorankOneGlue_of_mordellWeil
          (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)) B
        (addrF ℓ h δ hadm
          (idx_companionFactK_of_leaf (kSel := kSelectionG C₀ T) (D₀ := D₀) (hM3G4 Lv) hadm.1
            (C₀ ℓ hadm.1) (pinLstarG_Lstar _ C₀ hadm.1 h) hodd c)
          hSel hG hodd hS2N c) (hDT ℓ hadm)) ∧
      Nonempty (Ms3OddAppFLeavesE7R (P := Lv.P) (hM := hM3G4 Lv) (kSpecMG Lv.P C₀ T)
        (Θ ℓ h hadm hSel hG) hadm hSel ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)
        (hB74G4 (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)) hodd hadm.1 c
        (selOdd3PG4 Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG))

end ZInQ.Contrib.OneProof.Ms78Final
