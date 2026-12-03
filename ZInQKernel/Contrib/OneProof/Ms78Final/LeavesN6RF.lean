import ZInQKernel.Contrib.OneProof.Ms78Final.LeavesN6R
import ZInQKernel.Contrib.OneProof.RC.CMBranch.Assembly
import ZInQKernel.Contrib.EisensteinWt2.Bridge

/-!
# Theorem 5.3, edition MS7.7, second part, edition F: the leaves without `cmField` and `mglR`

Generated from edition B's genus leaves (`Ms7Mx.G5.C.Ms77Final_Genus`) and edition R's leaves (`Ms78Final.LeavesN6R`):

* `Ms77Final.GenusLeaves77NBF` (definition): `GenusLeaves77NB` without the field `cmField`;
  `GenusLeaves77NBF.toNB` fills it with `CMBranch.cmField_proved`, `GenusLeaves77NB.toF` forgets it (PROVED).
* `RCLeavesMS78N6RFCore`, `RCLeavesMS78N6RF` (definitions, data): `RCLeavesMS78N6RCore`, `RCLeavesMS78N6R` without
  the field `mglR`, the post leaves read at `⟨EisensteinWt2.eisensteinBasisWt2_proved⟩`; `RCLeavesMS78N6RF.toR` fills
  `mglR`, `RCLeavesMS78N6R.toRF` forgets it.

Every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.GenusData
open AlgebraicGeometry CategoryTheory MonObj PkgI3
open scoped Classical
/-- **The genus leaves of edition MS7.7 without `cmField`** (definition): `cmField` is PROVED
(`CMBranch.cmField_proved`, `GenusLeaves77NBF.toNB`). -/
structure GenusLeaves77NBF where
  /-- As `GenusLeavesNB.P`. -/
  P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB
  /-- As `GenusLeavesNB.shimuraEmbeddings`. -/
  shimuraEmbeddings : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational
  /-- As `GenusLeavesNB.carayolEulerFactors`. -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- LEAF: the isogeny-invariance of the local Euler polynomials over `ℚ` (Dokchitser §1.2, §3.1); with
  Faltings' Korollar 2 and Tate's theorem it gives the Euler-factor rigidity
  (`Ms77Final.faltingsRigidity_of_kor2_row`). -/
  rigidityRow : ZInQ.Contrib.OneProof.Ms77Final.IsogenyLocalPolynomialQ
  /-- As `GenusLeavesNB.shimuraRational`. -/
  shimuraRational : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraThm1AtCurve
  /-- PRINT: Faltings 1983, Korollar 2, in scheme form, at every choice. -/
  faltingsKor2 : Ms7Mx.R3.Faltings1983Kor2SchemeQAll
  /-- PRINT: Tate 1974, Theorem 2, the print row `HRankTwist.Local.TateThm2`. -/
  tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2
  /-- As `GenusLeavesNB.elkik`. -/
  elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N)
  /-- The dictionary between CM lattices and CM elliptic curves. -/
  cmDict : Ms7Mx.R6b.CMLatticeDictionary

/-- **The genus leaves with `cmField` filled** (PROVED): `cmField` is `CMBranch.cmField_proved`. -/
theorem GenusLeaves77NBF.toNB (Lv : GenusLeaves77NBF) : GenusLeaves77NB :=
  { Lv with cmField := ZInQ.Manuscript.RC.CMBranch.cmField_proved }

/-- **The genus leaves without `cmField`** (PROVED): every field but `cmField`. -/
theorem GenusLeaves77NB.toF (Lv : GenusLeaves77NB) : GenusLeaves77NBF :=
  { Lv with }

end ZInQ.Contrib.OneProof.Ms77Final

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
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevelNB neZero_levelNB isElliptic_EcurveZ)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB genusOddInstance_of_leavesNBNC)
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
curves `E_ℓ`** (definition, data), without the reduced (3.5) inputs and without `mglR`, which is
PROVED (`EisensteinWt2.eisensteinBasisWt2_proved`, `RCLeavesMS78N6RF.toR`). -/
structure RCLeavesMS78N6RFCore (Lv : GenusLeavesNB) (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamGNBNC Lv D₀ C₀ T) (pins : SetupPins74NBNC Lv D₀ C₀ T Θ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataENB
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionGNC C₀ T) ℓ h δ)) : Type 1 where
  /-- PRINT: Hoffstein–Luo -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- PRINT: Weil 1929, §20 (the rational virtual systems of degree 0 on an elliptic curve over a
  number field form a group of finite basis); Mordell–Weil is PROVED from it -/
  hWeil : Ms7MW.WeilBaseFinie
  /-- PRINT: Miyake, Theorem 4.6.17 -/
  miyake : MiyakeThm4617
  /-- (3.2) at the pinned level `3ℓ` at every admissible `ℓ`, at the normalization `C₀ ℓ hadm.1`
  (tex 1832–1844; supplied by the assembled App E theorem at `N := 3ℓ`) -/
  h3 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), Even.EvenScalar32NC (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1)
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
    OddRowLeaves74NBNC Lv.P (hM3NB Lv) hadm (Θ ℓ h hadm hSel hG)
      (hr3PNBNC Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm hG)
      (sel3PNBNC Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm hG)
      (@tame74NBNC Lv D₀ C₀ T ℓ h (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
        (neZero_levelNB Lv.P hadm))
  /-- (3.5) on the intrinsic odd filter at the fixed support (tex 2441–2447): the target its
  consumer `oddPreE7` reads -/
  eq35I : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    Eq35Target
      (intrinsicDataE7 ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
        (avoidSet ℓ h) (hSANC (Θ ℓ h hadm hSel hG) hadm.1))

/-- **The leaves of Theorem 5.3, edition MS7.7, second part, over the genus leaves with
Shimura's rows at their consumed instances and Serre's theorem at the curves `E_ℓ`** (definition,
data): the core fields and the post leaves `MQ.PostLeavesMS75MFPNBNC` (the restored leaf at the
canonical package data), read at `⟨EisensteinWt2.eisensteinBasisWt2_proved⟩`. -/
structure RCLeavesMS78N6RF (Lv : GenusLeavesNB) (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamGNBNC Lv D₀ C₀ T) (pins : SetupPins74NBNC Lv D₀ C₀ T Θ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataENB
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionGNC C₀ T) ℓ h δ)) : Type 1
    extends RCLeavesMS78N6RFCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob
      p51 B hES hD hPT hDT addrF where
  /-- the narrowed post leaves over the slot, with the per-address calibration inputs asked
  directly, Milne's identity at the finiteness of Ш and the restored leaf at the canonical package
  data, and the row references of the odd App F leaves -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (AppGEndpoints.DepthSet
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
        ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik))) δ →
    ∀ (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (SelectionNC (C₀ ℓ hadm.1) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).kfin =
        (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelectionGNC C₀ T) ℓ h),
      Nonempty (Ms7Mx.MQ.PostLeavesMS75MFPNBNC
        ((⟨ZInQ.Contrib.EisensteinWt2.eisensteinBasisWt2_proved⟩ : ModularGaloisLeavesER78).toE hD).toMGL
        hadm hodd hS2N c
        (oddStagedWithChoicesNC δ (odd2_oddPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings
          Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)))
        (odd2_odd_BPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)
          (hB74NBNC (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)))
        (Classical.choice hA) hkA hS (hM3NB Lv) hadm Lv.P serre Lv.cmJ milne iwasawa
        (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)
        (Ms7Mx.RSV.riPrintsM_of_book B (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
          milne h23 hlcd rloc rglob) hES
        (Ms7E12.kummerCorankOneGlue_of_mordellWeil
          (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)) B
        (addrF ℓ h δ hadm
          (idx_companionFactK_of_leafNBNC (kSel := kSelectionGNC C₀ T) (D₀ := D₀) (hM3NB Lv) hadm
            (C₀ ℓ hadm.1) (pinLstarG_LstarNC _ C₀ hadm.1 h) hodd c)
          hSel hG hodd hS2N c) (hDT ℓ hadm)) ∧
      Nonempty (Ms3OddAppFLeavesE7RNBNC (P := Lv.P) (hM := hM3NB Lv) (kSpecMGNBNC Lv.P C₀ T)
        (Θ ℓ h hadm hSel hG) hadm hSel ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)
        (hB74NBNC (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)) hodd hadm.1 c
        (selOdd3PNBNC Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm hG))


/-- **The leaves with `mglR` filled** (definition): `mglR` is `⟨EisensteinWt2.eisensteinBasisWt2_proved⟩`. -/
def RCLeavesMS78N6RF.toR {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES hD hPT
    hDT addrF} (L : RCLeavesMS78N6RF Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    RCLeavesMS78N6R Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES hD hPT
      hDT addrF :=
  { L with mglR := ⟨ZInQ.Contrib.EisensteinWt2.eisensteinBasisWt2_proved⟩ }

/-- **The leaves without `mglR`** (definition): every field but `mglR`. -/
def RCLeavesMS78N6R.toRF {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES hD hPT
    hDT addrF} (L : RCLeavesMS78N6R Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    RCLeavesMS78N6RF Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES hD hPT
      hDT addrF :=
  { L with }

end ZInQ.Contrib.OneProof.Ms78Final
