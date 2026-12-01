import ZInQKernel.Contrib.OneProof.Ms7Final.Final
import ZInQKernel.Contrib.OneProof.Ms7E16.CycInertiaSurj
import ZInQKernel.Contrib.OneProof.Ms7E14.Satisfiability
import ZInQKernel.Contrib.OneProof.Ms7HK.TwoTorsion
import ZInQKernel.Contrib.OneProof.Ms7MW.MordellWeilPrint

/-!
# Theorem 5.3, edition MS7.1: Carayol, Eichler–Shimura and Mordell–Weil re-rooted

The leaves of `Ms7Final.restrictedConverseGenuine_of_leavesMS7`, with three changes of input.

1. Carayol. The shared modular leaves ask Carayol's Théorème (A) in the coefficient form of the
print,
`Ms7E14.CarayolThmAJointDetE` (a representation over a completion `E_w` of a finite extension
`E ⊇ K_f`), in place of the `K_{f,λ}`-rational form `BridgeB.CarayolThmAJointDet`. The two are
equivalent unconditionally (`Ms7E16.carayolThmAJointDet_iff_E`: the descent from `E_w` to `K_{f,λ}`
is PROVED by the trace-field argument, with the cyclotomic inertia surjectivity PROVED), so the
descent is not an input.

2. Eichler–Shimura. The binder `hES : EichlerShimuraReduction` and the field
`hTr : FrobeniusTateTracePrint` are replaced by the print `HasseFrobeniusQuadratic` (Hasse III,
1936) and the two named glue statements `TateSpecializationFrob` and `FrobNonScalarPrime` (the
non-scalar glue at prime fields; at square `q` the Frobenius can be a scalar); the `2ⁿ`-torsion
count (Katz–Mazur 2.3.1 on the geometric fibre) is PROVED (`Ms7HK.katzMazurEtale`): `hES` is
`Ms7HK.eichlerShimuraReduction_of_hasse` and `hTr` is
`Ms7HK.frobeniusTateTracePrint_of_eichlerShimura` (both PROVED).

3. Mordell–Weil. The field `hMW : MordellWeilNumberFieldPrint` is replaced by
`hWeil : Ms7MW.WeilBaseFinie` (Weil 1929, §20, p. 314: the rational virtual systems of degree 0
form a group of finite basis), from which `hMW` is PROVED
(`Ms7MW.mordellWeilNumberFieldPrint_of_weil`).

Every other field is unchanged.

* `ModularGaloisLeavesE` (the shared leaves with `carayolE`), `ModularGaloisLeavesE.toMGL`,
  `modularGaloisLeavesE_iff` (PROVED);
* `RCLeavesMS71Core`, `RCLeavesMS71` (definitions, data), `RCLeavesMS71.toMS7` (definition);
* **`restrictedConverseGenuine_of_leavesMS71`** (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms71Final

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
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.Ms2Constituents
open ZInQ.Manuscript.RC.GenusData (GenusLeaves genusOddInstance_of_leaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7
open ZInQ.Contrib.OneProof.Ms7E1 (MinimalBadDividesLevel)
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinal UnitFinal w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms7Final

/-! ## The shared modular leaves, Carayol in the coefficient form -/

/-- **The shared printed leaves of the constituent models, Carayol in the coefficient form of the
print** (each field UNREAD): the fields of `Ms2Constituents.ModularGaloisLeaves`, with `carayol`
replaced by `carayolE : Ms7E14.CarayolThmAJointDetE` (Carayol 1986, Théorème (A), p. 410: a
representation over a completion of a finite extension of the coefficient field). -/
structure ModularGaloisLeavesE : Prop where
  coeffFinite : DSCoeffExt.EigenformCoeffFieldFinite
  eichlerShimura : EichlerShimuraWt2
  carayolE : Ms7E14.CarayolThmAJointDetE
  thetaProduct : ShimuraThetaProduct
  newformBasis : AtkinLehnerLiBasis
  eisensteinBasis : EisensteinBasisWt2

/-- The shared leaves of the earlier editions, from the coefficient form (PROVED: the descent to
`K_{f,λ}` is `Ms7E16.carayolThmAJointDet_iff_E`). -/
theorem ModularGaloisLeavesE.toMGL (h : ModularGaloisLeavesE) : ModularGaloisLeaves where
  coeffFinite := h.coeffFinite
  eichlerShimura := h.eichlerShimura
  carayol := Ms7E16.carayolThmAJointDet_iff_E.mpr h.carayolE
  thetaProduct := h.thetaProduct
  newformBasis := h.newformBasis
  eisensteinBasis := h.eisensteinBasis

/-- The two forms of the shared leaves are equivalent (PROVED). -/
theorem modularGaloisLeavesE_iff : ModularGaloisLeavesE ↔ ModularGaloisLeaves :=
  ⟨ModularGaloisLeavesE.toMGL, fun h =>
    { coeffFinite := h.coeffFinite
      eichlerShimura := h.eichlerShimura
      carayolE := Ms7E16.carayolThmAJointDet_iff_E.mp h.carayol
      thetaProduct := h.thetaProduct
      newformBasis := h.newformBasis
      eisensteinBasis := h.eisensteinBasis }⟩

/-! ## The leaves -/

/-- **The core leaves of Theorem 5.3, edition MS7.1** (definition, data): the fields of
`Ms7Final.RCLeavesMS7Core`, with `mgl` replaced by `mglE : ModularGaloisLeavesE`, `hMW` by
`hWeil : Ms7MW.WeilBaseFinie`, and without `hTr` (PROVED from `hES`). -/
structure RCLeavesMS71Core (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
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
  /-- PRINT: Weil 1929, §20 (the rational virtual systems of degree 0 on an elliptic curve over a
  number field form a group of finite basis); Mordell–Weil is PROVED from it -/
  hWeil : Ms7MW.WeilBaseFinie
  /-- PRINT: Milne ADT I.5.1 at totally complex fields -/
  r51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex
  /-- PRINT: Milne ADT I.2.3 with trivial coefficients -/
  r23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial
  /-- PRINT: local cohomological dimension two (Milne ADT I.2.1) -/
  rlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo
  /-- PRINT: local finiteness (Milne ADT I.2.1) -/
  rloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness
  /-- PRINT: global finiteness (Milne ADT I.4.15) -/
  rglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness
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
  /-- INTERFACE: a minimal bad prime of the model of `E_ℓ` divides the level `N₀ ℓ` (Tate
  minimality, Néron–Ogg–Shafarevich, level = conductor; tex 1780) -/
  hmb : MinimalBadDividesLevel
  /-- PRINT (UNREAD): the theta multiplier law (Shimura 1973 §1; Serre–Stark 1977 §1) -/
  hθ : ThetaMultiplierLaw
  /-- PRINT (UNREAD): unary theta series of weight `3/2` (Shimura 1973 §2) -/
  hU : ShimuraUnaryTheta
  /-- PRINT (UNREAD): Milne ADT I.3.8 at good reduction -/
  milne38 : MilneADT_I_3_8_GoodReduction
  /-- READING (UNREAD): the fixed-level reading of Milne ADT I.6.5, at every `k` -/
  milne65 : ∀ (k : ℤ) S t, MilneADT_I_6_5_FixedLevelReading k S (curve t)
  /-- PRINT (UNREAD): the local completion statement at every negative `k` -/
  hLC : ∀ k : ℤ, k < 0 → Ms7E12.LocalCompletionPrint k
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
    @Eq35InputsMS7 ℓ (pre2_isElliptic hadm)
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (Ms7E14.riPrints_of_book B r51 milne r23 rlcd rloc rglob rSV)
      (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm) hadm.1
  /-- the reduced (3.5) inputs on the intrinsic odd filter at the fixed support -/
  eq35I : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    @Eq35InputsMS7 ℓ (pre2_isElliptic hadm)
      (intrinsicDataE7 ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
        (avoidSet ℓ h) (hSA (Θ ℓ h hadm hSel hG) hadm.1))
      (Ms7E14.riPrints_of_book B r51 milne r23 rlcd rloc rglob rSV)
      (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm) hadm.1

/-- **The leaves of Theorem 5.3, edition MS7.1** (definition, data): the core fields and the
post leaves of `Ms7Final.RCLeavesMS7`, read at the shared leaves `mglE.toMGL`. -/
structure RCLeavesMS71 (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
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
          (kSelectionG C₀ T) ℓ h δ)) : Type 1
    extends RCLeavesMS71Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF where
  /-- the post leaves over the slot and the odd App F leaves, as in `Ms7Final.RCLeavesMS7` -/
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
      Nonempty (PostLeavesMS7 mglE.toMGL hadm.1 hodd hS2N c
        (oddStagedWithChoices δ (odd2_oddP Lv.P (hM3 Lv) Lv.shimuraEmbeddings
          Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves))
        (odd2_odd_BP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toMs2 Lv.elkik).toOdd2Leaves
          (hB3P (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)))
        (Classical.choice hA) hkA hS (hM3 Lv) hadm Lv.P serre Lv.cmJ milne iwasawa
        (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)
        (Ms7E14.riPrints_of_book B r51 milne r23 rlcd rloc rglob rSV) hES
        (Ms7E12.kummerCorankOneGlue_of_mordellWeil
          (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)) B
        (addrF ℓ h δ hadm
          (idx_companionFactK_of_leaf (kSel := kSelectionG C₀ T) (D₀ := D₀) (hM3 Lv) hadm.1
            (C₀ ℓ hadm.1) (pinLstarG_Lstar _ C₀ hadm.1 h) hodd c)
          hSel hG hodd hS2N c)) ∧
      Nonempty (Ms3OddAppFLeavesE7 (P := Lv.P) (hM := hM3 Lv) (shim := Lv.shimuraEmbeddings)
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

/-- **The leaves of the earlier edition** (definition): every field passed through, the shared
leaves read through `ModularGaloisLeavesE.toMGL`, `hMW` from `hWeil`, `hTr` from `hES`. -/
def RCLeavesMS71.toMS7
    (L : RCLeavesMS71 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF) :
    RCLeavesMS7 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF where
  hlPrint := L.hlPrint
  hMW := Ms7MW.mordellWeilNumberFieldPrint_of_weil L.hWeil
  r51 := L.r51
  r23 := L.r23
  rlcd := L.rlcd
  rloc := L.rloc
  rglob := L.rglob
  rSV := L.rSV
  mgl := L.mglE.toMGL
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  h3 := L.h3
  hmb := L.hmb
  hθ := L.hθ
  hU := L.hU
  milne38 := L.milne38
  milne65 := L.milne65
  hLC := L.hLC
  hTr := Ms7HK.frobeniusTateTracePrint_of_eichlerShimura hES
  hIn := L.hIn
  hH := L.hH
  B := L.B
  rows := L.rows
  eq35 := L.eq35
  eq35I := L.eq35I
  post := L.post

/-- **Theorem 5.3, edition MS7.1** (PROVED): `Ms7Final.restrictedConverseGenuine_of_leavesMS7` at
`RCLeavesMS71.toMS7` and `hES := Ms7HK.eichlerShimuraReduction_of_hasse hHF hTS hFNS`; the
binders are those of MS7 with `hES` replaced by `hHF` (print) and `hTS`, `hFNS` (glue), and the
leaves `RCLeavesMS71`. -/
theorem restrictedConverseGenuine_of_leavesMS71 (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hHF : Ms7HK.HasseFrobeniusQuadratic)
    (hTS : Ms7HK.TateSpecializationFrob) (hFNS : Ms7HK.FrobNonScalarPrime)
    (core : EmptyChain.CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (EmptyChain.coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv core Θ) (hε : UnitFinal Lv core Θ)
    (gen : Ms7E9.CoreGenuine9 core)
    (pins : SetupPins3G Lv (EmptyChain.coordBase6 core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS71 Lv hWN hW hR (EmptyChain.coordBase6 core) C₀ T Θ pins serre milne
      iwasawa (Ms7HK.eichlerShimuraReduction_of_hasse hHF hTS hFNS)
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R core
          (D := pinLstarG (thetaAt Lv (EmptyChain.coordBase6 core) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (Ms7HK.eichlerShimuraReduction_of_hasse hHF hTS hFNS))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS7 Lv hBFH hWN hW hR C₀ T D₀ serre milne iwasawa
    (Ms7HK.eichlerShimuraReduction_of_hasse hHF hTS hFNS) core
    Θ hP hε gen pins hTa L.toMS7

end ZInQ.Contrib.OneProof.Ms71Final
