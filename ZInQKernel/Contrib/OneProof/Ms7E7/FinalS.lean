import ZInQKernel.Contrib.OneProof.Ms7E7.Final
import ZInQKernel.Contrib.OneProof.Ms7E7.Sieved.Constituents

/-!
# The odd App F leaves with the stage form in place of the constituent inputs

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976; the constituent data tex 9618–9873), the
odd source at an actual stage (tex 8930–9010: "It has holomorphic weight `3/2`"), the
unit-squareclass conditions in its Schwartz function (tex 8563–8566, 9094–9098, 9475–9478).

The field `hdata` of `Ms6Final.Ms3OddAppFLeavesBP` asks, eventually on the ultrafilter for every
cutoff, the constituent inputs `SievedConstituentInputs` of the sieved lift (an eigen-constituent
system with the coordinates of `θ B_U` and `θ Θ_J`, their nebentypus, and the local structure at
the added primes). Here they are PROVED (`Ms7E7.sievedConstituentInputs_of_stageForm`) from

* the printed leaves already among the fields of the leaves: `mgl` (the modular Galois
  representations of the constituents), `hθ` (the theta multiplier law), `hU` (unary theta
  series);
* the coefficient field `Ms3AddrEven.coeffRealization` (CONSTRUCTED);
* ONE manuscript input at each stage, the earlier isolated statement
  `Ms3HalfWeight.OddStageForm` (tex 8930–9010, 9450–9480, 9618–9622): the stage series is a form
  of weight `3/2` whose level primes are not good, with character `±η` at the good primes, and
  the unary coefficient function is an odd Dirichlet character.

* `faithfulPlace` (definition): the coefficient place of the actual stages of a faithful input;
* `Ms3OddAppFLeavesE7` (definition, data): `refsOdd` and the stage forms;
* **`Ms3OddAppFLeavesE7.toBP`** (definition, PROVED content): the MS6 leaves
  `Ms3OddAppFLeavesBP` (the adapter producing the replaced MS6 input `hdata`);
* `RCLeavesE7S` (definition, data), `RCLeavesE7S.toE7` (definition),
  **`restrictedConverseGenuine_of_leavesE7S`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E7

open scoped WeierstrassCurve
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
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevel neZero_level isElliptic_EcurveZ)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Calibration (KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta OddStageForm)
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOdd SievedConstituentInputs)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final

/-! ## The odd App F leaves at one setup -/

section OddLeaves

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}

/-- **The coefficient place of the actual stages of a faithful input** (definition): the place
above two of the character field of the stages (`OddPkg.actualPlace`). -/
abbrev faithfulPlace {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaBound.ThetaSideFaithful I s) :=
  ZInQ.Manuscript.RC.Ms2Constituents.OddPkg.actualPlace Φ.hN (Φ.H 0) Φ.F.signs

/-- **The odd App F leaves at one setup with the stage forms** (definition, data): the row
references at the extra indices (as `Ms3OddAppFLeavesBP.refsOdd`) and, eventually on the
ultrafilter, the manuscript's statement that the actual stage form is a form of weight `3/2`
with odd unary character (`Ms3HalfWeight.OddStageForm`, tex 8930–9010, 9450–9480,
9618–9622), at the type data of the canonical label data. -/
structure Ms3OddAppFLeavesE7 (hK : KSpec (kSelectionG C₀ T))
    (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome) :
    Type 1 where
  /-- the extended row references at the extra indices -/
  refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
    (extraRows_hSunitP s hadm X) selOdd
  /-- MANUSCRIPT (tex 8930–9010, 9450–9480, 9618–9622): the actual stage form is a form of
  weight `3/2` and its unary coefficient function is an odd Dirichlet character -/
  stageForm : ∀ᶠ θ in (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
    let _ := neZero_newformLevel P hadm.1
    let _ := neZero_level P hadm.1
    let _ := isElliptic_EcurveZ hadm.1
    OddStageForm (V := faithfulPlace (odd2_faithful X))
      ((canonCoordInputsK (pinLstarG (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X))
        (odd2_odd_BP P hM shim car fal s hadm hSel X hB)).labelData.T₁ θ)
      (odd2_stage X θ)

/-- **The MS6 odd App F leaves from the stage forms** (definition; the adapter producing the MS6
input `Ms3OddAppFLeavesBP`, in particular its field `hdata`): at every stage where the stage form
holds, the constituent inputs of the sieved lift are `sievedConstituentInputs_of_stageForm` at
the coefficient field `Ms3AddrEven.coeffRealization`, with the unit support in the type modulus
(`LabelData.T₁_m`) and the good primes of the type data good for the actual stage
(`w4o_hgood_of`). -/
def Ms3OddAppFLeavesE7.toBP {hK : KSpec (kSelectionG C₀ T)}
    {s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)} {hadm : Adm ℓ}
    {hSel : SelmerCorankOne (Ecurve ℓ)} {X : Odd2Leaves P hM hadm.1 s}
    {hB : supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B} {δ : ℤ}
    {hodd : ¬ ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)}
    {selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome}
    (O : Ms3OddAppFLeavesE7 (shim := shim) (car := car) (fal := fal) hK s hadm hSel X hB hodd hℓ
      c selOdd)
    (mgl : ModularGaloisLeaves) (hθ : ThetaMultiplierLaw) (hUn : ShimuraUnaryTheta) :
    Ms3OddAppFLeavesBP (shim := shim) (car := car) (fal := fal) hK s hadm hSel X hB hodd hℓ c
      selOdd where
  refsOdd := O.refsOdd
  hdata := fun Wc => O.stageForm.mono fun θ hst => by
    let _ := neZero_newformLevel P hadm.1
    let _ := neZero_level P hadm.1
    let _ := isElliptic_EcurveZ hadm.1
    exact ⟨sievedConstituentInputs_of_stageForm (V := faithfulPlace (odd2_faithful X)) mgl
      (Ms3AddrEven.coeffRealization _) hθ hUn hst
      (fun q hq => by
        rw [AddressGenuine.LabelData.T₁_m]
        exact dvd_mul_of_dvd_left (AddressLeaf.dvd_modOf_of_mem hq) _)
      (fun r hr => (MsOddModel.actualS_good _ _ r).mpr
        (w4o_hgood_of (odd2_faithful X) _ θ (w4o_unit_dvd_of (odd2_faithful X) _ rfl) rfl r
          hr))⟩

end OddLeaves

/-! ## The leaves with the stage forms -/

/-- **The leaves of Theorem 5.3 with (F.3), (3.5) at the fixed support and the stage forms**
(definition, data): the core fields of `RCLeavesE7` and the post leaves with the odd App F leaves
`Ms3OddAppFLeavesE7` (the stage forms in place of the constituent inputs). -/
structure RCLeavesE7S (Lv : GenusLeaves) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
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
    extends RCLeavesE7Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF where
  /-- the post leaves over the slot and the odd App F leaves with the stage forms, at every `δ`
  that is the least visible depth over the intrinsic odd filter of the guarded setup -/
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
        riPrints hES hK1 B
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

/-- **The leaves `RCLeavesE7` from the stage-form leaves** (definition): the core fields, and the
post leaves with the odd App F leaves mapped by `Ms3OddAppFLeavesE7.toBP` (at the fields `mgl`,
`hθ`, `hU`). -/
def RCLeavesE7S.toE7 (L : RCLeavesE7S Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF) :
    RCLeavesE7 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa hES addrF where
  toRCLeavesE7Core := L.toRCLeavesE7Core
  post := fun ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS =>
    ⟨(L.post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS).1,
      (L.post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS).2.map
        fun O => O.toBP L.mgl L.hθ L.hU⟩

/-- **Theorem 5.3 with the central normalizations at `ℓ > 0`, no pad places, (F.3) and (3.5) at
the fixed support, and the constituent data of the sieved lift from the stage forms** (PROVED):
`restrictedConverseGenuine_of_leavesE7` at `RCLeavesE7S.toE7`. -/
theorem restrictedConverseGenuine_of_leavesE7S (Lv : GenusLeaves)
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
    (L : RCLeavesE7S Lv hWN hW hR (EmptyChain.coordBase6 core) C₀ T Θ pins serre milne
      iwasawa hES
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        ms6_postAddr (ℓ := ℓ) (h := h) (δ := δ) Lv core
          (EmptyChain.coreRegular6_of_unit core hP hε) Θ hadm hcf hSel hG hodd hS2N c hES)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesE7 Lv hBFH hWN hW hR C₀ T D₀ serre milne iwasawa hES core
    hP hε Θ pins hTa L.toE7

end ZInQ.Contrib.OneProof.Ms7E7
