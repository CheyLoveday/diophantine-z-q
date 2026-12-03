import ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN

/-!
# Theorem 5.3, edition MS7.7, second part: the old leaves give the new ones

* `RCLeavesMS78Core.toN`, `RCLeavesMS78.toN` (definitions): the leaves `RCLeavesMS78Core`,
  `RCLeavesMS78` give `RCLeavesMS78NCore`, `RCLeavesMS78N` (the calibration inputs through
  `Eq35InputsMS77M.toN` and `Ms7Mx.RSV.PostLeavesMS75M.toN`, every other field copied);
* **`restrictedConverseGenuine_of_leavesMS78_of_N`** (PROVED): the theorem
  `restrictedConverseGenuine_of_leavesMS78` (its type, binder for binder) from
  `restrictedConverseGenuine_of_leavesMS78N`.

Kinds: definitions and PROVED.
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
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.GenuineSelmerW (hS2N_of_avoidSet_subset)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves genusOddInstance_of_leaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7
open ZInQ.Contrib.OneProof.Ms7E1 (Scalar32Family LowerBoundFamily scalar32Family_of_three
  lowerBoundFamily_of_three)
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinal UnitFinal w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms7Final (hstar_withChoices_ne_zero)
open ZInQ.Contrib.OneProof.Ms72Final (TateRepIntertwining eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final
open ZInQ.Contrib.OneProof.Ms75Final
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77 CalibrationBookPropsU4)

variable {Lv : GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
  {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ThetaFamG Lv D₀ C₀ T}
  {pins : SetupPins74 Lv D₀ C₀ T Θ} {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {rloc : MilneLocalFiniteness} {rglob : MilneGlobalFiniteness}
  {p51 : Ms7E20.MilneADT_I_5_1_tc} {B : CalibrationBookProps}
  {hES : EichlerShimuraReduction}
  {hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae} {hPT : Ms7Mx.E6.PoitouTateH2Tail}
  {hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K)}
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

/-- **The old core leaves give the new ones** (definition): `eq35` through
`Eq35InputsMS77M.toN`, every other field copied. -/
def RCLeavesMS78Core.toN
    (L : RCLeavesMS78Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    RCLeavesMS78NCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF where
  hlPrint := L.hlPrint
  hWeil := L.hWeil
  mglR := L.mglR
  miyake := L.miyake
  h3 := L.h3
  p38 := L.p38
  milne65 := L.milne65
  hIn := L.hIn
  rows := L.rows
  eq35 ℓ hadm hSel h hG :=
    @Eq35InputsMS77M.toN ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ (L.eq35 ℓ hadm hSel h hG)
  eq35I := L.eq35I

/-- **The old leaves give the new ones** (definition): the core through `RCLeavesMS78Core.toN`,
the post leaves through `Ms7Mx.RSV.PostLeavesMS75M.toN`, the odd App F leaves copied. -/
def RCLeavesMS78.toN
    (L : RCLeavesMS78 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    RCLeavesMS78N Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF where
  toRCLeavesMS78NCore := L.toRCLeavesMS78Core.toN
  post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS :=
    ⟨(L.post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS).1.map Ms7Mx.RSV.PostLeavesMS75M.toN,
      (L.post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS).2⟩

/-- **The theorem with the old leaves from the new one** (PROVED): every old leaf gives a new
leaf (`RCLeavesMS78.toN`), so `restrictedConverseGenuine_of_leavesMS78N` implies
`restrictedConverseGenuine_of_leavesMS78`; the type below is that of the latter, binder for
binder. -/
theorem restrictedConverseGenuine_of_leavesMS78_of_N :
    type_of% @restrictedConverseGenuine_of_leavesMS78 :=
  fun Lv hWN hW hR hA C₀ T D₀ serre q21 q23 q28 jw nsw rloc rglob p51 B hPT hD hDT K Θ hP hε pins
    hTa L =>
  restrictedConverseGenuine_of_leavesMS78N Lv hWN hW hR hA C₀ T D₀ serre q21 q23 q28 jw nsw rloc
    rglob p51 B hPT hD hDT K Θ hP hε pins hTa L.toN

end ZInQ.Contrib.OneProof.Ms78Final
