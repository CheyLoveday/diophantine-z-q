import ZInQKernel.Contrib.OneProof.Ms78Final.LeavesN3
import ZInQKernel.Contrib.OneProof.Ms78Final.FinalN2
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Selection
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Post

/-!
# Theorem 5.3, edition MS7.7, second part: the assembly over the genus leaves with Shimura's rows at
their consumed instances, with the moving congruence

The assembly `restrictedConverseGenuine_of_leavesMS78N3gen` repeated on the leaves
`RCLeavesMS78N3`. The proof is that of `Ms78Final.FinalN2`, verbatim, with the `…G3` copies over
the genus leaves `GenusLeavesG3` (`Ms7Mx/G3a/C`) and the (3.5) leaf from
`G3a.Eq35InputsMS77MCQ.toLeaf Lv.P` (the moving congruence at the fixed moving constant; the
finiteness of Ш at the ring instances from Kolyvagin), and the odd App F leaves from their row
references (`Ms3OddAppFLeavesE7R.toE7G3`, the stage forms PROVED).

* `RCLeavesMS78N3Core.hMW`, `.S`, `.h9`, `.X`, `.auxEvenP`, `.oddPreE7`, `.preAt`,
  `RCLeavesMS78N3.postAt`, `RCLeavesMS78N3.toRCLeavesBrO` (PROVED / definitions);
* **`restrictedConverseGenuine_of_leavesMS78N3gen`** (PROVED).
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
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG3 genusOddInstance_of_leavesG3)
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
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalG3 UnitFinalG3 w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms7Final (hstar_withChoices_ne_zero)
open ZInQ.Contrib.OneProof.Ms72Final (TateRepIntertwining eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final
open ZInQ.Contrib.OneProof.Ms75Final
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

variable {Lv : GenusLeavesG3} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
  {hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ThetaFamGG3 Lv D₀ C₀ T}
  {pins : SetupPins74G3 Lv D₀ C₀ T Θ} {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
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
      (hodd : ¬ ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataE
        ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ)}

/-- **Mordell–Weil over number fields** (PROVED from `hWeil`,
`Ms7MW.mordellWeilNumberFieldPrint_of_weil`). -/
theorem RCLeavesMS78N3Core.hMW
    (L : RCLeavesMS78N3Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint :=
  Ms7MW.mordellWeilNumberFieldPrint_of_weil L.hWeil

/-- **(3.2) at the curve's level `N₀ ℓ`** (PROVED): from (3.2) at `3ℓ` (`h3`) and the level
support, PROVED from the genus leaves (`Ms7Mx.Small.hmb3_of_genusLeavesG3`,
`levelSupport3_of_minimalBad3`). -/
theorem RCLeavesMS78N3Core.S
    (L : RCLeavesMS78N3Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    Scalar32Family C₀ :=
  scalar32Family_of_three (levelSupport3_of_minimalBad3 (Ms7Mx.Small.hmb3_of_genusLeavesG3 Lv)) L.h3

/-- **(E.9) at every admissible `ℓ`** (PROVED): from (3.2) at `3ℓ` alone. -/
theorem RCLeavesMS78N3Core.h9
    (L : RCLeavesMS78N3Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    LowerBoundFamily C₀ :=
  lowerBoundFamily_of_three Lv.P L.h3

/-- The theta-side leaves at a guarded setup, from the rows (definition). -/
abbrev RCLeavesMS78N3Core.X
    (L : RCLeavesMS78N3Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) : Odd2Leaves Lv.P (hM3G3 Lv) hadm.1 (Θ ℓ h hadm hSel hG) :=
  (L.rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik

/-- The inputs of the auxiliary factor and the even upper estimate over the guarded base bound by
one representative (definition; as `Ms74Final.RCLeavesMS74Core.auxEvenP`). -/
def RCLeavesMS78N3Core.auxEvenP
    (L : RCLeavesMS78N3Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (r : ℕ → ℤ → ℤ) : Ms7Mx.WaldNV.W2fInputsGW (thetaPt (base3GG3 Lv D₀ C₀ T) r) C₀ T where
  prints := Lv.P
  modular := hM3G3 Lv
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := L.S
  joint := (L.mglR.toE hD).toMGL.carayol
  miyake := L.miyake
  oldspacePS := Ms7Mx.R1.casselmanOldspacePS_proved
  partition := fun _ hadm h _ => partitionPtG3 r hadm.1 h

/-- **The constants and the estimates (F.3), (3.5) on the intrinsic filter at the fixed support,
at a guarded index** (definition; as `Ms74Final.RCLeavesMS74Core.oddPreE7`, with (3.5) the field
`eq35I`). -/
def RCLeavesMS78N3Core.oddPreE7
    (L : RCLeavesMS78N3Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    OddPreLeavesE7 ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSA (Θ ℓ h hadm hSel hG) hadm.1) :=
  oddPreLeavesE7_of_targets
    (Ms7Mx.WaldNV.f3_intrinsic_atE7AtG3 Lv.P (hM3G3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hWN hW hR
      (L.S ℓ hadm) (L.mglR.toE hD).toMGL.carayol
      L.miyake Ms7Mx.R1.casselmanOldspacePS_proved
      (Nonvanishing.FromRC8.hoffsteinLuo_of_curve
        (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint (hM3G3 Lv)
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)))
    (L.eq35I ℓ hadm hSel h hG)

/-- **The pre leaves at a guarded index, at the reduction** (PROVED; as
`Ms74Final.RCLeavesMS74Core.preAt`, the (3.5) leaf from
`G3a.Eq35InputsMS77MCQ.toLeaf Lv.P`). -/
theorem RCLeavesMS78N3Core.preAt
    (L : RCLeavesMS78N3Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    PreLeavesT Eq35LeafS3V
      ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h) :=
  { stage_support := stageSupport_canonDataK
      (pinLstarG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSpecMG Lv.P C₀ T) ℓ h
    aux_factor := Ms7Mx.WaldNV.w2f_aux_factorGW (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    even_upper := Ms7Mx.WaldNV.w2f_even_upperGW (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    odd_staged := ⟨odd2_oddPG3 Lv.P (hM3G3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩
    eq35 := @Ms7Mx.G3a.Eq35InputsMS77MCQ.toLeaf ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ _ Lv.P
      L.hMW (L.eq35 ℓ hadm hSel h hG) }

/-- **The post leaves at a guarded index, at the reduction** (PROVED; the proof of
`Ms74Final.RCLeavesMS74.postAt`, with the narrowed post leaves read through
`Ms7Mx.CalN.PostLeavesMS75MF.toPostLeavesTCEAt`, Milne I.3.8 from its form over `K_v`
(`Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv`) and the local completion print PROVED
(`Ms7E20.hLC_proof`)). -/
theorem RCLeavesMS78N3.postAt
    (L : RCLeavesMS78N3 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (δ : ℤ)
    (hδ : IsLeast (AppGEndpoints.DepthSet
      ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonPG3 Lv.P (hM3G3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG))) δ)
    (hU : ¬ ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit) :
    EmptyChain.PostLeavesTCE Ms7E3.ClrConstructionE3
        ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) ∧
      IntrinsicFinalLeaves
        ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (oddI_canonPG3 Lv.P (hM3G3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
          Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)) := by
  have hM := hM3G3 Lv
  have hBp : supportOfK (kSelectionG C₀ T) ℓ h ⊆ (Θ ℓ h hadm hSel hG).s.B :=
    hB74G3 (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
  have c : CompanionLeaf
      ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) :=
    companionLeaf_canonDataK
      (pinLstarG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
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
      ⟨odd2_oddPG3 Lv.P hM Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
        (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩ δ
  have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S :=
    hS2N_of_avoidSet_subset Lv.P.bcdt hadm.1
      (avoidSet_subset_supportOfK (kSelectionG C₀ T) ℓ h)
  obtain ⟨hA, hkS, -⟩ := Ms7Mx.WaldNV.exists_selection_kSelectionGAt (C₀ := C₀) (T := T) (h := h) hadm.1
    (rootNumberNode_proof Lv.P ℓ hadm hSel) hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR
    (L.h9 ℓ hadm)
    (fun p hp => avoidSet_prime p (hTa ℓ h hp))
  have hC : (C₀ ℓ hadm.1).Lstar =
      ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).Lstar :=
    dataMG_Lstar _ C₀ T hadm.1 h δ
  obtain ⟨⟨p⟩, ⟨oR⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hS2N c hA hkS
    (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
  let o := oR.toE7G3 (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
    (fal := Lv.faltingsRigidity)
  have hmods := oddModels_intrinsicE7G3 (shim := Lv.shimuraEmbeddings)
    (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecMG Lv.P C₀ T)
    (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp hU hadm.1 c
    (L.oddPreE7 hadm hSel hG).h33 (L.oddPreE7 hadm hSel hG).h35 hδ
    (selOdd3PG3 Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
    (o.toBP (L.mglR.toE hD).toMGL hθ₀ hU₀).refsOdd (o.toBP (L.mglR.toE hD).toMGL hθ₀ hU₀).hdata
  refine ⟨p.toPostLeavesTCEAt (kSpecMG Lv.P C₀ T)
    (hstar_withChoices_ne_zero (D := pinLstarG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSel := kSelectionG C₀ T) δ hG) hmods hWN hW hR Lv.P.bcdt hC hθ₀ hU₀
    (Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv L.p38) (L.milne65 _)
    (Ms7E12.hCe_of_print Ms7E20.hLC_proof _)
    (Ms7E12.hCS_of_print Ms7E20.hLC_proof _)
    (Ms7HK.frobeniusTateTracePrint_of_eichlerShimura hES) L.hIn
    ZInQ.Contrib.CloudB3RC53.WeilIsogeny.hasseBoundProved_proof, ?_⟩
  exact
    { vis := ⟨0, vis_intrinsic_atPG3 (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
        (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) δ
        hadm.1⟩
      sqfree := fun _ _ hd => hd.1.2.1
      address := fun _ =>
        Ms7Mx.WaldNV.addressDensityLeafI_atAt hWN hW hR Lv.P.bcdt
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
          (GlueSweep.Ana.levelSupport_of_modularNewform hM)
          (canonCoordInputsK (pinLstarG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
            (kSpecMG Lv.P C₀ T) hadm.1 c hU
            (oddStagedWithChoices δ (odd2_oddPG3 Lv.P hM Lv.shimuraEmbeddings
              Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
              (L.X hadm hSel hG)))
            (odd2_odd_BPG3 Lv.P (hM3G3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
              Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp))
          (C₀ ℓ hadm.1) hC c hU hmods
          (fun hk G => ⟨w7c_models (kSpecMG Lv.P C₀ T) (L.mglR.toE hD).toMGL hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
              (ms4_postEven (kSpecMG Lv.P C₀ T) hθ₀ hU₀ hadm.1 hU c _ _ (Classical.choice hA)
                hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)) hk G,
            w7c_kSplitSeed (kSpecMG Lv.P C₀ T) (L.mglR.toE hD).toMGL hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
              (ms4_postHalf (kSpecMG Lv.P C₀ T) hθ₀ hU₀ hadm.1 hU c _ _) hk G⟩) }

/-- **The leaves of the assembly from `RCLeavesMS78N3`** (definition; as
`Ms74Final.RCLeavesMS74.toRCLeavesBrO`, at the stagewise leaf `Eq35LeafS3V`). -/
def RCLeavesMS78N3.toRCLeavesBrO
    (L : RCLeavesMS78N3 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h) :
    RCLeavesBrOG3 Eq35LeafS3V (fun _ W => EmptyChain.PostLeavesTCE Ms7E3.ClrConstructionE3 W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := Lv.shimuraEmbeddings
  carayolEulerFactors := Lv.carayolEulerFactors
  faltingsRigidity := Lv.faltingsRigidity
  data := dataMG (thetaDataG3 Lv D₀ C₀ T Θ) C₀ T
  pre ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_atG3 Θ hadm hSel hG]
    exact L.preAt hadm hSel hG
  oddI ℓ hadm hSel h hG := oddI_canonPG3 Lv.P (hM3G3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
    Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_sub ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_atG3 Θ hadm hSel hG]
    exact oddI_canon_subPG3 (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_F5 ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_atG3 Θ hadm hSel hG]
    exact ⟨_, f5_intrinsic_atE7G3 (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
      (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
      ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).δo) hadm.1
      (L.oddPreE7 hadm hSel hG).h33 (L.oddPreE7 hadm hSel hG).h35⟩
  post ℓ hadm hSel h hG δ hδ hU := by
    rw [dataMG_thetaData_atG3 Θ hadm hSel hG] at hδ hU ⊢
    exact L.postAt hBFH hTa hadm hSel hG δ hδ hU

/-- **Theorem 5.3, edition MS7.5, at given slot address data, with Waldspurger's input at the
instances read and Milne's identity at the finiteness of Ш** (PROVED): the pad-free assembly
`EmptyChain.restrictedConverseGenuine_of_leavesBrOEG3` at `RCLeavesMS78N3.toRCLeavesBrO`, with the
stagewise (3.5) leaf `Eq35LeafS3V` and the clearing callback
`Ms7E3.constructionClearingCallback`. -/
theorem restrictedConverseGenuine_of_leavesMS78N3gen (Lv : GenusLeavesG3)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamGG3 Lv D₀ C₀ T) (pins : SetupPins74G3 Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3) (milne : MilneADT_I_2_8)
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
      (hodd : ¬ ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataE
        ((dataMG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAtG3 Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ))
    (L : RCLeavesMS78N3 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B
      hES hD hPT hDT addrF) :
    RestrictedConverseGenuine :=
  EmptyChain.restrictedConverseGenuine_of_leavesBrOEG3 Lv.P (L.toRCLeavesBrO hBFH hTa)
    (fun _ _ h => Eq35LeafS3V.toTarget h) Ms7E3.constructionClearingCallback (fun _ _ h => h)

end ZInQ.Contrib.OneProof.Ms78Final
