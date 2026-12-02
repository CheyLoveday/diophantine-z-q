import ZInQKernel.Contrib.OneProof.Ms78Final.LeavesN5
import ZInQKernel.Contrib.OneProof.Ms78Final.FinalN2
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Selection
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Post

/-!
# Theorem 5.3, edition MS7.7, second part, edition B: the assembly

The assembly `restrictedConverseGenuine_of_leavesMS78N5gen` on the leaves `RCLeavesMS78N5`. The
proof is that of edition A's (`Ms78Final.FinalN4`, itself G2″'s `FinalN2` with the `…G4` copies),
verbatim, with the `…NB` copies (`Ms7Mx/G5/C`), `P.oddModular` (the theorem
`BCNB.PrintsNB.oddModular`, from the field `es24`) in place of the field `P.bcdt`, the
stagewise (3.5) leaf without `central` (`R16.LeafNC.Eq35LeafS3W`, its target by
`Eq35LeafS3W.toTarget`), and the oddness of the prepared twists of the headline's data (`2` lies in
the avoidance set) for the finiteness of Ш at the ring instances.

* `RCLeavesMS78N5Core.hMW`, `.S`, `.h9`, `.X`, `.auxEvenP`, `.oddPreE7`, `.preAt`,
  `RCLeavesMS78N5.postAt`, `RCLeavesMS78N5.toRCLeavesBrO` (PROVED / definitions);
* **`restrictedConverseGenuine_of_leavesMS78N5gen`** (PROVED).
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
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevelNB neZero_levelNB isElliptic_EcurveZ)
open ZInQ.Contrib.OneProof.GenuineSelmerW (hS2N_of_avoidSet_subsetNB)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB genusOddInstance_of_leavesNB)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7
open ZInQ.Contrib.OneProof.Ms7E1 (Scalar32Family LowerBoundFamily scalar32Family_of_three
  lowerBoundFamily_of_threeNB)
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalNB UnitFinalNB w6hAddrData_ofCore6RNB)
open ZInQ.Contrib.OneProof.Ms7Final (hstar_withChoices_ne_zero)
open ZInQ.Contrib.OneProof.Ms72Final (TateRepIntertwining eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final
open ZInQ.Contrib.OneProof.Ms75Final
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

variable {Lv : GenusLeavesNB} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
  {hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ThetaFamGNB Lv D₀ C₀ T}
  {pins : SetupPins74NB Lv D₀ C₀ T Θ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At}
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
      (hodd : ¬ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataENB
        ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ)}

/-- **Mordell–Weil over number fields** (PROVED from `hWeil`,
`Ms7MW.mordellWeilNumberFieldPrint_of_weil`). -/
theorem RCLeavesMS78N5Core.hMW
    (L : RCLeavesMS78N5Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint :=
  Ms7MW.mordellWeilNumberFieldPrint_of_weil L.hWeil

/-- **(3.2) at the curve's level `N₀ ℓ`** (PROVED): from (3.2) at `3ℓ` (`h3`) and the level
support, PROVED from the genus leaves (`Ms7Mx.Small.hmb3_of_genusLeavesNB`,
`levelSupport3_of_minimalBad3`). -/
theorem RCLeavesMS78N5Core.S
    (L : RCLeavesMS78N5Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    Scalar32Family C₀ :=
  scalar32Family_of_three (levelSupport3_of_minimalBad3 (Ms7Mx.Small.hmb3_of_genusLeavesNB Lv)) L.h3

/-- **(E.9) at every admissible `ℓ`** (PROVED): from (3.2) at `3ℓ` alone. -/
theorem RCLeavesMS78N5Core.h9
    (L : RCLeavesMS78N5Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    LowerBoundFamily C₀ :=
  lowerBoundFamily_of_threeNB Lv.P L.h3

/-- The theta-side leaves at a guarded setup, from the rows (definition). -/
abbrev RCLeavesMS78N5Core.X
    (L : RCLeavesMS78N5Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) : Odd2LeavesNB Lv.P (hM3NB Lv) hadm (Θ ℓ h hadm hSel hG) :=
  (L.rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik

/-- The inputs of the auxiliary factor and the even upper estimate over the guarded base bound by
one representative (definition; as `Ms74Final.RCLeavesMS74Core.auxEvenP`). -/
def RCLeavesMS78N5Core.auxEvenP
    (L : RCLeavesMS78N5Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (r : ℕ → ℤ → ℤ) : Ms7Mx.WaldNV.W2fInputsGWNB (thetaPt (base3GNB Lv D₀ C₀ T) r) C₀ T where
  prints := Lv.P
  modular := hM3NB Lv
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := L.S
  joint := (L.mglR.toE hD).toMGL.carayol
  miyake := L.miyake
  oldspacePS := Ms7Mx.R1.casselmanOldspacePS_proved
  partition := fun _ hadm h _ => partitionPtNB r hadm.1 h

/-- **The constants and the estimates (F.3), (3.5) on the intrinsic filter at the fixed support,
at a guarded index** (definition; as `Ms74Final.RCLeavesMS74Core.oddPreE7`, with (3.5) the field
`eq35I`). -/
def RCLeavesMS78N5Core.oddPreE7
    (L : RCLeavesMS78N5Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    OddPreLeavesE7 ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSA (Θ ℓ h hadm hSel hG) hadm.1) :=
  oddPreLeavesE7_of_targets
    (Ms7Mx.WaldNV.f3_intrinsic_atE7AtNB Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hWN hW hR
      (L.S ℓ hadm) (L.mglR.toE hD).toMGL.carayol
      L.miyake Ms7Mx.R1.casselmanOldspacePS_proved
      (Nonvanishing.FromRC8.hoffsteinLuo_of_curveNB
        (TwistDictionary.hoffsteinLuoCurve_of_printNB L.hlPrint (hM3NB Lv)
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)))
    (L.eq35I ℓ hadm hSel h hG)

/-- **The pre leaves at a guarded index, at the reduction** (PROVED; as
`Ms74Final.RCLeavesMS74Core.preAt`, the (3.5) leaf from
`G3a.Eq35InputsMS77MCQNB.toLeaf Lv.P`). -/
theorem RCLeavesMS78N5Core.preAt
    (L : RCLeavesMS78N5Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    PreLeavesT ZInQKernel.OneProof.R16.LeafNC.Eq35LeafS3W
      ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h) :=
  { stage_support := stageSupport_canonDataKNB
      (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSpecMGNB Lv.P C₀ T) ℓ h
    aux_factor := Ms7Mx.WaldNV.w2f_aux_factorGWNB (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    even_upper := Ms7Mx.WaldNV.w2f_even_upperGWNB (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    odd_staged := ⟨odd2_oddPNB Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩
    eq35 := @Ms7Mx.G3a.Eq35InputsMS77MCQNB.toLeaf ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ _ Lv.P
      (fun d hd => Int.not_even_iff_odd.mp fun he =>
        (hd.1.2.2 2 (ZInQ.Manuscript.RC.Wiring.KernelFields.S0_subset_avoidSet ℓ h
          (by simp [ZInQ.Manuscript.RC.Wiring.S0]))).1 (by exact_mod_cast even_iff_two_dvd.mp he))
      L.hMW (L.eq35 ℓ hadm hSel h hG) }

/-- **The post leaves at a guarded index, at the reduction** (PROVED; the proof of
`Ms74Final.RCLeavesMS74.postAt`, with the narrowed post leaves read through
`Ms7Mx.CalN.PostLeavesMS75MFNB.toPostLeavesTCEAt`, Milne I.3.8 from its form over `K_v`
(`Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv`) and the local completion print PROVED
(`Ms7E20.hLC_proof`)). -/
theorem RCLeavesMS78N5.postAt
    (L : RCLeavesMS78N5 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (hPk : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      Ms7Mx.MQ.PackageSlotPk (EmptyChain.w6hPkgENB (companionFactSeven_of_companionLeaf c hodd) hS2N
        serre Lv.cmJ hadm (frobTrace3 hES ℓ) milne iwasawa
        (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSelectionG C₀ T) ℓ h δ)
        (addrF ℓ h δ hadm hcf hSel hG hodd hS2N c)))
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (δ : ℤ)
    (hδ : IsLeast (AppGEndpoints.DepthSet
      ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonPNB Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG))) δ)
    (hU : ¬ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit) :
    EmptyChain.PostLeavesTCE Ms7E3.ClrConstructionE3
        ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) ∧
      IntrinsicFinalLeaves
        ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (oddI_canonPNB Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
          Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)) := by
  have hM := hM3NB Lv
  have hBp : supportOfK (kSelectionG C₀ T) ℓ h ⊆ (Θ ℓ h hadm hSel hG).s.B :=
    hB74NB (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
  have c : CompanionLeaf
      ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) :=
    companionLeaf_canonDataKNB
      (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSpecMGNB Lv.P C₀ T)
      (Nonvanishing.FromRC8.hoffsteinLuo_of_curveNB
        (TwistDictionary.hoffsteinLuoCurve_of_printNB L.hlPrint hM
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved))
      (Nonvanishing.FromRC8.bfhTwistSign_of_curveNB
        (TwistDictionary.twistedRootNumberCurve_of_printNB
          PrintsAnalytic.twistedFunctionalEquation_proved hM
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
        (GlueSweep.Ana.levelSupport_of_modularNewformNB hM))
      Lv.P.oddModular
      (fun _ hA => PrintsAnalytic.exists_rootNumberNB hM
        ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
      hadm (rootNumberNode_proofNB Lv.P ℓ hadm hSel) hG
      ⟨odd2_oddPNB Lv.P hM Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
        (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩ δ
  have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S :=
    hS2N_of_avoidSet_subsetNB Lv.P.oddModular hadm
      (avoidSet_subset_supportOfK (kSelectionG C₀ T) ℓ h)
  obtain ⟨hA, hkS, -⟩ := Ms7Mx.WaldNV.exists_selection_kSelectionGAtNB (C₀ := C₀) (T := T) (h := h) hadm
    (rootNumberNode_proofNB Lv.P ℓ hadm hSel) hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR
    (L.h9 ℓ hadm)
    (fun p hp => avoidSet_prime p (hTa ℓ h hp))
  have hC : (C₀ ℓ hadm.1).Lstar =
      ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).Lstar :=
    dataMG_Lstar _ C₀ T hadm.1 h δ
  obtain ⟨⟨pP⟩, ⟨oR⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hS2N c hA hkS
    (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
  let p := pP.toMF (hPk ℓ h δ hadm _ hSel hG hU hS2N c)
  let o := oR.toE7 (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
    (fal := Lv.faltingsRigidity)
  have hmods := oddModels_intrinsicE7NB (shim := Lv.shimuraEmbeddings)
    (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecMGNB Lv.P C₀ T)
    (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp hU hadm.1 c
    (L.oddPreE7 hadm hSel hG).h33 (L.oddPreE7 hadm hSel hG).h35 hδ
    (selOdd3PNB Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm hG)
    (o.toBP (L.mglR.toE hD).toMGL hθ₀ hU₀).refsOdd (o.toBP (L.mglR.toE hD).toMGL hθ₀ hU₀).hdata
  refine ⟨p.toPostLeavesTCEAt (kSpecMGNB Lv.P C₀ T)
    (hstar_withChoices_ne_zero (D := pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSel := kSelectionG C₀ T) δ hG) hmods hWN hW hR Lv.P.oddModular hC hθ₀ hU₀
    (Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv L.p38) (L.milne65 _)
    (Ms7E12.hCe_of_print Ms7E20.hLC_proof _)
    (Ms7E12.hCS_of_print Ms7E20.hLC_proof _)
    (Ms7HK.frobeniusTateTracePrint_of_eichlerShimura hES) L.hIn
    ZInQ.Contrib.CloudB3RC53.WeilIsogeny.hasseBoundProved_proof, ?_⟩
  exact
    { vis := ⟨0, vis_intrinsic_atPNB (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
        (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) δ
        hadm.1⟩
      sqfree := fun _ _ hd => hd.1.2.1
      address := fun _ =>
        Ms7Mx.WaldNV.addressDensityLeafI_atAtNB (hadm := hadm) hWN hW hR Lv.P.oddModular
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
          (GlueSweep.Ana.levelSupport_of_modularNewformNB hM)
          (canonCoordInputsKNB (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
            (kSpecMGNB Lv.P C₀ T) hadm.1 c hU
            (oddStagedWithChoices δ (odd2_oddPNB Lv.P hM Lv.shimuraEmbeddings
              Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
              (L.X hadm hSel hG)))
            (odd2_odd_BPNB Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
              Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp))
          (C₀ ℓ hadm.1) hC c hU hmods
          (fun hk G => ⟨w7c_modelsNB (kSpecMGNB Lv.P C₀ T) (L.mglR.toE hD).toMGL hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
              (ms4_postEvenNB (kSpecMGNB Lv.P C₀ T) hθ₀ hU₀ hadm.1 hU c _ _ (Classical.choice hA)
                hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)) hk G,
            w7c_kSplitSeedNB (kSpecMGNB Lv.P C₀ T) (L.mglR.toE hD).toMGL hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
              (ms4_postHalfNB (kSpecMGNB Lv.P C₀ T) hθ₀ hU₀ hadm.1 hU c _ _) hk G⟩) }

/-- **The leaves of the assembly from `RCLeavesMS78N5`** (definition; as
`Ms74Final.RCLeavesMS74.toRCLeavesBrO`, at the stagewise leaf `Eq35LeafS3V`). -/
def RCLeavesMS78N5.toRCLeavesBrO
    (L : RCLeavesMS78N5 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (hPk : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      Ms7Mx.MQ.PackageSlotPk (EmptyChain.w6hPkgENB (companionFactSeven_of_companionLeaf c hodd) hS2N
        serre Lv.cmJ hadm (frobTrace3 hES ℓ) milne iwasawa
        (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSelectionG C₀ T) ℓ h δ)
        (addrF ℓ h δ hadm hcf hSel hG hodd hS2N c))) :
    RCLeavesBrONB ZInQKernel.OneProof.R16.LeafNC.Eq35LeafS3W (fun _ W => EmptyChain.PostLeavesTCE Ms7E3.ClrConstructionE3 W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := Lv.shimuraEmbeddings
  carayolEulerFactors := Lv.carayolEulerFactors
  faltingsRigidity := Lv.faltingsRigidity
  data := dataMG (thetaDataNB Lv D₀ C₀ T Θ) C₀ T
  pre ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_atNB Θ hadm hSel hG]
    exact L.preAt hadm hSel hG
  oddI ℓ hadm hSel h hG := oddI_canonPNB Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
    Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_sub ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_atNB Θ hadm hSel hG]
    exact oddI_canon_subPNB (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_F5 ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_atNB Θ hadm hSel hG]
    exact ⟨_, f5_intrinsic_atE7NB (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
      (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
      ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).δo) hadm.1
      (L.oddPreE7 hadm hSel hG).h33 (L.oddPreE7 hadm hSel hG).h35⟩
  post ℓ hadm hSel h hG δ hδ hU := by
    rw [dataMG_thetaData_atNB Θ hadm hSel hG] at hδ hU ⊢
    exact L.postAt hBFH hTa hPk hadm hSel hG δ hδ hU

/-- **Theorem 5.3, edition MS7.5, at given slot address data, with Waldspurger's input at the
instances read and Milne's identity at the finiteness of Ш** (PROVED): the pad-free assembly
`EmptyChain.restrictedConverseGenuine_of_leavesBrOENB` at `RCLeavesMS78N5.toRCLeavesBrO`, with the
stagewise (3.5) leaf `Eq35LeafS3V` and the clearing callback
`Ms7E3.constructionClearingCallback`. -/
theorem restrictedConverseGenuine_of_leavesMS78N5gen (Lv : GenusLeavesNB)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamGNB Lv D₀ C₀ T) (pins : SetupPins74NB Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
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
      (hodd : ¬ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataENB
        ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ))
    (hPk : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      Ms7Mx.MQ.PackageSlotPk (EmptyChain.w6hPkgENB (companionFactSeven_of_companionLeaf c hodd) hS2N
        serre Lv.cmJ hadm (frobTrace3 hES ℓ) milne iwasawa
        (postSupport3 (pinLstarG (thetaAtNB Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSelectionG C₀ T) ℓ h δ)
        (addrF ℓ h δ hadm hcf hSel hG hodd hS2N c)))
    (L : RCLeavesMS78N5 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B
      hES hD hPT hDT addrF) :
    RestrictedConverseGenuine :=
  EmptyChain.restrictedConverseGenuine_of_leavesBrOENB Lv.P (L.toRCLeavesBrO hBFH hTa hPk)
    (fun _ _ h => ZInQKernel.OneProof.R16.LeafNC.Eq35LeafS3W.toTarget h) Ms7E3.constructionClearingCallback (fun _ _ h => h)

end ZInQ.Contrib.OneProof.Ms78Final
