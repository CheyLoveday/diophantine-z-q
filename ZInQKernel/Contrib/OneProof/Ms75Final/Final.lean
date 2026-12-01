import ZInQKernel.Contrib.OneProof.Ms75Final.Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.E10
import ZInQKernel.Contrib.OneProof.Ms7E23.Adapter
import ZInQKernel.Contrib.OneProof.Ms7E24.Local.MilneP26
import ZInQKernel.Contrib.OneProof.Ms7E20.LocalCompletion.Ostrowski

/-!
# Theorem 5.3, edition MS7.5: the theorem

The theorem of edition MS7.4 (`Ms74Final.restrictedConverseGenuine_of_leavesMS74`) with its inputs
narrowed:

* the core family is no longer a binder: it is produced (`coreMS75`, the producer
  `Ms71Final.Conj.coreFamily6_ofGapsMS71`), with the chains of the producer built by
  `Ms7Mx.chainsE10_of_emptyModels` (the provider closure PROVED, the retention chain the zero
  chain), so the producer asks the empty models `EmptyModelsE10`, the coefficient data `ccl`, the
  padded index bijection `σB` and the no-chain cores;
* the printed Milne leaves `p21`, `p23`, `p28` are asked over the hypothesis of Milne ADT p. 26
  (`Ms7E24.MilneADT_I_2_1_p26`, `…_2_3_p26`, `…_2_8_p26`); the global Euler characteristic for
  totally complex fields only (`Ms7E20.MilneADT_I_5_1_tc`);
* the Iwasawa generators are PROVED from Jannsen–Wingberg, Thm 2 and the tame structure
  (Neukirch–Schmidt–Wingberg (7.5.1)–(7.5.2)) (`Ms7E23.iwasawa_of_JW`);
* the leaves are `RCLeavesMS75`.

The leaves of edition MS7.4 cannot be built from the narrowed ones (the base of the (3.5) inputs,
the Euler characteristic and Milne I.3.8 enter the types of the leaves), so the assembly of
`Ms74Final.restrictedConverseGenuine_of_leavesMS74` is repeated here on the narrowed leaves; below
the leaves the proof is the one of edition MS7.4
(`EmptyChain.restrictedConverseGenuine_of_leavesBrOE` at the stagewise leaf `Eq35LeafS3V`), and the
post leaves are read through
`PostLeavesMS75.toMS7`.

* `RCLeavesMS75Core.S`, `.h9`, `.X`, `.auxEvenP`, `.oddPreE7`, `.preAt`, `RCLeavesMS75.postAt`,
  `RCLeavesMS75.toRCLeavesBrO` (PROVED / definitions);
* `coreMS75` (definition);
* **`restrictedConverseGenuine_of_leavesMS75gen`**,
  **`restrictedConverseGenuine_of_leavesMS75`** (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Final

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
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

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

/-- **Mordell–Weil over number fields** (PROVED from `hWeil`,
`Ms7MW.mordellWeilNumberFieldPrint_of_weil`). -/
theorem RCLeavesMS75Core.hMW
    (L : RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES addrF) :
    ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint :=
  Ms7MW.mordellWeilNumberFieldPrint_of_weil L.hWeil

/-- **(3.2) at the curve's level `N₀ ℓ`** (PROVED): from (3.2) at `3ℓ` (`h3`) and the level
support, PROVED from the genus leaves (`Ms7Mx.Small.hmb3_of_genusLeaves`,
`levelSupport3_of_minimalBad3`). -/
theorem RCLeavesMS75Core.S
    (L : RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES addrF) :
    Scalar32Family C₀ :=
  scalar32Family_of_three (levelSupport3_of_minimalBad3 (Ms7Mx.Small.hmb3_of_genusLeaves Lv)) L.h3

/-- **(E.9) at every admissible `ℓ`** (PROVED): from (3.2) at `3ℓ` alone. -/
theorem RCLeavesMS75Core.h9
    (L : RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES addrF) :
    LowerBoundFamily C₀ :=
  lowerBoundFamily_of_three Lv.P L.h3

/-- The theta-side leaves at a guarded setup, from the rows (definition). -/
abbrev RCLeavesMS75Core.X
    (L : RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) : Odd2Leaves Lv.P (hM3 Lv) hadm.1 (Θ ℓ h hadm hSel hG) :=
  (L.rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik

/-- The inputs of the auxiliary factor and the even upper estimate over the guarded base bound by
one representative (definition; as `Ms74Final.RCLeavesMS74Core.auxEvenP`). -/
def RCLeavesMS75Core.auxEvenP
    (L : RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES addrF)
    (r : ℕ → ℤ → ℤ) : W2fInputsG (thetaPt (base3G Lv D₀ C₀ T) r) C₀ T where
  prints := Lv.P
  modular := hM3 Lv
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := L.S
  joint := L.mglE.toMGL.carayol
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  partition := fun _ hadm h _ => partitionPt r hadm.1 h

/-- **The constants and the estimates (F.3), (3.5) on the intrinsic filter at the fixed support,
at a guarded index** (definition; as `Ms74Final.RCLeavesMS74Core.oddPreE7`, with (3.5) the field
`eq35I`). -/
def RCLeavesMS75Core.oddPreE7
    (L : RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    OddPreLeavesE7 ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSA (Θ ℓ h hadm hSel hG) hadm.1) :=
  oddPreLeavesE7_of_targets
    (f3_intrinsic_atE7 Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hWN hW hR
      (L.S ℓ hadm) L.mglE.toMGL.carayol
      L.miyake L.oldspacePS
      (Nonvanishing.FromRC8.hoffsteinLuo_of_curve
        (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint (hM3 Lv)
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)))
    (L.eq35I ℓ hadm hSel h hG)

/-- **The pre leaves at a guarded index, at the reduction** (PROVED; as
`Ms74Final.RCLeavesMS74Core.preAt`, the (3.5) leaf from `Eq35InputsMS75.toLeaf`). -/
theorem RCLeavesMS75Core.preAt
    (L : RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    PreLeavesT Eq35LeafS3V
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h) :=
  { stage_support := stageSupport_canonDataK
      (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSpecMG Lv.P C₀ T) ℓ h
    aux_factor := w2f_aux_factorG (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    even_upper := w2f_even_upperG (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    odd_staged := ⟨odd2_oddP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩
    eq35 := @Eq35InputsMS75.toLeaf ℓ (pre2_isElliptic hadm) _ _ _ _ L.hMW
      (L.eq35 ℓ hadm hSel h hG) }

/-- **The post leaves at a guarded index, at the reduction** (PROVED; the proof of
`Ms74Final.RCLeavesMS74.postAt`, with the narrowed post leaves read through
`PostLeavesMS75.toMS7`, Milne I.3.8 from its form over `K_v`
(`Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv`) and the local completion print PROVED
(`Ms7E20.hLC_proof`)). -/
theorem RCLeavesMS75.postAt
    (L : RCLeavesMS75 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES addrF)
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
    EmptyChain.PostLeavesTCE Ms7E3.ClrConstructionE3
        ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) ∧
      IntrinsicFinalLeaves
        ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (oddI_canonP Lv.P (hM3 Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
          Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)) := by
  have hM := hM3 Lv
  have hBp : supportOfK (kSelectionG C₀ T) ℓ h ⊆ (Θ ℓ h hadm hSel hG).s.B :=
    hB74 (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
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
    (L.h9 ℓ hadm)
    (fun p hp => avoidSet_prime p (hTa ℓ h hp))
  have hC : (C₀ ℓ hadm.1).Lstar =
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).Lstar :=
    dataMG_Lstar _ C₀ T hadm.1 h δ
  obtain ⟨⟨p⟩, ⟨o⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hS2N c hA hkS
    (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
  have hmods := oddModels_intrinsicE7 (shim := Lv.shimuraEmbeddings)
    (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecMG Lv.P C₀ T)
    (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp hU hadm.1 c
    (L.oddPreE7 hadm hSel hG).h33 (L.oddPreE7 hadm hSel hG).h35 hδ
    (selOdd3P Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm.1 hG)
    (o.toBP L.mglE.toMGL L.hθ L.hU).refsOdd (o.toBP L.mglE.toMGL L.hθ L.hU).hdata
  refine ⟨p.toMS7.toPostLeavesTCE (kSpecMG Lv.P C₀ T)
    (hstar_withChoices_ne_zero (D := pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSel := kSelectionG C₀ T) δ hG) hmods hWN hW hR Lv.P.bcdt hC L.hθ L.hU
    (Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv L.p38) (L.milne65 _)
    (Ms7E12.hCe_of_print Ms7E20.hLC_proof _)
    (Ms7E12.hCS_of_print Ms7E20.hLC_proof _)
    (Ms7HK.frobeniusTateTracePrint_of_eichlerShimura hES) L.hIn
    L.hH, ?_⟩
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
          (fun hk G => ⟨w7c_models (kSpecMG Lv.P C₀ T) L.mglE.toMGL hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
              (ms4_postEven (kSpecMG Lv.P C₀ T) L.hθ L.hU hadm.1 hU c _ _ (Classical.choice hA)
                hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)) hk G,
            w7c_kSplitSeed (kSpecMG Lv.P C₀ T) L.mglE.toMGL hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKG (hTa ℓ h) _ hkS)
              (ms4_postHalf (kSpecMG Lv.P C₀ T) L.hθ L.hU hadm.1 hU c _ _) hk G⟩) }

/-- **The leaves of the assembly from `RCLeavesMS75`** (definition; as
`Ms74Final.RCLeavesMS74.toRCLeavesBrO`, at the stagewise leaf `Eq35LeafS3V`). -/
def RCLeavesMS75.toRCLeavesBrO
    (L : RCLeavesMS75 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h) :
    RCLeavesBrO Eq35LeafS3V (fun _ W => EmptyChain.PostLeavesTCE Ms7E3.ClrConstructionE3 W) where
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
    exact ⟨_, f5_intrinsic_atE7 (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
      (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).δo) hadm.1
      (L.oddPreE7 hadm hSel hG).h33 (L.oddPreE7 hadm hSel hG).h35⟩
  post ℓ hadm hSel h hG δ hδ hU := by
    rw [dataMG_thetaData_at Θ hadm hSel hG] at hδ hU ⊢
    exact L.postAt hBFH hTa hadm hSel hG δ hδ hU

/-- **Theorem 5.3, edition MS7.5, at given slot address data** (PROVED): the pad-free assembly
`EmptyChain.restrictedConverseGenuine_of_leavesBrOE` at `RCLeavesMS75.toRCLeavesBrO`, with the
stagewise (3.5) leaf `Eq35LeafS3V` and the clearing callback
`Ms7E3.constructionClearingCallback`. -/
theorem restrictedConverseGenuine_of_leavesMS75gen (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins74 Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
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
          (kSelectionG C₀ T) ℓ h δ))
    (L : RCLeavesMS75 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B
      hES addrF) :
    RestrictedConverseGenuine :=
  EmptyChain.restrictedConverseGenuine_of_leavesBrOE Lv.P (L.toRCLeavesBrO hBFH hTa)
    (fun _ _ h => Eq35LeafS3V.toTarget h) Ms7E3.constructionClearingCallback (fun _ _ h => h)

end ZInQ.Contrib.OneProof.Ms75Final
