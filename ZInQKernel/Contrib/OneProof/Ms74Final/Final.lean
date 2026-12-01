import ZInQKernel.Contrib.OneProof.Ms74Final.Leaves

/-!
# Theorem 5.3, edition MS7.4: the theorem

The theorem of edition MS7.2 (`Ms72Final.restrictedConverseGenuine_of_leavesMS72`) with its inputs
narrowed to what the proof uses:

* the binder `gen : Ms7E9.CoreGenuine9 core` is dropped (edition MS7.2 discards it);
* the binder `milne : MilneADT_I_2_8` is replaced by the printed leaves of Milne ADT Thm I.2.1,
  Cor. I.2.3 and Thm I.2.8 (`p21`, `p23`, `p28`, edition E17); `milne` is
  `Ms7E17.milneADT_I_2_8_of_printed p21 p23 p28` (PROVED);
* `pins : SetupPins74 …` (the exclusion sets contain the support and the primes of `N φ(N)`) in
  place of `Ms6Final.SetupPins3G` (equality);
* the leaves `RCLeavesMS74` (`hmb` at the primes of `3ℓ`; the rows with detection by complex
  points at the Hecke pair only; the outer input of (3.5) at the starting valuations) in place of
  `Ms71Final.RCLeavesMS71`.

The pins and the rows enter the types of the leaves, so the leaves of edition MS7.2 cannot be
built from the narrowed ones. The assembly of `Ms7Final.restrictedConverseGenuine_of_leavesMS7` is
therefore repeated here on the narrowed leaves: every step is the step of that proof, with the
support inclusion from `hB74`, the odd-side leaves from `OddRowLeaves74.toOdd2Leaves`, the level
support from `levelSupport3_of_minimalBad3` and (3.5) from `Eq35InputsMS74`. Below the leaves the
proof is the one of edition MS7.2 (`EmptyChain.restrictedConverseGenuine_of_leavesBrOE`, at the
stagewise leaf `Eq35LeafS3V`).

* `RCLeavesMS74Core.S`, `.h9`, `.X`, `.auxEvenP`, `.oddPreE7`, `.preAt`, `RCLeavesMS74.postAt`,
  `RCLeavesMS74.toRCLeavesBrO` (PROVED / definitions);
* **`restrictedConverseGenuine_of_leavesMS74gen`**, **`restrictedConverseGenuine_of_leavesMS74`**
  (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms74Final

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

variable {Lv : GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
  {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ThetaFamG Lv D₀ C₀ T}
  {pins : SetupPins74 Lv D₀ C₀ T Θ} {serre : SerreThm3} {milne : MilneADT_I_2_8}
  {iwasawa : IwasawaGenerators} {p23 : Ms7E17.MilneADT_I_2_3_printed}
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
theorem RCLeavesMS74Core.hMW
    (L : RCLeavesMS74Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF) :
    ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint :=
  Ms7MW.mordellWeilNumberFieldPrint_of_weil L.hWeil

/-- **(3.2) at the curve's level `N₀ ℓ`** (PROVED): from (3.2) at `3ℓ` (`h3`) and the level
support, from `hmb` (`levelSupport3_of_minimalBad3`). -/
theorem RCLeavesMS74Core.S
    (L : RCLeavesMS74Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF) :
    Scalar32Family C₀ :=
  scalar32Family_of_three (levelSupport3_of_minimalBad3 L.hmb) L.h3

/-- **(E.9) at every admissible `ℓ`** (PROVED): from (3.2) at `3ℓ` alone. -/
theorem RCLeavesMS74Core.h9
    (L : RCLeavesMS74Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF) :
    LowerBoundFamily C₀ :=
  lowerBoundFamily_of_three Lv.P L.h3

/-- The theta-side leaves at a guarded setup, from the rows (definition). -/
abbrev RCLeavesMS74Core.X
    (L : RCLeavesMS74Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) : Odd2Leaves Lv.P (hM3 Lv) hadm.1 (Θ ℓ h hadm hSel hG) :=
  (L.rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik

/-- The inputs of the auxiliary factor and the even upper estimate over the guarded base bound by
one representative (definition; as `Ms7Final.RCLeavesMS7Core.auxEvenP`). -/
def RCLeavesMS74Core.auxEvenP
    (L : RCLeavesMS74Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF)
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
at a guarded index** (definition; as `Ms7Final.RCLeavesMS7Core.oddPreE7`, with (3.5) the field
`eq35I`). -/
def RCLeavesMS74Core.oddPreE7
    (L : RCLeavesMS74Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF)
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
`Ms7Final.RCLeavesMS7Core.preAt`, at the stagewise leaf `Eq35LeafS3V`). -/
theorem RCLeavesMS74Core.preAt
    (L : RCLeavesMS74Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF)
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
    eq35 := @Eq35InputsMS74.toLeaf ℓ (pre2_isElliptic hadm) _ _ _ _ L.hMW
      (L.eq35 ℓ hadm hSel h hG) }

/-- **The post leaves at a guarded index, at the reduction** (PROVED; the proof of
`Ms7Final.RCLeavesMS7.postAt`, with the support inclusion `hB74`, the odd-side leaves
`OddRowLeaves74.toOdd2Leaves`, and the fields of the edition MS7.2 leaves read as in
`Ms71Final.RCLeavesMS71.toMS7`: the shared leaves through `ModularGaloisLeavesE.toMGL`, `hTr` from
`hES`). -/
theorem RCLeavesMS74.postAt
    (L : RCLeavesMS74 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF)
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
  refine ⟨p.toPostLeavesTCE (kSpecMG Lv.P C₀ T)
    (hstar_withChoices_ne_zero (D := pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSel := kSelectionG C₀ T) δ hG) hmods hWN hW hR Lv.P.bcdt hC L.hθ L.hU
    (Ms7E17.milneADT_I_3_8_GoodReduction_of_printed L.p38) (L.milne65 _)
    (Ms7E12.hCe_of_print (Ms7E17.hLC_of_printed L.hOst) _)
    (Ms7E12.hCS_of_print (Ms7E17.hLC_of_printed L.hOst) _)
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

/-- **The leaves of the assembly from `RCLeavesMS74`** (definition; as
`Ms7Final.RCLeavesMS7.toRCLeavesBrO`, at the stagewise leaf `Eq35LeafS3V`). -/
def RCLeavesMS74.toRCLeavesBrO
    (L : RCLeavesMS74 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF)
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

/-- **Theorem 5.3, edition MS7.4, at given slot address data** (PROVED): the pad-free assembly
`EmptyChain.restrictedConverseGenuine_of_leavesBrOE` at `RCLeavesMS74.toRCLeavesBrO`, with the
stagewise (3.5) leaf `Eq35LeafS3V` and the clearing callback
`Ms7E3.constructionClearingCallback`. -/
theorem restrictedConverseGenuine_of_leavesMS74gen (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamG Lv D₀ C₀ T) (pins : SetupPins74 Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (p23 : Ms7E17.MilneADT_I_2_3_printed)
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
          (kSelectionG C₀ T) ℓ h δ))
    (L : RCLeavesMS74 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa p23 hES addrF) :
    RestrictedConverseGenuine :=
  EmptyChain.restrictedConverseGenuine_of_leavesBrOE Lv.P (L.toRCLeavesBrO hBFH hTa)
    (fun _ _ h => Eq35LeafS3V.toTarget h) Ms7E3.constructionClearingCallback (fun _ _ h => h)

/-- **Theorem 5.3, edition MS7.4** (PROVED). The binders of
`Ms72Final.restrictedConverseGenuine_of_leavesMS72` without `gen`, with `pins : SetupPins74 …` in
place of `SetupPins3G`, and the leaves `RCLeavesMS74`; `hES` is
`Ms72Final.eichlerShimuraReduction_of_intertwining hHF hTI hFNS` as in edition MS7.2, the slot
address data `Ms7E6.w6hAddrData_ofCore6R` at `hP`, `hε`. -/
theorem restrictedConverseGenuine_of_leavesMS74 (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (p21 : Ms7E17.MilneADT_I_2_1_printed)
    (p23 : Ms7E17.MilneADT_I_2_3_printed) (p28 : Ms7E17.MilneADT_I_2_8_printed)
    (iwasawa : IwasawaGenerators)
    (hHF : Ms7HK.HasseFrobeniusQuadratic)
    (hTI : TateRepIntertwining) (hFNS : Ms7HK.FrobNonScalarPrime)
    (core : EmptyChain.CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ
      (Ms7E17.milneADT_I_2_8_of_printed p21 p23 p28) iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (EmptyChain.coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv core Θ) (hε : UnitFinal Lv core Θ)
    (pins : SetupPins74 Lv (EmptyChain.coordBase6 core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS74 Lv hWN hW hR (EmptyChain.coordBase6 core) C₀ T Θ pins serre
      (Ms7E17.milneADT_I_2_8_of_printed p21 p23 p28) iwasawa p23
      (eichlerShimuraReduction_of_intertwining hHF hTI hFNS)
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R core
          (D := pinLstarG (thetaAt Lv (EmptyChain.coordBase6 core) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining hHF hTI hFNS))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS74gen Lv hBFH hWN hW hR (EmptyChain.coordBase6 core)
    C₀ T Θ pins hTa serre (Ms7E17.milneADT_I_2_8_of_printed p21 p23 p28) iwasawa p23
    (eichlerShimuraReduction_of_intertwining hHF hTI hFNS) _ L

end ZInQ.Contrib.OneProof.Ms74Final
