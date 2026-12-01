import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.Wrapper

/-!
# The assembly of Theorem 5.3 with the (3.5) and clearing leaves as parameters

Manuscript `diophantine_zq.tex`, the skeleton of Theorem 5.3 (tex 2403–2446, 2584–2603) with
(3.5) (tex 2441–2446) and the clearing (5.9) (tex 5487–5645) read through their targets.

The existing assembly (`rcSteps_or_rankOne_of_leavesBr`) reads the (3.5) leaf only through
`eq35Target_of_inputsAR` (giving `Eq35Target`) and the clearing leaf only through
`clearingTarget_of_G3Q2` (giving `ClearingTarget` from `HeightOneTarget`). Here both leaves are
parameters:

* `PreLeavesT Eq35L W`: the fields of `PreLeaves` with `eq35 : Eq35L ℓ W` in place of the
  current (3.5) leaf;
* `PostLeavesT ClrL W`: the fields of `PostLeavesSR` with `clearing : ClrL ℓ W` in place of the
  current clearing leaf;
* `RCLeavesBrT Eq35L ClrL Post`: `RCLeavesBr Post` with `PreLeavesT` as the pre leaves.

PROVED, given `hE : Eq35L ℓ W → Eq35Target W` and
`hC : ClrL ℓ W → HeightOneTarget W → ClearingTarget W`:
`rcSteps_or_rankOne_of_leavesBrT` (the proof of `rcSteps_or_rankOne_of_leavesBr`, the two
consumers replaced), `branchPackageNode_of_leavesBrT`, **`restrictedConverseGenuine_of_leavesBrT`**.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsRetarget

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf

attribute [local instance] Nat.fact_prime_two

/-- **The pre leaves with the (3.5) leaf a parameter**: the fields of `PreLeaves`, with
`eq35 : Eq35L ℓ W`. Kind: definition. -/
structure PreLeavesT (Eq35L : (ℓ : ℕ) → WData ℓ → Prop) {ℓ : ℕ} (W : WData ℓ) : Prop where
  /-- as `PreLeaves.stage_support` -/
  stage_support : StageSupport W
  /-- as `PreLeaves.aux_factor` -/
  aux_factor : AuxFactorInputs W
  /-- as `PreLeaves.even_upper` -/
  even_upper : EvenUpperRC11Inputs W
  /-- as `PreLeaves.odd_staged` -/
  odd_staged : Nonempty (OddStagedInstance W)
  /-- the (3.5) leaf (tex 2441–2446) -/
  eq35 : Eq35L ℓ W

namespace PreLeavesT

variable {Eq35L : (ℓ : ℕ) → WData ℓ → Prop} {ℓ : ℕ} {W : WData ℓ}

/-- The data specification (as `PreLeaves.data_spec`). Kind: PROVED. -/
theorem data_spec (hp : PreLeavesT Eq35L W) : PreDataSpec W :=
  let ⟨I⟩ := hp.odd_staged
  (I.preDataSpec hp.stage_support).1

/-- The prepared filter (as `PreLeaves.prepared_spec`). Kind: PROVED. -/
theorem prepared_spec (hp : PreLeavesT Eq35L W) : PreparedSpec W :=
  hp.stage_support.preparedSpec

/-- The odd instance (as `PreLeaves.odd`). Kind: PROVED. -/
theorem odd (hp : PreLeavesT Eq35L W) : Nonempty (OddInstance W) :=
  let ⟨I⟩ := hp.odd_staged
  ⟨I.toOddInstance⟩

/-- `PreLeaves` gives `PreLeavesT` for the current (3.5) leaf. Kind: PROVED. -/
theorem ofPreLeaves (hp : PreLeaves W) :
    PreLeavesT (fun _ W => Eq35InputsGenuineABoundedR W) W :=
  ⟨hp.stage_support, hp.aux_factor, hp.even_upper, hp.odd_staged, hp.eq35⟩

end PreLeavesT

/-- **The post leaves with the clearing leaf a parameter**: the fields of `PostLeavesSR`, with
`clearing : ClrL ℓ W`. Kind: definition. -/
structure PostLeavesT (ClrL : (ℓ : ℕ) → WData ℓ → Prop) {ℓ : ℕ} (W : WData ℓ) : Prop where
  /-- as `PostLeavesSR.companion` -/
  companion : CompanionLeaf W
  /-- as `PostLeavesSR.address` -/
  address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W
  /-- as `PostLeavesSR.calibration` -/
  calibration : CalibrationInputsH W.toRCData
  /-- as `PostLeavesSR.common_coordinate_sr` -/
  common_coordinate_sr : CommonCoordinateInputsGenuineSR W.toRCData
  /-- as `PostLeavesSR.prim_regular` -/
  prim_regular : PrimRegularityInputsHPK W.toRCData
  /-- the clearing leaf (tex 5208–5645) -/
  clearing : ClrL ℓ W
  /-- as `PostLeavesSR.base_zero` -/
  base_zero : BaseZeroLeafInputsText W.toRCData

/-- **The leaves with both leaves parameters, post leaves in Branch 2 only.**
Kind: definition. -/
structure RCLeavesBrT (Eq35L : (ℓ : ℕ) → WData ℓ → Prop)
    (Post : (ℓ : ℕ) → WData ℓ → Prop) where
  /-- as `RCLeavesBr.hlPrint` -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- as `RCLeavesBr.shimuraEmbeddings` -/
  shimuraEmbeddings : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms
  /-- as `RCLeavesBr.carayolEulerFactors` -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- as `RCLeavesBr.faltingsRigidity` -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- as `RCLeavesBr.data` -/
  data : ∀ ℓ : ℕ, ℤ → WData ℓ
  /-- the pre leaves, with the (3.5) leaf `Eq35L` -/
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreLeavesT Eq35L ((data ℓ h).withHstar h)
  /-- the post leaves in Branch 2 (as `RCLeavesBr.post`) -/
  post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    ∀ δ : ℤ, IsLeast (data ℓ h).depthSet δ → ¬ ((data ℓ h).withChoices h δ).OddEmptyUnit →
      Post ℓ ((data ℓ h).withChoices h δ)

variable {Eq35L ClrL : (ℓ : ℕ) → WData ℓ → Prop} {Post : (ℓ : ℕ) → WData ℓ → Prop}

namespace RCLeavesBrT

/-- Modularity in newform form (as `RCLeavesBr.modularNewform`). Kind: PROVED. -/
theorem modularNewform (L : RCLeavesBrT Eq35L Post) (P : Prints) :
    PrintsAnalytic.ModularNewform :=
  PrintsAnalytic.modularNewform_of_printed P.bcdt
    (ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973ConjugateEigenforms.of_embedded
      L.shimuraEmbeddings)
    ZInQ.Contrib.RC53Assist.NewformGlueG0.li1975StrongMultiplicityOneWeightTwo_proved
    L.carayolEulerFactors L.faltingsRigidity

/-- Hoffstein–Luo for elliptic curves (as `RCLeavesBr.hl`). Kind: PROVED. -/
theorem hl (L : RCLeavesBrT Eq35L Post) (P : Prints) : Nonvanishing.HoffsteinLuo :=
  Nonvanishing.FromRC8.hoffsteinLuo_of_curve
    (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint (L.modularNewform P)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)

/-- BFH's twist sign (as `RCLeavesBr.twistSign`). Kind: PROVED. -/
theorem twistSign (L : RCLeavesBrT Eq35L Post) (P : Prints) : Nonvanishing.BFHTwistSign :=
  Nonvanishing.FromRC8.bfhTwistSign_of_curve
    (TwistDictionary.twistedRootNumberCurve_of_print
      PrintsAnalytic.twistedFunctionalEquation_proved (L.modularNewform P)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewform (L.modularNewform P))

/-- The Artin factorization (as `RCLeavesBr.artin`). Kind: PROVED. -/
theorem artin (L : RCLeavesBrT Eq35L Post) (P : Prints) :
    ZInQ.Contrib.CloudB3RC53.GenusOdd.ArtinFactorization :=
  ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional (L.modularNewform P)

/-- Root numbers (as `RCLeavesBr.rootNumberExists`). Kind: PROVED. -/
theorem rootNumberExists (L : RCLeavesBrT Eq35L Post) (P : Prints) :
    Nonvanishing.FromRC8.RootNumberExists :=
  fun _ hA => PrintsAnalytic.exists_rootNumber (L.modularNewform P)
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA

end RCLeavesBrT

/-- **The steps in Branch 2, analytic rank one in Branch 1, with both leaves parameters**
(PROVED): the proof of `rcSteps_or_rankOne_of_leavesBr`, with (3.5) from `hE` and the clearing
target from `hC`. -/
theorem rcSteps_or_rankOne_of_leavesBrT (P : Prints) (L : RCLeavesBrT Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesT ClrL W) {ℓ : ℕ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ} (hG : IsGenusPartner ℓ h) :
    ∃ δ : ℤ, (((L.data ℓ h).withChoices h δ).OddEmptyUnit → AnalyticRankOne (Ecurve ℓ)) ∧
      (¬ ((L.data ℓ h).withChoices h δ).OddEmptyUnit →
        RCSteps ((L.data ℓ h).withChoices h δ).toRCData) := by
  set W₁ := (L.data ℓ h).withHstar h with hW₁
  have hp := L.pre ℓ hadm hSel h hG
  obtain ⟨hsupp, hnonp, hidx, hone, hglue⟩ := preFields_of_dataSpec hadm.1 hp.data_spec
  have hstages : Tendsto W₁.Mθ (W₁.stages : Filter ℕ) atTop :=
    ZInQ.Contrib.CloudB3RC53.GenusOdd.stagesAdvance_of_nonprincipal _ hnonp _ hidx
  have hHL := (L.hl P)
  have hTS := (L.twistSign P)
  obtain ⟨Io⟩ := hp.odd
  have I := Io.toGenusOddInstance
  have hL : LstarTarget W₁.toRCData :=
    lstarTarget_of hadm.1 (L.rootNumberExists P) (lstarNormalized_of_instance I)
  have hvis : VisibilityTarget W₁.toRCData :=
    visibilityTarget_of_inputs _ (visibilityInputs_of_oddInstance P (L.artin P) Io hglue)
  obtain ⟨A₀, haux⟩ := auxFactor_of_inputs W₁ hsupp hp.aux_factor
  obtain ⟨C₁, h33b⟩ := evenUpper33b_of_RC11Inputs W₁ P hadm.1 hL (lstarNormalized_of_instance I)
    hp.even_upper
  have hF3 : F3Target W₁ := f3Target_of W₁ P
    ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof hHL hTS
    (L.rootNumberExists P) hadm.1 hL hsupp hp.prepared_spec haux h33b
  obtain ⟨Cdet, hCdet⟩ := hvis
  obtain ⟨A, CE, h33⟩ := hF3
  obtain ⟨Cper, h34, h34k⟩ := gz34Target_of_genusOdd P (L.artin P) (L.rootNumberExists P) I
  have h35 : Eq35Target W₁ := hE ℓ W₁ hp.eq35
  obtain ⟨CR, h35A⟩ := h35 A
  obtain ⟨δ, hδ⟩ := exists_oddMinimum W₁ h33 h34 h35A hCdet hglue
    (witnessLeaf_of_oddInstance Io hstages)
  refine ⟨δ, ?_, ?_⟩
  · intro hU
    exact analyticRankOne_of_branchOne ((L.data ℓ h).withChoices h δ).toRCData ⟨Cdet, hCdet⟩
      hstages hone hU
  · intro hU
    set W₂ := (L.data ℓ h).withChoices h δ with hW₂
    have hq := hPost ℓ W₂ (L.post ℓ hadm hSel h hG δ hδ hU)
    have hL₂ : LstarTarget W₂.toRCData := hL
    have hvis₂ : VisibilityTarget W₂.toRCData := ⟨Cdet, hCdet⟩
    have hG₂ : GenusPartnerTarget W₂.toRCData := genusPartnerTarget_of hL₂ hG
    have hfam : FinalFamilyTarget W₂.toRCData :=
      finalFamilyTarget_of W₂ hvis₂ hstages ⟨A, CE, h33⟩ ⟨Cper, h34, h34k⟩ h35
        hglue hδ
        (addressLeaf_of_densityLeaf_branch hadm hq.companion
          ⟨hp.data_spec.support_prime, hp.data_spec.support_base, hp.data_spec.stages_hyper,
            hp.data_spec.stages_index, hp.data_spec.admissible_split, hp.data_spec.prepared_one⟩
          hp.prepared_spec hδ.1 hq.address)
    have hNF := commonCoordinateInputsNF_of_genuineSR hq.common_coordinate_sr
    have h47 : CommonCoordinateTarget W₂.toRCData :=
      commonCoordinateTarget_of_NF hNF
    have hheight : HeightOneTarget W₂.toRCData :=
      heightOneTarget_of_HPK _ hq.prim_regular h47
    have hclear : ClearingTarget W₂.toRCData := hC ℓ W₂ hq.clearing hheight
    have hbz : BaseZeroTarget W₂.toRCData :=
      baseZeroTarget_of_LF P (commonCoordinateInputsLF_of_NF hNF)
        (primRegularityInputs_of_HPK _ hq.prim_regular)
        (baseZeroLeafInputs_of_text (L.artin P) hq.base_zero)
    exact rcSteps_of_targets _ hL₂ hG₂ hvis₂ hstages hone
      (companionTarget_of hL₂ hq.companion)
      ⟨Cper, h34k⟩ hfam (calibrationTarget_of_H P hadm.1 hq.calibration) h47 hheight hclear hbz

/-- **`BranchPackageNode` from the leaves with both leaves parameters** (PROVED). -/
theorem branchPackageNode_of_leavesBrT (P : Prints) (L : RCLeavesBrT Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesT ClrL W) : BranchPackageNode := by
  intro ℓ hadm hSel
  have hw := rootNumberNode_proof P ℓ hadm hSel
  obtain ⟨h, hG⟩ := exists_genusPartner (L.hl P) (L.twistSign P) P.bcdt hadm.1 hw
  obtain ⟨δ, h1, h2⟩ := rcSteps_or_rankOne_of_leavesBrT P L hE hC hPost hadm hSel hG
  by_cases hU : ((L.data ℓ h).withChoices h δ).OddEmptyUnit
  · exact Or.inl (h1 hU)
  · exact Or.inr (fixedFieldPackage_of_steps hadm.1 P
      ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof _ (h2 hU) hSel hU)

/-- **Theorem 5.3 from `Prints` and the leaves with the (3.5) and clearing leaves parameters**
(PROVED). -/
theorem restrictedConverseGenuine_of_leavesBrT (P : Prints) (L : RCLeavesBrT Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesT ClrL W) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_nodes P (branchPackageNode_of_leavesBrT P L hE hC hPost)
    ZInQ.Manuscript.RC.Boolean.missingAddressNode

end ZInQ.Contrib.OneProof.MsRetarget
