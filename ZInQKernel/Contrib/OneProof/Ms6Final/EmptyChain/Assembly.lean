import ZInQKernel.Contrib.OneProof.Ms4Final.Assembly

/-!
# The generic assembly with the common-coordinate leaf read in its current form

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603), Lemma
`ex:arith-common-coordinate` (tex 4142–4194; tex 4150: when `U_x = ∅` there is no chain) and Lemma
`ex:limits-inner-limit` (tex 4385–4451).

The generic assembly `Ms4Final.rcSteps_or_rankOne_of_leavesBrOC` reads the common-coordinate field
`common_coordinate_sr : CommonCoordinateInputsGenuineSR` of `PostLeavesTC` only through
`commonCoordinateInputsNF_of_genuineSR`. That field asks for a staged presentation at every address,
hence for two pad places at an address with no unused prime. Here the field is the current form
`CommonCoordinateInputsNF` itself, which mentions no presentation; every other field is unchanged,
and the proof is the original one.

* `PostLeavesTCE` (definition, a Prop): the fields of `PostLeavesTC` with
  `common_coordinate : CommonCoordinateInputsNF` in place of `common_coordinate_sr`;
* `PostLeavesTC.toE` (PROVED): the original post leaves give the new ones;
* `rcSteps_or_rankOne_of_leavesBrOE`, `branchPackageNode_of_leavesBrOE`,
  **`restrictedConverseGenuine_of_leavesBrOE`** (PROVED): the generic assembly, generic in
  `Eq35L`, `ClrL`, `Post` exactly as the originals.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Calibration (PostLeavesTC)

attribute [local instance] Nat.fact_prime_two

/-- **The post leaves with the common-coordinate leaf in its current form**: the fields of
`Ms3Calibration.PostLeavesTC`, with `common_coordinate : CommonCoordinateInputsNF W.toRCData` in place
of `common_coordinate_sr` (the assembly reads that field only through
`commonCoordinateInputsNF_of_genuineSR`). No field asks for a staged presentation. Kind:
definition. -/
structure PostLeavesTCE (ClrL : (ℓ : ℕ) → WData ℓ → Prop) {ℓ : ℕ} (W : WData ℓ) : Prop where
  /-- as `PostLeavesTC.companion` -/
  companion : CompanionLeaf W
  /-- as `PostLeavesTC.address` -/
  address : ¬ W.OddEmptyUnit → AddressDensityLeaf W
  /-- as `PostLeavesTC.calibration` -/
  calibration : CalibrationTarget W.toRCData
  /-- the common-coordinate leaf in its current form (tex 4142–4194, 4385–4451) -/
  common_coordinate : CommonCoordinateInputsNF W.toRCData
  /-- as `PostLeavesTC.prim_regular` -/
  prim_regular : PrimRegularityInputsHPK W.toRCData
  /-- the clearing leaf (tex 5208–5645) -/
  clearing : ClrL ℓ W
  /-- as `PostLeavesTC.base_zero` -/
  base_zero : BaseZeroLeafInputsText W.toRCData

/-- **The original post leaves give the new ones** (`commonCoordinateInputsNF_of_genuineSR`).
PROVED. -/
theorem PostLeavesTC.toE {ClrL : (ℓ : ℕ) → WData ℓ → Prop} {ℓ : ℕ} {W : WData ℓ}
    (p : PostLeavesTC ClrL W) : PostLeavesTCE ClrL W where
  companion := p.companion
  address := p.address
  calibration := p.calibration
  common_coordinate := commonCoordinateInputsNF_of_genuineSR p.common_coordinate_sr
  prim_regular := p.prim_regular
  clearing := p.clearing
  base_zero := p.base_zero

variable {Eq35L ClrL : (ℓ : ℕ) → WData ℓ → Prop} {Post : (ℓ : ℕ) → WData ℓ → Prop}

/-- **The steps in Branch 2, analytic rank one in Branch 1, with the post leaves `PostLeavesTCE`**
(PROVED): the proof of `Ms4Final.rcSteps_or_rankOne_of_leavesBrOC`, with the common-coordinate
leaf read directly. -/
theorem rcSteps_or_rankOne_of_leavesBrOE (P : Prints) (L : RCLeavesBrO Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTCE ClrL W) {ℓ : ℕ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ} (hG : IsGenusPartner ℓ h) :
    ∃ δ : ℤ, IsLeast (AppGEndpoints.DepthSet ((L.data ℓ h).withHstar h).stages
        ((L.data ℓ h).withHstar h).Mθ (fun θ Dd => vZ (((L.data ℓ h).withHstar h).aθ θ Dd))
        (L.oddI ℓ hadm hSel h hG)) δ ∧
      (((L.data ℓ h).withChoices h δ).OddEmptyUnit → AnalyticRankOne (Ecurve ℓ)) ∧
      (¬ ((L.data ℓ h).withChoices h δ).OddEmptyUnit →
        RCSteps ((L.data ℓ h).withChoices h δ).toRCData) := by
  set W₁ := (L.data ℓ h).withHstar h with hW₁
  have hp := L.pre ℓ hadm hSel h hG
  obtain ⟨hsupp, hnonp, hidx, hone, hglue⟩ := preFields_of_dataSpec hadm.1 hp.data_spec
  have hstages : Tendsto W₁.Mθ (W₁.stages : Filter ℕ) atTop :=
    ZInQ.Contrib.CloudB3RC53.GenusOdd.stagesAdvance_of_nonprincipal _ hnonp _ hidx
  have hHL := (L.toBrT.hl P)
  have hTS := (L.toBrT.twistSign P)
  obtain ⟨Io⟩ := hp.odd
  have I := Io.toGenusOddInstance
  have hL : LstarTarget W₁.toRCData :=
    lstarTarget_of hadm.1 (L.toBrT.rootNumberExists P) (lstarNormalized_of_instance I)
  have hvis : VisibilityTarget W₁.toRCData :=
    visibilityTarget_of_inputs _ (visibilityInputs_of_oddInstance P (L.toBrT.artin P) Io hglue)
  obtain ⟨A₀, haux⟩ := auxFactor_of_inputs W₁ hsupp hp.aux_factor
  obtain ⟨C₁, h33b⟩ := evenUpper33b_of_RC11Inputs W₁ P hadm.1 hL (lstarNormalized_of_instance I)
    hp.even_upper
  have hF3 : F3Target W₁ := f3Target_of W₁ P
    ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof hHL hTS
    (L.toBrT.rootNumberExists P) hadm.1 hL hsupp hp.prepared_spec haux h33b
  obtain ⟨Cdet, hCdet⟩ := hvis
  obtain ⟨A, CE, h33⟩ := hF3
  obtain ⟨Cper, h34, h34k⟩ := gz34Target_of_genusOdd P (L.toBrT.artin P)
    (L.toBrT.rootNumberExists P) I
  have h35 : Eq35Target W₁ := hE ℓ W₁ hp.eq35
  obtain ⟨CR, h35A⟩ := h35 A
  obtain ⟨δa, hδa⟩ := exists_oddMinimum W₁ h33 h34 h35A hCdet hglue
    (witnessLeaf_of_oddInstance Io hstages)
  obtain ⟨Co, hF5⟩ := L.odd_F5 ℓ hadm hSel h hG
  obtain ⟨δ, hδ, -⟩ := exists_isLeast_of_F5' (L.odd_sub ℓ hadm hSel h hG) hδa hF5
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro hU
    exact analyticRankOne_of_branchOne ((L.data ℓ h).withChoices h δ).toRCData ⟨Cdet, hCdet⟩
      hstages hone hU
  · intro hU
    set W₂ := (L.data ℓ h).withChoices h δ with hW₂
    obtain ⟨hpost, hI⟩ := L.post ℓ hadm hSel h hG δ hδ hU
    have hq := hPost ℓ W₂ hpost
    have hL₂ : LstarTarget W₂.toRCData := hL
    have hvis₂ : VisibilityTarget W₂.toRCData := ⟨Cdet, hCdet⟩
    have hG₂ : GenusPartnerTarget W₂.toRCData := genusPartnerTarget_of hL₂ hG
    obtain ⟨Cdo, hvisI⟩ := hI.vis
    have hfam : FinalFamilyTarget W₂.toRCData :=
      finalFamilyTarget_of_intrinsic W₂ (L.oddI ℓ hadm hSel h hG) hstages hvisI hF5 hδ
        (fun hU' => addressInput_of_intrinsic hadm hq.companion hU' (hI.address hU') hδ.1
          hI.sqfree (L.odd_sub ℓ hadm hSel h hG) Co)
    have hNF := hq.common_coordinate
    have h47 : CommonCoordinateTarget W₂.toRCData :=
      commonCoordinateTarget_of_NF hNF
    have hheight : HeightOneTarget W₂.toRCData :=
      heightOneTarget_of_HPK _ hq.prim_regular h47
    have hclear : ClearingTarget W₂.toRCData := hC ℓ W₂ hq.clearing hheight
    have hbz : BaseZeroTarget W₂.toRCData :=
      baseZeroTarget_of_LF P (commonCoordinateInputsLF_of_NF hNF)
        (primRegularityInputs_of_HPK _ hq.prim_regular)
        (baseZeroLeafInputs_of_text (L.toBrT.artin P) hq.base_zero)
    exact rcSteps_of_targets _ hL₂ hG₂ hvis₂ hstages hone
      (companionTarget_of hL₂ hq.companion)
      ⟨Cper, h34k⟩ hfam hq.calibration h47 hheight hclear hbz

/-- **`BranchPackageNode` with the post leaves `PostLeavesTCE`** (PROVED; the proof of
`Ms4Final.branchPackageNode_of_leavesBrOC`). -/
theorem branchPackageNode_of_leavesBrOE (P : Prints) (L : RCLeavesBrO Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTCE ClrL W) : BranchPackageNode := by
  intro ℓ hadm hSel
  have hw := rootNumberNode_proof P ℓ hadm hSel
  obtain ⟨h, hG⟩ := exists_genusPartner (L.toBrT.hl P) (L.toBrT.twistSign P) P.bcdt hadm.1 hw
  obtain ⟨δ, -, h1, h2⟩ := rcSteps_or_rankOne_of_leavesBrOE P L hE hC hPost hadm hSel hG
  by_cases hU : ((L.data ℓ h).withChoices h δ).OddEmptyUnit
  · exact Or.inl (h1 hU)
  · exact Or.inr (fixedFieldPackage_of_steps hadm.1 P
      ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof _ (h2 hU) hSel hU)

/-- **Theorem 5.3 with the post leaves `PostLeavesTCE`** (PROVED; the proof of
`Ms4Final.restrictedConverseGenuine_of_leavesBrOC`). -/
theorem restrictedConverseGenuine_of_leavesBrOE (P : Prints) (L : RCLeavesBrO Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTCE ClrL W) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_nodes P (branchPackageNode_of_leavesBrOE P L hE hC hPost)
    ZInQ.Manuscript.RC.Boolean.missingAddressNode

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
