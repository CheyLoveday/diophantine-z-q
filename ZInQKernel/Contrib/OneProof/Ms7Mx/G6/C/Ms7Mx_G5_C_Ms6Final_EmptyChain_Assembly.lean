import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsThetaCM_RowCore
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms2Final_W7Constituents
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsSourceTable_Joint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms3OddMin_Generic

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_EmptyChain_Assembly` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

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
variable {Eq35L ClrL : (ℓ : ℕ) → WData ℓ → Prop} {Post : (ℓ : ℕ) → WData ℓ → Prop}
/-- **The steps in Branch 2, analytic rank one in Branch 1, with the post leaves `PostLeavesTCE`**
(PROVED): the proof of `Ms4Final.rcSteps_or_rankOne_of_leavesBrOC`, with the common-coordinate
leaf read directly. -/
theorem rcSteps_or_rankOne_of_leavesBrOENBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (L : RCLeavesBrONBNC Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTCE ClrL W) {ℓ : ℕ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ} (hG : IsGenusPartner ℓ h) :
    ∃ δ : ℤ, IsLeast (AppGEndpoints.DepthSet ((L.data ℓ h).withHstar h).stages
        ((L.data ℓ h).withHstar h).Mθ (fun θ Dd => vZ (((L.data ℓ h).withHstar h).aθ θ Dd))
        (L.oddI ℓ hadm hSel h hG)) δ ∧
      (((L.data ℓ h).withChoices h δ).OddEmptyUnit → AnalyticRankOne (Ecurve ℓ)) ∧
      (¬ ((L.data ℓ h).withChoices h δ).OddEmptyUnit →
        RCStepsNB ((L.data ℓ h).withChoices h δ).toRCData) := by
  set W₁ := (L.data ℓ h).withHstar h with hW₁
  have hp := L.pre ℓ hadm hSel h hG
  obtain ⟨hsupp, hnonp, hidx, hone, hglue⟩ := preFields_of_dataSpec hadm.1 hp.data_spec
  have hstages : Tendsto W₁.Mθ (W₁.stages : Filter ℕ) atTop :=
    ZInQ.Contrib.CloudB3RC53.GenusOdd.stagesAdvance_of_nonprincipal _ hnonp _ hidx
  have hHL := (L.toBrT.hl P)
  have hTS := (L.toBrT.twistSign P)
  obtain ⟨Io⟩ := hp.odd
  have I := Io.toGenusOddInstanceNC
  have hL : LstarTargetOdd W₁.toRCData :=
    lstarTarget_ofNBNC hadm (L.toBrT.rootNumberExists P) (lstarNormalized_of_instanceNC I) P.oddModular
  have hvis : VisibilityTarget W₁.toRCData :=
    visibilityTarget_of_inputs _ (visibilityInputs_of_oddInstanceNBNC P (L.toBrT.artin P) Io hglue)
  obtain ⟨A₀, haux⟩ := auxFactor_of_inputs W₁ hsupp hp.aux_factor
  obtain ⟨C₁, h33b⟩ := evenUpper33b_of_RC11InputsNBNC W₁ P hadm hL (lstarNormalized_of_instanceNC I)
    hp.even_upper
  have hF3 : F3Target W₁ := f3Target_ofNB W₁ P
    ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof hHL hTS
    (L.toBrT.rootNumberExists P) hadm hL hsupp hp.prepared_spec haux h33b
  obtain ⟨Cdet, hCdet⟩ := hvis
  obtain ⟨A, CE, h33⟩ := hF3
  obtain ⟨Cper, h34, h34k⟩ := gz34Target_of_genusOddNBNC (hadm := hadm) P (L.toBrT.artin P)
    (L.toBrT.rootNumberExists P) I
  have h35 : Eq35Target W₁ := hE ℓ W₁ hp.eq35
  obtain ⟨CR, h35A⟩ := h35 A
  obtain ⟨δa, hδa⟩ := exists_oddMinimum W₁ h33 h34 h35A hCdet hglue
    (witnessLeaf_of_oddInstanceNC Io hstages)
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
    have hL₂ : LstarTargetOdd W₂.toRCData := hL
    have hvis₂ : VisibilityTarget W₂.toRCData := ⟨Cdet, hCdet⟩
    have hG₂ : GenusPartnerTarget W₂.toRCData := genusPartnerTarget_ofNB hL₂ hG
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
      baseZeroTarget_of_LFNB P (commonCoordinateInputsLF_of_NF hNF)
        (primRegularityInputs_of_HPK _ hq.prim_regular)
        (baseZeroLeafInputs_of_text (L.toBrT.artin P) hq.base_zero)
    exact rcSteps_of_targetsNB _ hL₂ hG₂ hvis₂ hstages hone
      (companionTarget_ofNB hL₂ hq.companion)
      ⟨Cper, h34k⟩ hfam hq.calibration h47 hheight hclear hbz

/-- **`BranchPackageNode` with the post leaves `PostLeavesTCE`** (PROVED; the proof of
`Ms4Final.branchPackageNode_of_leavesBrOC`). -/
theorem branchPackageNode_of_leavesBrOENBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (L : RCLeavesBrONBNC Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTCE ClrL W) : BranchPackageNode := by
  intro ℓ hadm hSel
  have hw := rootNumberNode_proofNB P ℓ hadm hSel
  obtain ⟨h, hG⟩ := exists_genusPartnerNB (L.toBrT.hl P) (L.toBrT.twistSign P) P.oddModular hadm hw
  obtain ⟨δ, -, h1, h2⟩ := rcSteps_or_rankOne_of_leavesBrOENBNC P L hE hC hPost hadm hSel hG
  by_cases hU : ((L.data ℓ h).withChoices h δ).OddEmptyUnit
  · exact Or.inl (h1 hU)
  · exact Or.inr (fixedFieldPackage_of_stepsNB hadm P
      ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof _ (h2 hU) hSel hU)

/-- **Theorem 5.3 with the post leaves `PostLeavesTCE`** (PROVED; the proof of
`Ms4Final.restrictedConverseGenuine_of_leavesBrOC`). -/
theorem restrictedConverseGenuine_of_leavesBrOENBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (L : RCLeavesBrONBNC Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTCE ClrL W) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_nodesNB P (branchPackageNode_of_leavesBrOENBNC P L hE hC hPost)
    ZInQ.Manuscript.RC.Boolean.missingAddressNode

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
