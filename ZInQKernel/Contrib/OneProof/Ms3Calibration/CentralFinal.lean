import ZInQKernel.Contrib.OneProof.Ms2Final.Final
import ZInQKernel.Contrib.OneProof.Ms3Calibration.CentralRoute

/-!
# Theorem 5.3 with the central calibration leaf

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603); the calibration
(tex 3987–4141) with the primitive model supplied after central specialization (tex 3486–3494,
5315).

The assembly reads the calibration only through `calibrationTarget_of_H P hadm.1 hq.calibration`.
Here:

* `PostLeavesTC` (definition): `MsRetarget.PostLeavesT` with `calibration : CalibrationTarget`;
  `rcSteps_or_rankOne_of_leavesBrTC`, `branchPackageNode_of_leavesBrTC`,
  `restrictedConverseGenuine_of_leavesBrTC` (PROVED): the generic assembly, copied, reading the
  target directly;
* `w7c_postLeavesTC_of_package` (PROVED): `w7c_postLeavesT_of_package` with the calibration target;
* `PostLeavesMS3`, `RCLeavesMS3` (definitions, data): `PostLeavesMS2`, `RCLeavesMS2` with `hmod`
  replaced by the central leaf `cal3ModelLeafCoreC`; `PostLeavesMS3.toPostLeavesTC` (PROVED, the
  calibration target by `cal3_calibrationTarget`), `RCLeavesMS3.toRCLeavesBrT` (definition);
* **`restrictedConverseGenuine_of_leavesMS3`** (PROVED);
* `PostLeavesMS3.ofMS2`, `RCLeavesMS3.ofMS2` (definitions): from the `MS2` leaves and the
  `Λ`-level leaf with nonzero central Kummer adjugates (`cal3_of_cal2`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration


section Assembly

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf

attribute [local instance] Nat.fact_prime_two
open ZInQ.Contrib.OneProof.MsRetarget

/-- **The post leaves with the calibration target**: the fields of `MsRetarget.PostLeavesT`, with
`calibration : CalibrationTarget W.toRCData` in place of `CalibrationInputsH` (the assembly
reads the calibration only through its target). Kind: definition. -/
structure PostLeavesTC (ClrL : (ℓ : ℕ) → WData ℓ → Prop) {ℓ : ℕ} (W : WData ℓ) : Prop where
  /-- as `PostLeavesSR.companion` -/
  companion : CompanionLeaf W
  /-- as `PostLeavesSR.address` -/
  address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W
  /-- as `PostLeavesSR.calibration` -/
  calibration : CalibrationTarget W.toRCData
  /-- as `PostLeavesSR.common_coordinate_sr` -/
  common_coordinate_sr : CommonCoordinateInputsGenuineSR W.toRCData
  /-- as `PostLeavesSR.prim_regular` -/
  prim_regular : PrimRegularityInputsHPK W.toRCData
  /-- the clearing leaf (tex 5208–5645) -/
  clearing : ClrL ℓ W
  /-- as `PostLeavesSR.base_zero` -/
  base_zero : BaseZeroLeafInputsText W.toRCData

variable {Eq35L ClrL : (ℓ : ℕ) → WData ℓ → Prop} {Post : (ℓ : ℕ) → WData ℓ → Prop}

/-- **The steps in Branch 2, analytic rank one in Branch 1, with both leaves parameters**
(PROVED): the proof of `rcSteps_or_rankOne_of_leavesBr`, with (3.5) from `hE` and the clearing
target from `hC`. -/
theorem rcSteps_or_rankOne_of_leavesBrTC (P : Prints) (L : RCLeavesBrT Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTC ClrL W) {ℓ : ℕ} (hadm : Adm ℓ)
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
      ⟨Cper, h34k⟩ hfam hq.calibration h47 hheight hclear hbz

/-- **`BranchPackageNode` from the leaves with both leaves parameters** (PROVED). -/
theorem branchPackageNode_of_leavesBrTC (P : Prints) (L : RCLeavesBrT Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTC ClrL W) : BranchPackageNode := by
  intro ℓ hadm hSel
  have hw := rootNumberNode_proof P ℓ hadm hSel
  obtain ⟨h, hG⟩ := exists_genusPartner (L.hl P) (L.twistSign P) P.bcdt hadm.1 hw
  obtain ⟨δ, h1, h2⟩ := rcSteps_or_rankOne_of_leavesBrTC P L hE hC hPost hadm hSel hG
  by_cases hU : ((L.data ℓ h).withChoices h δ).OddEmptyUnit
  · exact Or.inl (h1 hU)
  · exact Or.inr (fixedFieldPackage_of_steps hadm.1 P
      ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof _ (h2 hU) hSel hU)

/-- **Theorem 5.3 from `Prints` and the leaves with the (3.5) and clearing leaves parameters**
(PROVED). -/
theorem restrictedConverseGenuine_of_leavesBrTC (P : Prints) (L : RCLeavesBrT Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTC ClrL W) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_nodes P (branchPackageNode_of_leavesBrTC P L hE hC hPost)
    ZInQ.Manuscript.RC.Boolean.missingAddressNode

end Assembly

section Final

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
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.ThetaBound (withTheta)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.MsProp96 (SwitchPrimesRegular)
open ZInQ.Contrib.OneProof.MsCalibration (PackageMovingTraceBound PackagePresentations)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Contrib.OneProof.Ms2Calibration (CompanionAddressDataSevenT cEE)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.AddressGenuine (KSplitSeed)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (CompanionAddressDataSevenT
  genuineSelmerPackageK_of_companionSevenT packageMovingTraceBound_of_companionSevenT
  packagePresentations_of_companionSevenT)

section W7c

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}


/-- **`w7c_postLeavesT_of_package` with the calibration target** (PROVED): the same argument,
producing `PostLeavesTC` from the calibration target in place of `CalibrationLeafGW`. -/
theorem w7c_postLeavesTC_of_package [(Ecurve ℓ).IsElliptic] {hℓ : 0 < ℓ}
    {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
    {c : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
    {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
    {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hM : ModularNewform)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar)
    (oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
      (canonCoordInputsK D hK hℓ c hodd J hJB).labelData)
    (models : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ c hodd J hJB).T),
        EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsK D hK hℓ c hodd J hJB).labelData
          (RevGen (canonCoordInputsK D hK hℓ c hodd J hJB).T G.r))
    (kseed : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ c hodd J hJB).T),
        KSplitSeed ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsK D hK hℓ c hodd J hJB).labelData
          (RevGen (canonCoordInputsK D hK hℓ c hodd J hJB).T G.r))
    (pkg : GenuineSelmerPackageK ((canonDataK D kSel ℓ h).withChoices h δ))
    (cE : ℕ)
    (clearing : ClearingLeafS pkg cE) (base_zero : BaseZeroLeafGS pkg)
    (prim_regular : PrimRegularG pkg.toGenuineSelmerPackage)
    (calibration : CalibrationTarget ((canonDataK D kSel ℓ h).withChoices h δ).toRCData) :
    PostLeavesTC ClrLeafS ((canonDataK D kSel ℓ h).withChoices h δ) :=
  { companion := c
    address := fun _ =>
      addressDensityLeaf_at hWN hW hR hB ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
        (GlueSweep.Ana.levelSupport_of_modularNewform hM)
        (canonCoordInputsK D hK hℓ c hodd J hJB) C₀ hC c hodd oddModels
        (fun hk G => ⟨models hk G, kseed hk G⟩)
    calibration := calibration
    common_coordinate_sr := pkg.toGenuineSelmerPackage.toGenuineSR
    prim_regular := prim_regular.toHPK
    clearing := ⟨inferInstance, pkg, cE, clearing⟩
    base_zero := base_zero.toText }

end W7c

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves with every proved discharge wired in**, at the binders of
`PostLeavesMSGS`, the support condition `hS` of its consumer and the modular Galois leaves
`mgl`. The fields `elliptic`, `full`, `oddModels`, `models`, `seeds`, `prim_regular`, `base_zero`,
`clearing` and `calibration` of `PostLeavesMSGS` are replaced by the inputs of their adapters,
over the package `w6hPkg`; `full` by the condition `hS6` that the support contains the places
above `6ℓ`; `c_E` is the constant `cEE`. The closed statements `serre`, `cmj`, `milne`,
`iwasawa`, the print bundles and `mgl` are parameters (taken once in `RCLeavesMS2`).
Kind: definition (data). -/
structure PostLeavesMS3 (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints) (serre : SerreThm3) (cmj : CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrints) :
    Type 1 where
  /-- the inputs of the even constituent model at one place, for every genuine even source
  (`w7c_models`, from the modular Galois leaves) -/
  even : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
    W7cEvenInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
      (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
      (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)
  /-- the half-integral blocks at the fresh `K`-split primes, for every genuine even source
  (`w7c_kSplitSeed`) -/
  half : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
    (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
    W7cHalfBlocks (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
  /-- Frobenius traces of `E_ℓ` -/
  frobTrace : FrobeniusTrace (Ecurve ℓ)
  /-- the support of the coefficient datum (tex 2747–2781) -/
  S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
    ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))))
  /-- the support contains the places above `6ℓ` (gives `full`, `pkg2_full`) -/
  hS6 : ∀ v : HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
    ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))),
    ((6 * ℓ : ℕ) : 𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))) ∈ v.asIdeal → v ∈ S
  /-- the address packages over the derived coefficient datum, ultrafilter and the bounded
  moving character over the companion `w6hFamΨ` -/
  addr : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S
  /-- the stagewise clearing data at `c_E = cEE`, the retained sources chosen by Lemma 9.1 and the
  central comparison on the repaired route (`w8a_clearingInputs_L9`, then `pkg2_clearing`) -/
  clr : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    W8aClearingInputsL9 riPrints
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr)
      (cEE serre cmj hℓ)
  /-- the base-zero inputs at every final family: the Heegner-stage route with the Lemma 8.8
  fields from the repaired central fibre (`W6hBaseZeroInputs.toLeaf`; `InputsOverCompanion`
  PROVED for this package) -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    SelmerCorankOneOverK ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin →
      AnalyticRank (Etw ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family,
        ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
          Nonempty (W6hInputsRep
            (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
              frobTrace milne iwasawa S addr) hF
            (companionFactSeven_of_companionLeaf companion hodd)
            (w6h_inputsOverCompanion Co Ce F hF))
  /-- built switching configurations at the switch primes
  (`switchPrimesRegular_of_builtSwitchConfigs`, then `pkg2_prim_regular_of_switchPrimesRegular`) -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    Ms2Switches.BuiltSwitchConfigs (GenuineSelmerPackageK.toGenuineSelmerPackage
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr))
  /-- the statements behind `rank_one` over `ℚ(√k)` (`cal2_leafGW_of_core`) -/
  rankOne : Cal2RankOneInputs ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin
  /-- the calibration models with the moving data from the package and the central primitive
  model, at the two PROVED package statements (`packageMovingTraceBound_of_companionSevenT`,
  `packagePresentations_of_companionSevenT`) -/
  hmodC : letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    cal3ModelLeafCoreC
      (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
        milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      (cEE serre cmj hℓ) (cal2_hN hM hadm)
      (w6h_packageMovingTraceBound (cal2_hN hM hadm))
      w6h_packagePresentations

/-- **The post leaves of the generic assembly from `PostLeavesMS3`** (PROVED):
`w7c_postLeavesT_of_package` at the package `w6hPkg` (bounded moving character over the
companion) with `c_E = cEE`; the even models
by `w7c_models`, the `K`-split seed by `w7c_kSplitSeed`; the clearing by `w8a_clearingInputs_L9`
and `pkg2_clearing`; base zero by `W6hBaseZeroInputs.toLeaf`; the regularity by
`switchPrimesRegular_of_builtSwitchConfigs`; the calibration by `cal2_leafGW_of_core` with the
two package statements PROVED. -/
theorem PostLeavesMS3.toPostLeavesTC {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
    {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
    {companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
    {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
    {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
    {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
    {hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h}
    {hM : ModularNewform} {hadm : Adm ℓ} {Pr : Prints} {serre : SerreThm3} {cmj : CMjInteger}
    {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {hMW : MordellWeilNumberFieldPrint}
    {riPrints : RIPrints}
    (p : PostLeavesMS3 hK mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints)
    (oddModels : OddDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
      (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hC : C₀.Lstar = ((canonDataK D kSel ℓ h).withChoices h δ).Lstar) :
    PostLeavesTC ClrLeafS ((canonDataK D kSel ℓ h).withChoices h δ) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full p.S p.hS6
  w7c_postLeavesTC_of_package hK hWN hW hR hB hM hC oddModels
    (w7c_models hK mgl hℓ hodd companion J hJB A hkA hS p.even)
    (w7c_kSplitSeed hK mgl hℓ hodd companion J hJB A hkA hS p.half)
    (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ p.frobTrace
      milne iwasawa p.S p.addr)
    (cEE serre cmj hℓ)
    (pkg2_clearing (w8a_clearingInputs_L9 p.clr))
    (W6hBaseZeroInputs.toLeaf ⟨w6h_inputsOverCompanion, p.rep⟩)
    (pkg2_prim_regular_of_switchPrimesRegular _
      (Ms2Switches.switchPrimesRegular_of_builtSwitchConfigs p.sw))
    (cal3_calibrationTarget _ _ _ hM hadm Pr p.rankOne
      (w6h_packageMovingTraceBound (cal2_hN hM hadm)) w6h_packagePresentations hMW p.hmodC)

end Post

/-- **The leaves of Theorem 5.3 with every proved discharge wired in**, over the base data
`fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep` (the theta coefficient bound by the stage setups):

* the printed statements taken once: Hoffstein–Luo, the closed statements `serre`, `cmj`,
  `milne`, `iwasawa`, Mordell–Weil, the retained-model prints, the modular Galois leaves (whose
  Carayol field also feeds the source table), the Miyake and Casselman statements;
* the inputs of the genuine Appendix E chain `appE`;
* the odd side: the theta-side leaves with constructed rows `rows` and the condition `hB` on the
  stage setups;
* the pre side: the partition bridge and the stagewise (3.5) inputs;
* at every final datum: `PostLeavesMS3` and the reduced App F inputs `W4OAppF` of the odd
  models.

Kind: definition (data). -/
structure RCLeavesMS3 (P : Prints) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) :
    Type 1 where
  /-- PRINT: Hoffstein–Luo -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- PRINT: Serre's Theorem 3 -/
  serre : SerreThm3
  /-- PRINT: integrality of CM `j`-invariants -/
  cmj : CMjInteger
  /-- PRINT (paraphrased): Milne, ADT I.2.8 -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 -/
  iwasawa : IwasawaGenerators
  /-- PRINT: Mordell–Weil over number fields -/
  hMW : MordellWeilNumberFieldPrint
  /-- PRINT: the Milne and Silverman statements of the retained models (Lemma 9.1) -/
  riPrints : RIPrints
  /-- PRINT (and standard infrastructure): the modular Galois representations of the constituent
  models (`ModularGaloisLeaves`) -/
  mgl : ModularGaloisLeaves
  /-- PRINT: Miyake, Theorem 4.6.17 -/
  miyake : MiyakeThm4617
  /-- PRINT: Casselman's oldspace statement for principal series -/
  oldspacePS : CasselmanOldspacePS
  /-- the inputs of the genuine Appendix E chain at the level `N₀ ℓ` (gives (3.2) and `h9`,
  `w8a_scalar32`; the level is nonzero by `ms2_level`) -/
  appE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
    @ZInQ.Manuscript.Ms2AppE.AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm)
      (EvenUpperText.N₀ ℓ) (ms2_level P ℓ hadm) (C₀ ℓ)
  /-- the theta-side leaves with constructed rows at every genus partner -/
  rows : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    Ms2OddRowLeaves P (modularNewform_of_fields P shim car fal) hadm (Θ ℓ h)
  /-- the fixed support lies in the exclusion of the stage setups -/
  hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
    supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B
  /-- the partition bridge at the canonical pre data (`pre2Gap_partition`) -/
  partition : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (h : ℤ), IsGenusPartner ℓ h →
    pre2Gap_partition ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
      (pre2_supportSpec (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T hadm.1 h)
  /-- the stagewise (3.5) inputs with the package from Lemma 9.1 and the central comparison on the
  repaired route, at every genus partner (`w8a_eq35Inputs`) -/
  eq35 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    @W8aEq35Inputs ℓ (pre2_isElliptic hadm)
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
  /-- the post leaves and the App F inputs of the odd models at every final datum -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ →
    ∀ (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit) (hℓ : 0 < ℓ)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ).toRCData.S)
      (c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
        δ).kfin = (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelection C₀ T) ℓ h),
      Nonempty (PostLeavesMS3 (kSpecM P C₀ T) mgl hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd2_odd P (modularNewform_of_fields P shim car fal) shim car
          fal D₀ C₀ T Θ (fun ℓ hadm hSel h hG => (rows ℓ hadm hSel h hG).toOdd2Leaves) ℓ hadm hSel h
          hG))
        (odd2_odd_B P (modularNewform_of_fields P shim car fal) shim car fal D₀ C₀ T Θ
          (fun ℓ hadm hSel h hG => (rows ℓ hadm hSel h hG).toOdd2Leaves) hB ℓ
          hadm hSel h hG)
        (Classical.choice hA) hkA hS (modularNewform_of_fields P shim car fal) hadm P serre cmj
        milne iwasawa hMW riPrints) ∧
      Nonempty (W4OAppF (P := P) (hM := modularNewform_of_fields P shim car fal) (shim := shim)
        (car := car) (fal := fal) (D₀ := D₀) (C₀ := C₀) (T := T) (Θ := Θ)
        (kSpecM P C₀ T) (fun ℓ hadm hSel h hG => (rows ℓ hadm hSel h hG).toOdd2Leaves) hB hadm
        hSel hG hodd hℓ c)

variable {P : Prints} {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- (3.2) at the fixed level from the genuine Appendix E chain (PROVED, `w8a_scalar32`). -/
theorem RCLeavesMS3.scalar32 (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) :
    ∀ ℓ : ℕ, Adm ℓ → Even.EvenScalar32 (Ecurve ℓ) (EvenUpperText.N₀ ℓ) (C₀ ℓ) :=
  w8a_scalar32 (ms2_level P) L.appE

/-- The theta-side leaves of `Odd2Leaves` from the constructed rows (definition). -/
def RCLeavesMS3.X (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) :
    ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P (modularNewform_of_fields P shim car fal) hadm.1 (Θ ℓ h) :=
  fun ℓ hadm hSel h hG => (L.rows ℓ hadm hSel h hG).toOdd2Leaves

/-- The inputs of the auxiliary factor and the even upper estimate (definition): the closed
statements taken once, (3.2) from `RCLeavesMS3.scalar32`. -/
def RCLeavesMS3.auxEven (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) :
    W2fInputs (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T where
  prints := P
  modular := modularNewform_of_fields P shim car fal
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := L.scalar32
  joint := L.mgl.carayol
  miyake := L.miyake
  oldspacePS := L.oldspacePS
  partition := L.partition

/-- **The leaves of the generic assembly from `RCLeavesMS3`** (definition): the construction of
`rcLeavesBrT_of_leavesMSGS` (in `MsRetarget.FinalGS`) over the base data
`fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep`; `pre` by `w2f_pre` with `w8a_eq35Inputs`, `odd_staged`
by `odd2_odd`, the post leaves by `PostLeavesMS2.toPostLeavesT` with the odd models from
`w4o_appF`; the companion leaf, `hS2N`, the selection and the support condition as there. -/
def RCLeavesMS3.toRCLeavesBrT (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h) :
    RCLeavesBrT Eq35LeafS (fun _ W => PostLeavesTC ClrLeafS W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := shim
  carayolEulerFactors := car
  faltingsRigidity := fal
  data := dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T
  pre ℓ hadm hSel h hG :=
    { stage_support := stageSupport_canonDataK
        (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSpecM P C₀ T) ℓ h
      aux_factor := (w2f_pre L.auxEven (fun ℓ hadm hSel h hG =>
        @w8a_eq35Inputs ℓ (pre2_isElliptic hadm) _ (L.eq35 ℓ hadm hSel h hG)) ℓ hadm hSel h
          hG).aux_factor
      even_upper := (w2f_pre L.auxEven (fun ℓ hadm hSel h hG =>
        @w8a_eq35Inputs ℓ (pre2_isElliptic hadm) _ (L.eq35 ℓ hadm hSel h hG)) ℓ hadm hSel h
          hG).even_upper
      odd_staged := ⟨odd2_odd P (modularNewform_of_fields P shim car fal) shim car fal D₀ C₀ T Θ
        L.X ℓ hadm hSel h hG⟩
      eq35 := (w2f_pre L.auxEven (fun ℓ hadm hSel h hG =>
        @w8a_eq35Inputs ℓ (pre2_isElliptic hadm) _ (L.eq35 ℓ hadm hSel h hG)) ℓ hadm hSel h
          hG).eq35 }
  post ℓ hadm hSel h hG δ hδ hU := by
    have hM := modularNewform_of_fields P shim car fal
    have c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ) :=
      companionLeaf_canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀)
        (kSpecM P C₀ T)
        (Nonvanishing.FromRC8.hoffsteinLuo_of_curve
          (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint hM
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved))
        (Nonvanishing.FromRC8.bfhTwistSign_of_curve
          (TwistDictionary.twistedRootNumberCurve_of_print
            PrintsAnalytic.twistedFunctionalEquation_proved hM
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
          (GlueSweep.Ana.levelSupport_of_modularNewform hM))
        P.bcdt
        (fun _ hA => PrintsAnalytic.exists_rootNumber hM
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
        hadm.1 (rootNumberNode_proof P ℓ hadm hSel) hG
        ⟨odd2_odd P hM shim car fal D₀ C₀ T Θ L.X ℓ hadm hSel h hG⟩ δ
    have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ).toRCData.S :=
      hS2N_of_avoidSet_subset P.bcdt hadm.1 (avoidSet_subset_supportOfK (kSelection C₀ T) ℓ h)
    obtain ⟨hA, hkS, -⟩ := exists_selection_kSelection (C₀ := C₀) (T := T) (h := h) hadm.1
      (rootNumberNode_proof P ℓ hadm hSel) hM
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR
      (pre2_h9 P L.scalar32 ℓ hadm) (fun p hp => avoidSet_prime p (hTa ℓ h hp))
    obtain ⟨⟨p⟩, ⟨o⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hadm.1 hS2N c hA hkS
      (finalSupport_subset_supportOfK (hTa ℓ h) _ hkS)
    exact p.toPostLeavesTC (kSpecM P C₀ T) (w4o_appF hδ o).oddModels hWN hW hR P.bcdt rfl

/-- **Theorem 5.3 with every proved discharge wired in** (PROVED): the generic assembly
`restrictedConverseGenuine_of_leavesBrT` (as in `restrictedConverseGenuine_of_leavesMSGS`) at
`RCLeavesMS3.toRCLeavesBrT`, over the base data whose theta coefficient is bound by `Θ`. -/
theorem restrictedConverseGenuine_of_leavesMS3 (P : Prints)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBrTC P (L.toRCLeavesBrT hBFH hTa)
    (fun _ _ h => h.toTarget) (fun _ _ h h1 => h.toTarget h1) (fun _ _ h => h)

section PostConv

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The central Kummer adjugate condition on the `MS2` post leaves**: the `Λ`-level calibration
leaf of `PostLeavesMS2` with, at every model, `(D_K.map central).adjugate ≠ 0`
(`cal2ModelLeafCoreA`). Kind: definition. -/
def postLeavesMS2CentralAdj {mgl : ModularGaloisLeaves}
    {hℓ : 0 < ℓ}
    {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
    {companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
    {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
    {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
    {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
    {hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h}
    {hM : ModularNewform} {hadm : Adm ℓ} {Pr : Prints} {serre : SerreThm3} {cmj : CMjInteger}
    {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {hMW : MordellWeilNumberFieldPrint}
    {riPrints : RIPrints}
    (q : PostLeavesMS2 hK mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints) : Prop :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full q.S q.hS6
  cal2ModelLeafCoreA
    (w6hPkg (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ q.frobTrace
      milne iwasawa q.S q.addr)
    (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
    (cEE serre cmj hℓ) (cal2_hN hM hadm)
    (w6h_packageMovingTraceBound (cal2_hN hM hadm))
    w6h_packagePresentations

/-- **`PostLeavesMS3` from `PostLeavesMS2`** with the central Kummer adjugate condition
(`cal3_of_cal2`); every other field unchanged. Kind: definition. -/
def PostLeavesMS3.ofMS2 {mgl : ModularGaloisLeaves}
    {hℓ : 0 < ℓ}
    {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
    {companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
    {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
    {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
    {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
    {hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h}
    {hM : ModularNewform} {hadm : Adm ℓ} {Pr : Prints} {serre : SerreThm3} {cmj : CMjInteger}
    {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {hMW : MordellWeilNumberFieldPrint}
    {riPrints : RIPrints}
    (q : PostLeavesMS2 hK mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints) (hq : postLeavesMS2CentralAdj hK q) :
    PostLeavesMS3 hK mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints :=
  { q with
    hmodC := by
      have := pkg2_elliptic hℓ
      have := pkg2_full q.S q.hS6
      exact cal3_of_cal2 hq }

end PostConv

/-- **`RCLeavesMS3` from `RCLeavesMS2`** with the central Kummer adjugate condition at every post
datum (`PostLeavesMS3.ofMS2`); every other field unchanged. Kind: definition. -/
def RCLeavesMS3.ofMS2 (L : RCLeavesMS2 P hWN hW hR shim car fal D₀ C₀ T Θ)
    (hCA : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ →
    ∀ (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit) (hℓ : 0 < ℓ)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ).toRCData.S)
      (c : CompanionLeaf
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
        δ).kfin = (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelection C₀ T) ℓ h),
      ∀ q : PostLeavesMS2 (kSpecM P C₀ T) L.mgl hℓ hodd hS2N c
        (oddStagedWithChoices δ (odd2_odd P (modularNewform_of_fields P shim car fal) shim car
          fal D₀ C₀ T Θ (fun ℓ hadm hSel h hG => (L.rows ℓ hadm hSel h hG).toOdd2Leaves)
          ℓ hadm hSel h hG))
        (odd2_odd_B P (modularNewform_of_fields P shim car fal) shim car fal D₀ C₀ T Θ
          (fun ℓ hadm hSel h hG => (L.rows ℓ hadm hSel h hG).toOdd2Leaves) L.hB ℓ
          hadm hSel h hG)
        (Classical.choice hA) hkA hS (modularNewform_of_fields P shim car fal) hadm P L.serre L.cmj
        L.milne L.iwasawa L.hMW L.riPrints,
      postLeavesMS2CentralAdj (kSpecM P C₀ T) q) :
    RCLeavesMS3 P hWN hW hR shim car fal D₀ C₀ T Θ :=
  { L with
    post := fun ℓ hadm hSel h hG δ hδ hodd hℓ hS2N c hA hkA hS =>
      ⟨(L.post ℓ hadm hSel h hG δ hδ hodd hℓ hS2N c hA hkA hS).1.map fun q =>
        PostLeavesMS3.ofMS2 _ q (hCA ℓ hadm hSel h hG δ hδ hodd hℓ hS2N c hA hkA hS q),
        (L.post ℓ hadm hSel h hG δ hδ hodd hℓ hS2N c hA hkA hS).2⟩ }


end Final

end ZInQ.Contrib.OneProof.Ms3Calibration
