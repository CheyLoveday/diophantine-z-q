import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.GenuineSR
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.CompanionInputs

/-!
# The leaves with the common-coordinate leaf through retained models, asked in Branch 2 only

Manuscript `diophantine_zq.tex`, the branch split of tex 2584–2593 (Branch 1: the odd empty
configuration is a unit and (O.8) gives analytic rank one; Branch 2: the companion `k`, the family
and the coordinates are constructed), Lemma `ex:arith-common-coordinate` (tex 4142–4328).

Two changes against `RCLeaves`:

1. **The common-coordinate leaf through retained models.** `PostLeavesSR W` is `PostLeaves W`
   with the field `common_coordinate : CommonCoordinateInputsNF` replaced by
   `common_coordinate_sr : CommonCoordinateInputsGenuineSR` (`GenuineSR.lean`). The field
   `common_coordinate` of `PostLeaves` is then PROVED (`PostLeavesSR.toPostLeaves`, through
   `commonCoordinateInputsNF_of_genuineSR`). A discharge of these leaves therefore has to go through
   the staged presentation, lane E2's classes and the minimal retained models.
2. **The post leaves are asked in Branch 2 only.** `RCLeavesBr Post` is `RCLeaves` with the field
   `post` replaced by `post : … → ¬ OddEmptyUnit → Post …`, for any family `Post` of post-leaf
   structures that implies `PostLeaves`. The assembly (`rcSteps_or_rankOne_of_leavesBr`) splits on
   the branch right after the odd minimum `δ_o` is attained: in Branch 1 analytic rank one comes
   from the pre leaves alone (visibility, the advancing stages and `D = 1` admissible, as in
   `rc_of_oddEmptyUnit`); in Branch 2 the post leaves are available and the thirteen steps are
   assembled as in `rcSteps_of_leaves`. So the scope departure "demanded in both branches" of
   `RCLeaves.post` (and of `PostLeaves.calibration`, `common_coordinate`, `clearing_model`) is not
   needed. In particular the E2 inputs, which need `¬ OddEmptyUnit`, are only ever asked where that
   hypothesis is available.

* `analyticRankOne_of_branchOne` (PROVED): Branch 1 from visibility, the stages and `D = 1`;
* `PostLeavesSR`, `PostLeavesSR.toPostLeaves`; `RCLeavesBr`, `rcLeavesBr_of_rcLeaves` (PROVED: `RCLeaves`
  is at least as strong as `RCLeavesBr PostLeaves`);
* **`rcSteps_or_rankOne_of_leavesBr`**, **`branchPackageNode_of_leavesBr`**,
  **`restrictedConverseGenuine_of_leavesBr`** (PROVED): Theorem 5.3 from `Prints` and
  `RCLeavesBr Post`;
* **`restrictedConverseGenuine_of_leavesSR`** (PROVED): the case `Post = PostLeavesSR`;
* `companionFact_of_leaf` (PROVED): in Branch 2 the companion fact that lane E2's constructors
  need comes from the companion leaf and the normalization of `L_*`, without `RCSteps`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology

attribute [local instance] Nat.fact_prime_two

/-! ### Branch 1 -/

/-- **Branch 1 from the pre-leaf targets** (tex 2584–2586): if the odd empty configuration is a
unit, visibility (O.8), the advancing stages and the admissibility of `D = 1` give analytic rank
one. The proof of `rc_of_oddEmptyUnit`, which reads only these three fields of `RCSteps`.
Kind: PROVED. -/
theorem analyticRankOne_of_branchOne {ℓ : ℕ} (D : RCData ℓ)
    (hvis : ∃ Cdet : ℤ, ∀ θ : ℕ, ∀ Dd : ℤ, D.admissible θ Dd → vZ (D.aθ θ Dd) < D.Mθ θ →
      AnalyticRank (Etw ℓ Dd) 1 ∧ (D.jgen Dd : WithTop ℤ) ≤ vZ (D.aθ θ Dd) + Cdet)
    (hstages : Tendsto D.Mθ (D.stages : Filter ℕ) atTop)
    (hone : ∀ θ : ℕ, D.admissible θ 1) (hU : D.OddEmptyUnit) :
    AnalyticRankOne (Ecurve ℓ) := by
  obtain ⟨θ, hval, hlt⟩ := oddEmptyUnit_stage D hU hstages
  obtain ⟨Cdet, hO8⟩ := hvis
  have hv : vZ (D.aθ θ 1) < (D.Mθ θ : WithTop ℤ) := by
    rw [hval]
    exact_mod_cast hlt
  have h := (hO8 θ 1 (hone θ) hv).1
  have h1 : Etw ℓ 1 = Ecurve ℓ := by
    simp only [Etw, Ecurve, Int.cast_one, qtwist_one_curve]
  rw [h1] at h
  exact (analyticRank_one_iff _).mp h

/-! ### The post leaves with the retained common-coordinate leaf -/

/-- **The post leaves with the common-coordinate leaf through retained models**: `PostLeaves`
with `common_coordinate` replaced by `common_coordinate_sr`. Kind: definition. -/
structure PostLeavesSR {ℓ : ℕ} (W : WData ℓ) : Prop where
  /-- as `PostLeaves.companion` (tex 2595–2603) -/
  companion : CompanionLeaf W
  /-- as `PostLeaves.address` (tex 2588–2593, 10268–10270) -/
  address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W
  /-- as `PostLeaves.calibration` (tex 3987–4141) -/
  calibration : CalibrationInputsH W.toRCData
  /-- the common-coordinate leaf on the staged presentation, with lane E2's classes and the
  relaxed end read in minimal retained models of the actual full-support complexes (tex
  2729–2737, 2914–2936, 3877–3892, 4142–4194, 4385–4451) -/
  common_coordinate_sr : CommonCoordinateInputsGenuineSR W.toRCData
  /-- as `PostLeaves.prim_regular` (tex 4976–5197) -/
  prim_regular : PrimRegularityInputsHPK W.toRCData
  /-- as `PostLeaves.clearing_model` (tex 5208–5645) -/
  clearing_model : ClearingInputsG3Q2 W.toRCData
  /-- as `PostLeaves.base_zero` (tex 4330–4376) -/
  base_zero : BaseZeroLeafInputsText W.toRCData

/-- **`PostLeaves` from `PostLeavesSR`**: the common-coordinate field through
`commonCoordinateInputsNF_of_genuineSR`. Kind: PROVED. -/
theorem PostLeavesSR.toPostLeaves {ℓ : ℕ} {W : WData ℓ} (h : PostLeavesSR W) : PostLeaves W where
  companion := h.companion
  address := h.address
  calibration := h.calibration
  common_coordinate := commonCoordinateInputsNF_of_genuineSR h.common_coordinate_sr
  prim_regular := h.prim_regular
  clearing_model := h.clearing_model
  base_zero := h.base_zero

/-- **The companion fact of Branch 2 from the companion leaf** (tex 2595–2603): the input
`CompanionFact` of `e2ChainInputsS_of_supportC`, from the leaf and the normalization of `L_*`,
with no `RCSteps`. Kind: PROVED. -/
theorem companionFact_of_leaf {ℓ : ℕ} {W : WData ℓ} (hL : LstarTarget W.toRCData)
    (h : CompanionLeaf W) (hodd : ¬ W.OddEmptyUnit) : CompanionFact W.toRCData :=
  companionTarget_of hL h hodd

/-! ### The leaves with the post leaves asked in Branch 2 only -/

/-- **The remaining hypotheses with the post leaves asked in Branch 2 only**: `RCLeaves` with
`post` conditional on `¬ OddEmptyUnit`, for a family `Post` of post-leaf structures.
Kind: definition. -/
structure RCLeavesBr (Post : (ℓ : ℕ) → WData ℓ → Prop) where
  /-- as `RCLeaves.hlPrint` -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- as `RCLeaves.shimuraEmbeddings` -/
  shimuraEmbeddings : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms
  /-- as `RCLeaves.carayolEulerFactors` -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- as `RCLeaves.faltingsRigidity` -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- as `RCLeaves.data` -/
  data : ∀ ℓ : ℕ, ℤ → WData ℓ
  /-- as `RCLeaves.pre` -/
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreLeaves ((data ℓ h).withHstar h)
  /-- the post leaves at the chosen `h_*` and the attained odd minimum `δ_o`, in Branch 2 only
  (tex 2589–2593) -/
  post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    ∀ δ : ℤ, IsLeast (data ℓ h).depthSet δ → ¬ ((data ℓ h).withChoices h δ).OddEmptyUnit →
      Post ℓ ((data ℓ h).withChoices h δ)

/-- **`RCLeaves` gives the branch form**: the post leaves of `RCLeaves`, asked in both branches,
are in particular available in Branch 2. Kind: definition. -/
def rcLeavesBr_of_rcLeaves (L : RCLeaves) : RCLeavesBr (fun _ W => PostLeaves W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun ℓ hadm hSel h hG δ hδ _ => L.post ℓ hadm hSel h hG δ hδ

variable {Post : (ℓ : ℕ) → WData ℓ → Prop}

/-- The modularity of the branch form, as `RCLeaves.modularNewform`. Kind: PROVED. -/
theorem RCLeavesBr.modularNewform (L : RCLeavesBr Post) (P : Prints) :
    PrintsAnalytic.ModularNewform :=
  PrintsAnalytic.modularNewform_of_printed P.bcdt
    (ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973ConjugateEigenforms.of_embedded
      L.shimuraEmbeddings)
    ZInQ.Contrib.RC53Assist.NewformGlueG0.li1975StrongMultiplicityOneWeightTwo_proved
    L.carayolEulerFactors L.faltingsRigidity

/-- Hoffstein–Luo for elliptic curves, as `RCLeaves.hl`. Kind: PROVED. -/
theorem RCLeavesBr.hl (L : RCLeavesBr Post) (P : Prints) : Nonvanishing.HoffsteinLuo :=
  Nonvanishing.FromRC8.hoffsteinLuo_of_curve
    (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint (L.modularNewform P)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)

/-- BFH's twist sign, as `RCLeaves.twistSign`. Kind: PROVED. -/
theorem RCLeavesBr.twistSign (L : RCLeavesBr Post) (P : Prints) : Nonvanishing.BFHTwistSign :=
  Nonvanishing.FromRC8.bfhTwistSign_of_curve
    (TwistDictionary.twistedRootNumberCurve_of_print
      PrintsAnalytic.twistedFunctionalEquation_proved (L.modularNewform P)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewform (L.modularNewform P))

/-- The Artin factorization, as `RCLeaves.artin`. Kind: PROVED. -/
theorem RCLeavesBr.artin (L : RCLeavesBr Post) (P : Prints) :
    ZInQ.Contrib.CloudB3RC53.GenusOdd.ArtinFactorization :=
  ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional (L.modularNewform P)

/-- Root numbers, as `RCLeaves.rootNumberExists`. Kind: PROVED. -/
theorem RCLeavesBr.rootNumberExists (L : RCLeavesBr Post) (P : Prints) :
    Nonvanishing.FromRC8.RootNumberExists :=
  fun _ hA => PrintsAnalytic.exists_rootNumber (L.modularNewform P)
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA

/-- **The steps in Branch 2, analytic rank one in Branch 1** (PROVED): the proof of
`rcSteps_of_leaves`, split on the branch after `δ_o` is attained. -/
theorem rcSteps_or_rankOne_of_leavesBr (P : Prints) (L : RCLeavesBr Post)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeaves W) {ℓ : ℕ} (hadm : Adm ℓ)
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
  have h35 : Eq35Target W₁ :=
    eq35Target_of_inputsAR W₁ hp.eq35
  obtain ⟨CR, h35A⟩ := h35 A
  obtain ⟨δ, hδ⟩ := exists_oddMinimum W₁ h33 h34 h35A hCdet hglue
    (witnessLeaf_of_oddInstance Io hstages)
  refine ⟨δ, ?_, ?_⟩
  · -- Branch 1: the pre-leaf targets suffice
    intro hU
    exact analyticRankOne_of_branchOne ((L.data ℓ h).withChoices h δ).toRCData ⟨Cdet, hCdet⟩
      hstages hone hU
  · -- Branch 2: the post leaves
    intro hU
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
    have h47 : CommonCoordinateTarget W₂.toRCData :=
      commonCoordinateTarget_of_NF hq.common_coordinate
    have hheight : HeightOneTarget W₂.toRCData :=
      heightOneTarget_of_HPK _ hq.prim_regular h47
    have hclear : ClearingTarget W₂.toRCData :=
      clearingTarget_of_G3Q2 _ hheight hq.clearing_model
    have hbz : BaseZeroTarget W₂.toRCData :=
      baseZeroTarget_of_LF P (commonCoordinateInputsLF_of_NF hq.common_coordinate)
        (primRegularityInputs_of_HPK _ hq.prim_regular)
        (baseZeroLeafInputs_of_text (L.artin P) hq.base_zero)
    exact rcSteps_of_targets _ hL₂ hG₂ hvis₂ hstages hone
      (companionTarget_of hL₂ hq.companion)
      ⟨Cper, h34k⟩ hfam (calibrationTarget_of_H P hadm.1 hq.calibration) h47 hheight hclear hbz

/-- **`BranchPackageNode` from the branch form of the leaves** (PROVED). -/
theorem branchPackageNode_of_leavesBr (P : Prints) (L : RCLeavesBr Post)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeaves W) : BranchPackageNode := by
  intro ℓ hadm hSel
  have hw := rootNumberNode_proof P ℓ hadm hSel
  obtain ⟨h, hG⟩ := exists_genusPartner (L.hl P) (L.twistSign P) P.bcdt hadm.1 hw
  obtain ⟨δ, h1, h2⟩ := rcSteps_or_rankOne_of_leavesBr P L hPost hadm hSel hG
  by_cases hU : ((L.data ℓ h).withChoices h δ).OddEmptyUnit
  · exact Or.inl (h1 hU)
  · exact Or.inr (fixedFieldPackage_of_steps hadm.1 P
      ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof _ (h2 hU) hSel hU)

/-- **Theorem 5.3 from `Prints` and the branch form of the leaves** (PROVED). -/
theorem restrictedConverseGenuine_of_leavesBr (P : Prints) (L : RCLeavesBr Post)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeaves W) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_nodes P (branchPackageNode_of_leavesBr P L hPost)
    ZInQ.Manuscript.RC.Boolean.missingAddressNode

/-- **Theorem 5.3 from `Prints` and the leaves with the retained common-coordinate leaf, asked in
Branch 2 only** (PROVED). -/
theorem restrictedConverseGenuine_of_leavesSR (P : Prints)
    (L : RCLeavesBr (fun _ W => PostLeavesSR W)) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBr P L (fun _ _ h => h.toPostLeaves)

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf
