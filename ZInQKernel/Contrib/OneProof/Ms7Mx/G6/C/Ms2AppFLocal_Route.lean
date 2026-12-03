import ZInQKernel.Contrib.OneProof.Ms2AppFLocal.Route
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2AppFLocal_Model

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2AppFLocal.Route` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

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
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.Ms2AppFLocal

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix EvenUpperText PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC.AppFRealization ZInQ.Manuscript.RC.MsAppFLocal
variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
section Row

variable {P : EvenSourceNC W C τ} {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)] [NeZero (conductor W.S)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvdNC (P := P)) v)
variable (C₀ : SourceAtPlaceNC P (FixedRing v) (FixedField v))
variable (hLi : OldNewIndependenceWeightTwo)
variable (hB : IsMovingCharacterNC P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacterNC P i j.val (A (some j)).χ)
variable (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
variable (horder : ∃ e : ℕ, P.phaseData.η ^ (2 ^ e) = 1)
variable (htwo : (2 : 𝓞 F) ∈ v.asIdeal)
include hB hJ in
/-- **The per-set input on a placed row from the joint leaf** (PROVED from the listed
leaves): the row binder `PlacedGaloisInputNC` with the attachments of `CarayolThmAJointDet`. -/
theorem placedGaloisInput_of_jointNC
    (j : C₀.K₀ →+* F) (hK : (FinitePlace.embedding v).comp j = C₀.eK)
    (hC : F.subtype.comp j = C₀.eC) (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
    (hMiy : MiyakeThm4617) (hOld : CasselmanOldspacePS) (B : ℕ)
    (hroot : ∀ q ∈ U, (Real.sqrt (q : ℝ) : ℂ) ∈ D.E) :
    PlacedGaloisInputNC (hS := hS) C₀ j hK hC htwo hodd horder hLi B U hU := by
  let att : D.sourceAttachmentsNC (hS := hS) hLi :=
    attachmentsOfJoint (T := evenTypes W.S hS.1) D hLi htwo hJoint
  refine ⟨A, hB, hJ, D, att, ?_⟩
  refine D.cuspidalLocalAt_of_comparisonsNC hU C₀ (D.fieldMap_sourceNC C₀ j hK hC) hLi hB hJ hodd
    att horder htwo B (fun q hq Qp => ?_) (fun q hq => D.dilationWhittakerAt_of_formsNC hLi (hU q hq).1)
  let : Fact q.Prime := ⟨(hU q hq).1⟩
  exact D.ramifiedNewvectorAt_of_whittakerTestsNC hLi att Qp
    (D.ramifiedLocalModelAt_of_localWeilNC hLi att hU hB hJ hq (hroot q hq)
      (fun r hr => ramifiedPrincipalInputsAt_of_jointNC D hU hB hJ hq hLi htwo hJoint hMiy hOld
        Qp r hr))

end Row

variable (hS : SupportSpec W)
/-- **The scoped realization of one source at every budget from the joint leaf** (PROVED from
the listed leaves). -/
theorem budgetRealization_of_jointNC (Q : EvenSourceNC W C τ) (S : ScopedSourceNC Q)
    (j : S.C₀.K₀ →+* S.F) (hK : (FinitePlace.embedding S.v).comp j = S.C₀.eK)
    (hC : S.F.subtype.comp j = S.C₀.eC) (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal)
    (horder : ∃ e : ℕ, Q.phaseData.η ^ (2 ^ e) = 1)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) (B : ℕ) :
    letI : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
    BudgetRealizationScopedNC (hS := hS) S.C₀ S.i B := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  refine budgetRealization_of_placedNC S.C₀ j hK hC htwo S.sign horder
    oldNewIndependenceWeightTwo_proved B ?_
  intro U hU _
  let : NeZero (movingLevelNC Q U) := ⟨movingLevel_neNC (P := Q) (hS := hS) hU⟩
  obtain ⟨A, hB, hJ⟩ := exists_actual_cuspidal_inventoryNC (P := Q) hS S.i U hU S.sign
  obtain ⟨D₀⟩ := exists_placedCuspLists A (evenBlockLevel_dvdNC (P := Q)) S.v
  obtain ⟨D, -, hroot⟩ := D₀.exists_with_local_square_roots U
  exact placedGaloisInput_of_jointNC hU D S.C₀ oldNewIndependenceWeightTwo_proved hB hJ S.sign
    horder htwo j hK hC hJoint hMiy hOld B hroot

/-- **`ScopedRealizationsNC` from Carayol's joint leaf** (PROVED from `CarayolThmAJointDet`,
`MiyakeThm4617` and `CasselmanOldspacePS`; no local-component input). -/
theorem scopedRealizations_of_jointNC (P : SourceFamilyNC W C)
    (hO : ∀ τ h, PhaseOriginNC (P τ h).phaseData)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) :
    ScopedRealizationsNC hS (scopedOfOriginNC hS P hO) := fun τ h B =>
  budgetRealization_of_jointNC hS (P τ h) (scopedOfOriginNC hS P hO τ h)
    (originFieldNC hS (P τ h) (hO τ h)) (origin_hKNC hS (P τ h) (hO τ h))
    (origin_hCNC hS (P τ h) (hO τ h)) (origin_twoNC hS (P τ h) (hO τ h)) (hO τ h).eta_order
    hJoint hMiy hOld B

end ZInQ.Manuscript.RC.Ms2AppFLocal
