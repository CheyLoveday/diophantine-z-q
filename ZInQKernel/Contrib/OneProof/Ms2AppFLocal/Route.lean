import ZInQKernel.Contrib.OneProof.Ms2AppFLocal.Model

/-!
# The App F realization from Carayol's clauses, without the adelic local component

`scopedRealizations_of_joint` produces `ScopedRealizations` for the scoped data constructed
from the character orders, and `preparedScopedRealizations_of_joint` the narrowed table, from

* the joint printed leaf `CarayolThmAJointDet` (Carayol 1986, Théorème A; UNREAD), which
  supplies the attached representations (`attachmentsOfJoint`) together with their ramified
  line and inertia determinant at the tested primes;
* Miyake's absolute value of `a_q` (`MiyakeThm4617`; UNREAD), for `a_q ≠ 0`;
* Casselman's oldspace dimension at the explicit principal series (`CasselmanOldspacePS`;
  UNREAD).

There is no input at a local component: the local model is the explicit principal series of
the inducing pair read from Carayol's clauses (`ramifiedPrincipalInputsAt_of_joint`), its
Whittaker normalization and the interchange are proved, and Carayol's comparison is proved on
the attached representation itself. In particular the Carayol leaf at `msComponent` (Carayol
together with an identification of the local component of the source with `msComponent`) is
not used. All results PROVED from the listed leaves.

The route does not go through `PrincipalInputsLeaf`, which is stated on the attachments of
`CarayolThmAFrob`; the per-set input `PlacedGaloisInput` chooses its attachments, and the
attachments of the joint leaf are used.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2AppFLocal

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix EvenUpperText PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC.AppFRealization ZInQ.Manuscript.RC.MsAppFLocal

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}

section Row

variable {P : EvenSource W C τ} {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel P b)
  (evenBlockSeries P hS i b)}
variable [NeZero (movingLevel P U)] [NeZero (conductor W.S)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvd (P := P)) v)
variable (C₀ : SourceAtPlace P (FixedRing v) (FixedField v))
variable (hLi : OldNewIndependenceWeightTwo)
variable (hB : IsMovingCharacter P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter P i j.val (A (some j)).χ)
variable (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
variable (horder : ∃ e : ℕ, P.phaseData.η ^ (2 ^ e) = 1)
variable (htwo : (2 : 𝓞 F) ∈ v.asIdeal)

include hB hJ in
/-- **The per-set input on a placed row from the joint leaf** (PROVED from the listed
leaves): the row binder `PlacedGaloisInput` with the attachments of `CarayolThmAJointDet`. -/
theorem placedGaloisInput_of_joint
    (j : C₀.K₀ →+* F) (hK : (FinitePlace.embedding v).comp j = C₀.eK)
    (hC : F.subtype.comp j = C₀.eC) (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
    (hMiy : MiyakeThm4617) (hOld : CasselmanOldspacePS) (B : ℕ)
    (hroot : ∀ q ∈ U, (Real.sqrt (q : ℝ) : ℂ) ∈ D.E) :
    PlacedGaloisInput (hS := hS) C₀ j hK hC htwo hodd horder hLi B U hU := by
  let att : D.sourceAttachments (hS := hS) hLi :=
    attachmentsOfJoint (T := evenTypes W.S hS.1) D hLi htwo hJoint
  refine ⟨A, hB, hJ, D, att, ?_⟩
  refine D.cuspidalLocalAt_of_comparisons hU C₀ (D.fieldMap_source C₀ j hK hC) hLi hB hJ hodd
    att horder htwo B (fun q hq Qp => ?_) (fun q hq => D.dilationWhittakerAt_of_forms hLi (hU q hq).1)
  let : Fact q.Prime := ⟨(hU q hq).1⟩
  exact D.ramifiedNewvectorAt_of_whittakerTests hLi att Qp
    (D.ramifiedLocalModelAt_of_localWeil hLi att hU hB hJ hq (hroot q hq)
      (fun r hr => ramifiedPrincipalInputsAt_of_joint D hU hB hJ hq hLi htwo hJoint hMiy hOld
        Qp r hr))

end Row

variable (hS : SupportSpec W)

/-- **The scoped realization of one source at every budget from the joint leaf** (PROVED from
the listed leaves). -/
theorem budgetRealization_of_joint (Q : EvenSource W C τ) (S : ScopedSource Q)
    (j : S.C₀.K₀ →+* S.F) (hK : (FinitePlace.embedding S.v).comp j = S.C₀.eK)
    (hC : S.F.subtype.comp j = S.C₀.eC) (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal)
    (horder : ∃ e : ℕ, Q.phaseData.η ^ (2 ^ e) = 1)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) (B : ℕ) :
    letI : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
    BudgetRealizationScoped (hS := hS) S.C₀ S.i B := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  refine budgetRealization_of_placed S.C₀ j hK hC htwo S.sign horder
    oldNewIndependenceWeightTwo_proved B ?_
  intro U hU _
  let : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
  obtain ⟨A, hB, hJ⟩ := exists_actual_cuspidal_inventory (P := Q) hS S.i U hU S.sign
  obtain ⟨D₀⟩ := exists_placedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v
  obtain ⟨D, -, hroot⟩ := D₀.exists_with_local_square_roots U
  exact placedGaloisInput_of_joint hU D S.C₀ oldNewIndependenceWeightTwo_proved hB hJ S.sign
    horder htwo j hK hC hJoint hMiy hOld B hroot

/-- **`ScopedRealizations` from Carayol's joint leaf** (PROVED from `CarayolThmAJointDet`,
`MiyakeThm4617` and `CasselmanOldspacePS`; no local-component input). -/
theorem scopedRealizations_of_joint (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) :
    ScopedRealizations hS (scopedOfOrigin hS P hO) := fun τ h B =>
  budgetRealization_of_joint hS (P τ h) (scopedOfOrigin hS P hO τ h)
    (originField hS (P τ h) (hO τ h)) (origin_hK hS (P τ h) (hO τ h))
    (origin_hC hS (P τ h) (hO τ h)) (origin_two hS (P τ h) (hO τ h)) (hO τ h).eta_order
    hJoint hMiy hOld B

/-- **`PreparedScopedRealizations` from Carayol's joint leaf** (PROVED from the same leaves). -/
theorem preparedScopedRealizations_of_joint (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) :
    PreparedScopedRealizations hS ((scopedOfOrigin hS P hO).toPrepared hS) :=
  fun τ h _ B =>
    budgetRealization_of_joint hS (P τ h) (scopedOfOrigin hS P hO τ h)
      (originField hS (P τ h) (hO τ h)) (origin_hK hS (P τ h) (hO τ h))
      (origin_hC hS (P τ h) (hO τ h)) (origin_two hS (P τ h) (hO τ h)) (hO τ h).eta_order
      hJoint hMiy hOld B

/-- **Both leaves at one record from Carayol's joint leaf** (PROVED; the statement of
`jointFaithful_of_components` with the local-component inputs replaced by
`CarayolThmAJointDet`, `MiyakeThm4617` and `CasselmanOldspacePS`). -/
theorem jointFaithful_of_joint (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hP : Prints)
    (hM : ModularNewform) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hs : EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) :
    (∃ P : SourceFamily W C, ∀ τ h, PhaseOrigin (P τ h).phaseData) ∧
      ∀ (P : SourceFamily W C) (_ : ∀ τ h, PhaseOrigin (P τ h).phaseData),
        JointFaithful (withPartitionCertificate W hS (symbolFamily P hS)) :=
  ⟨exists_family_with_origin hS hCW hℓ hWN hW hR hP.bcdt hH (hcond_of_support hS hℓ hM)
      (evenLowerBound_of_scalar32 hℓ hP hH hs),
    fun P hO => jointFaithful_scoped hS P (scopedOfOrigin hS P hO)
      (scopedRealizations_of_joint hS P hO hJoint hMiy hOld) hCW hℓ hM hH hs⟩

/-- **The narrowed table from Carayol's joint leaf** (PROVED from the same leaves). -/
theorem jointAt_prepared_of_joint (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    JointAt (withPartitionCertificate W hS (symbolPrepared P hS)) (evenTypes W.S hS.1)
      (symbolPrepared P hS) :=
  jointAt_prepared hS P _ (preparedScopedRealizations_of_joint hS P hO hJoint hMiy hOld)
    hCW hℓ hM hH hs

end ZInQ.Manuscript.RC.Ms2AppFLocal
