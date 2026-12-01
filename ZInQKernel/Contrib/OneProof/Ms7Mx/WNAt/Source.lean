import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Binder
import ZInQKernel.Contrib.OneProof.Ms7E7.Intrinsic.Point
import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Base

/-!
# Clause (c): the App F source family from Waldspurger's nonvanishing at `E_ℓ`, `σ = −1`

Manuscript `diophantine_zq.tex`, Appendix F (tex 9773–9876), Proposition `ex:app-rough-companion`
(tex 10055–10147) and Appendix E (tex 7792–8134).

The App F source family reads the print `WaldspurgerNonvanishing` only at `E_ℓ`, `σ = −1`, the
support `W.S` and the reference `D₀` of each class (`EvenPlace.evenSource_with_order_of_prints`).
Here the chain, by the proofs of the originals, from clause (c) of `WaldspurgerNonvanishingAt`:

* `evenSource_with_originW` (PROVED): a copy of the (private) step
  `EvenPlace.evenSource_with_origin`, with its proof;
* **`evenSource_with_order_of_printsAt`**, **`sourceFamily_with_order_of_printsAt`**,
  **`exists_family_with_originAt`** (PROVED): as the `EvenPlace` / `AppFRealization` originals;
* **`w2f_sourceJoint_of_jointAt`**, **`f3Target_intrinsicE7At`**, **`f3_intrinsic_atE7At`**
  (PROVED): as `Ms2Final.w2f_sourceJoint_of_joint`, `Ms7E7.f3Target_intrinsicE7`,
  `Ms7E7.f3_intrinsic_atE7`;
* `W2fCoreGW`, `W2fInputsGW` (definitions, data): `Ms6Final.W2fCoreG`, `W2fInputsG` with the field
  `waldNV` the clauses `WaldspurgerNonvanishingAt`; `W2fCoreG.toW` (definition, the clauses from
  the print); **`w2f_sourceJointGW`**, **`w2f_auxEvenGW`**, **`w2f_aux_factorGW`**,
  **`w2f_even_upperGW`** (PROVED) and `W2fCoreGW.toInputsBaseGW` (definition): as the
  `Ms6Final.Guard.Base` originals.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

section Sources

open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.AuxInputs ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.AppE ZInQ.Manuscript.RC.PrintsAnalytic
  ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

/-- **The even source of a reference, keeping the provenance of its phase record** (PROVED; a
copy, with its proof, of the private step `EvenPlace.evenSource_with_origin`). -/
theorem evenSource_with_originW {ℓ : ℕ} {W : WData ℓ} (hS : SupportSpec W)
    {L : CentralNormalization (Ecurve ℓ)} (hL : L.Lstar = W.Lstar)
    (hE : (Ecurve ℓ).IsElliptic) (hW : WaldspurgerCor2)
    (hcont : ∀ h : ℤ, h ≠ 0 → ∃ F, IsLContinuation (Etw ℓ h) F)
    (h9 : EvenLowerBound (Ecurve ℓ) L) {τ : SqClass (conductor W.S)} {D₀ : ℕ}
    (hD₀ : evenFilter W.S τ D₀) (h₀ : W.Lstar (-(D₀ : ℤ)) ≠ 0)
    (P : EvenPhaseData (Ecurve ℓ) L (-1) W.S D₀) (hP : PhaseOrigin P) :
    ∃ Q : EvenSource W L τ, PhaseOrigin Q.phaseData := by
  have hf : ∀ D, evenFilter W.S τ D → D ∈ P.retained := by
    intro D hD
    exact P.filter_mem _ ((s0Filter_iff_type hS.1 hS.2.1 hD₀.2.2.1).2
      ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.trans hD₀.2.2.2.symm⟩)
  have h₀' : L.Lstar ((-1 : ℤ) * (D₀ : ℤ)) ≠ 0 := by simpa [hL] using h₀
  obtain ⟨r, hr, δ, ⟨D, hD, hne, hval⟩, hlower⟩ :=
    P.minimum_on hW hE (Or.inr rfl) h₀' hcont h9 {D | evenFilter W.S τ D}
      (fun D hD => hf D hD) hD₀
  refine ⟨⟨D₀, hD₀, h₀, P, r, ?_, δ, ⟨D, hD, hne, hval⟩, hlower⟩, hP⟩
  intro D hD
  simpa using hr D (hf D hD)

/-- **The fixed negative source, with order** (PROVED; the proof of
`EvenPlace.evenSource_with_order_of_prints`, Waldspurger's input from clause (c)). -/
theorem evenSource_with_order_of_printsAt {ℓ : ℕ} {W : WData ℓ} (hS : SupportSpec W)
    {L : CentralNormalization (Ecurve ℓ)} (hL : L.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hB : PoleS12.BCDTThmA) (hH : HasseConvergence)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt (Ecurve ℓ) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ W.S)
    (h9 : EvenLowerBound (Ecurve ℓ) L) {τ : SqClass (conductor W.S)}
    (hRef : HasReference W τ) : ∃ P : EvenSource W L τ, PhaseOrigin P.phaseData := by
  let _ : (Ecurve ℓ).IsElliptic := PoleRC.curve_isElliptic (by exact_mod_cast hℓ.ne')
  obtain ⟨D₀, hD₀, h₀⟩ := hRef
  have h₀' : L.Lstar ((-1 : ℤ) * (D₀ : ℤ)) ≠ 0 := by simpa [hL] using h₀
  obtain ⟨P, hP⟩ := phaseData_with_order_of_printsAt hW hR HalfIntegral.halfIntegralTwist hB hH
    L (Or.inr rfl) W.S hS.1 hS.2.1 hcond hD₀.1 hD₀.2.1
    ((coprime_conductor hS.1 hS.2.1 _).1 hD₀.2.2.1) h₀' (hWN.source ℓ hℓ W.S D₀)
  exact evenSource_with_originW hS hL inferInstance hW
    (GlueSweep.Even.twistContinuation_of_bcdt hB hH (Ecurve ℓ)) h9 hD₀ h₀ P hP

/-- **The App E witness once per type** (PROVED; the proof of
`EvenPlace.sourceFamily_with_order_of_prints`, Waldspurger's input from clause (c)). -/
theorem sourceFamily_with_order_of_printsAt {ℓ : ℕ} {W : WData ℓ}
    {L : CentralNormalization (Ecurve ℓ)} (hS : SupportSpec W) (hL : L.Lstar = W.Lstar)
    (hℓ : 0 < ℓ) (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hH : HasseConvergence)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt (Ecurve ℓ) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ W.S) (h9 : EvenLowerBound (Ecurve ℓ) L) :
    ∃ P : SourceFamily W L, ∀ τ h, PhaseOrigin (P τ h).phaseData := by
  classical
  have hex (τ : SqClass (conductor W.S)) (h : HasReference W τ) :=
    evenSource_with_order_of_printsAt hS hL hℓ hWN hW hR hB hH hcond h9 h
  exact ⟨fun τ h => (hex τ h).choose, fun τ h => (hex τ h).choose_spec⟩

/-- **Every such family exists from the prints of App E** (PROVED; the proof of
`AppFRealization.exists_family_with_origin`, Waldspurger's input from clause (c)). -/
theorem exists_family_with_originAt {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
    (hS : SupportSpec W) (hL : C.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (hWN : WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hH : PrintsAnalytic.HasseConvergence)
    (hcond : ∀ (N : ℕ) (w : ℤ), PrintsAnalytic.RootNumberAt (Ecurve ℓ) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ W.S) (h9 : EvenLowerBound (Ecurve ℓ) C) :
    ∃ P : SourceFamily W C, ∀ τ h, PhaseOrigin (P τ h).phaseData :=
  sourceFamily_with_order_of_printsAt hS hL hℓ hWN hW hR hB hH hcond h9

end Sources

section Joint

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.AuxInputs
  ZInQ.Manuscript.RC.EvenUpperText ZInQ.Manuscript.RC.PrintsAnalytic ZInQ.Manuscript.RC.Symbols
  ZInQ.Manuscript.RC.EvenJoin ZInQ.Manuscript.RC.EvenBudget ZInQ.Manuscript.RC.EvenUpperCubes
  ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Manuscript.RC.MsSourceTable ZInQ.Manuscript.RC.MsAppFLocal ZInQ.Manuscript.RC.Ms2AppFLocal
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)

/-- **`SourceJoint` from Carayol's joint leaf** (PROVED; the proof of
`Ms2Final.w2f_sourceJoint_of_joint`, Waldspurger's input from clause (c)). -/
theorem w2f_sourceJoint_of_jointAt {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
    (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (hP : Prints) (hM : ModularNewform) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) : SourceJoint W hS := by
  obtain ⟨P, hO⟩ := exists_family_with_originAt hS hCW hℓ hWN hW hR hP.bcdt hH
    (hcond_of_support hS hℓ hM) (evenLowerBound_of_scalar32 hℓ hP hH hs)
  exact sourceJoint_of_scoped hS P _ (scopedRealizations_of_joint hS P hO hJoint hMiy hOld) hCW
    hℓ hM hH hs

end Joint

section F3

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.AuxInputs
open ZInQ.Manuscript.RC.MsSourceTable (sourceTable)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms7E7

attribute [local instance] Nat.fact_prime_two

/-- **(F.3) on the intrinsic filter with the partitionability of the fixed support** (PROVED; the
proof of `Ms7E7.f3Target_intrinsicE7`, Waldspurger's input from clause (c)). -/
theorem f3Target_intrinsicE7At {ℓ : ℕ} {W : WData ℓ} {Su : Finset ℕ}
    (hS : SupportSpec (intrinsicData W Su))
    {C : CentralNormalization (Ecurve ℓ)} (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (P : Prints) (hM : PrintsAnalytic.ModularNewform)
    (hWN : WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (EvenUpperText.N₀ ℓ) C)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
    (hMiy : ZInQ.Manuscript.RC.MsAppFLocal.MiyakeThm4617)
    (hOld : ZInQ.Manuscript.RC.Ms2AppFLocal.CasselmanOldspacePS)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) (I : GenusOddInstance W) :
    F3Target (intrinsicDataE7 W Su hS) := by
  have hJ := w2f_sourceJoint_of_jointAt (C := C) (supportSpec_intrinsicE7 hS) hCW hℓ P hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hWN hW hR hs hJoint hMiy hOld
  obtain ⟨haux, heven⟩ := pre2_auxEven_of_sourceJoint hJ (bridge_intrinsicE7 hS)
  have hL : LstarTarget W.toRCData := lstarTarget_of hℓ hRN (lstarNormalized_of_instance I)
  obtain ⟨A₀, hA⟩ := auxFactor_of_inputs (intrinsicDataE7 W Su hS) (supportSpec_intrinsicE7 hS) haux
  obtain ⟨C₁, h33b⟩ := evenUpper33b_of_RC11Inputs (intrinsicDataE7 W Su hS) P hℓ hL
    (lstarNormalized_of_instance I :) heven
  exact f3Target_of (intrinsicDataE7 W Su hS) P
    ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof hHL hTS hRN hℓ hL
    (supportSpec_intrinsicE7 hS) (preparedSpec_intrinsicE7 hS) hA h33b

end F3

section Point

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7

/-- **(F.3) on the intrinsic filter at one setup** (PROVED; the proof of
`Ms7E7.f3_intrinsic_atE7`, Waldspurger's input from clause (c)). -/
theorem f3_intrinsic_atE7At {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
    {ℓ : ℕ} {h : ℤ} (P' : Prints) (hM' : PrintsAnalytic.ModularNewform)
    (shim' : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car' : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal' : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hWN : WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (EvenUpperText.N₀ ℓ) (C₀ ℓ hadm.1))
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
    (hMiy : ZInQ.Manuscript.RC.MsAppFLocal.MiyakeThm4617)
    (hOld : ZInQ.Manuscript.RC.Ms2AppFLocal.CasselmanOldspacePS)
    (hHL : Nonvanishing.HoffsteinLuo) :
    F3Target (intrinsicDataE7 ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSA s hadm.1)) :=
  f3Target_intrinsicE7At (hSA s hadm.1) (C := C₀ ℓ hadm.1)
    (pinLstarG_Lstar (thetaPt D₀ s.rep) C₀ hadm.1 h).symm hadm.1 P' hM' hWN hW hR hs hJoint hMiy
    hOld hHL (OddStagedLeaf.bfhTwistSign_of_fields P' shim' car' fal')
    (fun _ hA => PrintsAnalytic.exists_rootNumber hM'
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
    (rethetaInstance s.I s.rep)

end Point

section Guard

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC
  ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenUpperText
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.MsSourceTable
open ZInQ.Manuscript.RC.MsAppFLocal ZInQ.Manuscript.RC.Ms2AppFLocal
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform WaldspurgerNonvanishing WaldspurgerCor2)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms6Final

/-- **The core inputs of the joint route at the guarded normalizations, with Waldspurger's input
at the instances read** (definition, data): `Ms6Final.W2fCoreG` with the field `waldNV` the
clauses `WaldspurgerNonvanishingAt`. -/
structure W2fCoreGW (C₀ : CNG) : Type 1 where
  prints : Prints
  modular : ModularNewform
  waldNV : WaldspurgerNonvanishingAt
  waldCor : WaldspurgerCor2
  ramsey : AppE.RamseyAlgebraicModel
  scalar32 : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) (C₀ ℓ hadm.1)
  joint : EvenDensity.BridgeB.CarayolThmAJointDet
  miyake : MiyakeThm4617
  oldspacePS : CasselmanOldspacePS

/-- **The joint-route inputs with the partition bridge, over the guarded data** (definition,
data): `Ms6Final.W2fInputsG` over `W2fCoreGW`. -/
structure W2fInputsGW (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ) : Type 1
    extends W2fCoreGW C₀ where
  partition : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (h : ℤ), IsGenusPartner ℓ h →
    pre2Gap_partition ((dataMG D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecG D₀ C₀ T hadm.1 h)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}

/-- **The old core gives the new one** (definition): `waldNV` through
`WaldspurgerNonvanishingAt.of_full`, every other field copied. -/
def _root_.ZInQ.Contrib.OneProof.Ms6Final.W2fCoreG.toW (I : W2fCoreG C₀) : W2fCoreGW C₀ where
  prints := I.prints
  modular := I.modular
  waldNV := WaldspurgerNonvanishingAt.of_full I.waldNV
  waldCor := I.waldCor
  ramsey := I.ramsey
  scalar32 := I.scalar32
  joint := I.joint
  miyake := I.miyake
  oldspacePS := I.oldspacePS

/-- **Over `pre2BaseG` the bridge is PROVED** (definition; as `Ms6Final.W2fCoreG.toInputsBaseG`). -/
def W2fCoreGW.toInputsBaseGW (I : W2fCoreGW C₀) : W2fInputsGW (pre2BaseG D₀ C₀ T) C₀ T :=
  { I with partition := fun _ hadm h _ => pre2Gap_partition_baseG D₀ C₀ T hadm.1 h }

/-- **`SourceJoint` at the guarded canonical pre datum** (PROVED; the proof of
`Ms6Final.w2f_sourceJointG`, Waldspurger's input from clause (c)). -/
theorem w2f_sourceJointGW (I : W2fCoreGW C₀) {ℓ : ℕ} (hadm : Adm ℓ) (h : ℤ) :
    SourceJoint ((dataMG D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecG D₀ C₀ T hadm.1 h) :=
  w2f_sourceJoint_of_jointAt (C := C₀ ℓ hadm.1) (pre2_supportSpecG D₀ C₀ T hadm.1 h)
    (pinLstarG_Lstar D₀ C₀ hadm.1 h).symm hadm.1 I.prints
    I.modular ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved I.waldNV I.waldCor I.ramsey
    (I.scalar32 ℓ hadm) I.joint I.miyake I.oldspacePS

/-- **Both leaves at the guarded canonical pre datum** (PROVED; the proof of
`Ms6Final.w2f_auxEvenG`). -/
theorem w2f_auxEvenGW (I : W2fInputsGW D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataMG D₀ C₀ T ℓ h).withHstar h) ∧
        EvenUpperRC11Inputs ((dataMG D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm _ h hG => pre2_auxEven_of_sourceJoint (w2f_sourceJointGW I.toW2fCoreGW hadm h)
    (I.partition ℓ hadm h hG)

/-- **The field `aux_factor`** (PROVED; as `Ms6Final.w2f_aux_factorG`). -/
theorem w2f_aux_factorGW (I : W2fInputsGW D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataMG D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (w2f_auxEvenGW I ℓ hadm hSel h hG).1

/-- **The field `even_upper`** (PROVED; as `Ms6Final.w2f_even_upperG`). -/
theorem w2f_even_upperGW (I : W2fInputsGW D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      EvenUpperRC11Inputs ((dataMG D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (w2f_auxEvenGW I ℓ hadm hSel h hG).2

end Guard

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
