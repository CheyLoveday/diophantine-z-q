import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_WNAt_Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Even_EvenPhase
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7Mx_WNAt_Binder
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7E7_Intrinsic_Point
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_WNAt_Source` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

section Sources

open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.AuxInputs ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.AppE ZInQ.Manuscript.RC.PrintsAnalytic
  ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
/-- **The even source of a reference, keeping the provenance of its phase record** (PROVED; a
copy, with its proof, of the private step `EvenPlace.evenSource_with_origin`). -/
theorem evenSource_with_originWNBNC {ℓ : ℕ} {W : WData ℓ} (hS : SupportSpec W)
    {L : CentralNormalizationNC (Ecurve ℓ)} (hL : L.Lstar = W.Lstar)
    (hE : (Ecurve ℓ).IsElliptic) (hW : WaldspurgerCor2)
    (hcont : ∀ h : ℤ, h ≠ 0 → Odd h → ∃ F, IsLContinuation (Etw ℓ h) F)
    (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel (Ecurve ℓ)) (h9 : EvenLowerBoundNC (Ecurve ℓ) L) {τ : SqClass (conductor W.S)} {D₀ : ℕ}
    (hD₀ : evenFilter W.S τ D₀) (h₀ : W.Lstar (-(D₀ : ℤ)) ≠ 0)
    (P : EvenPhaseDataNC (Ecurve ℓ) L (-1) W.S D₀) (hP : PhaseOriginNC P) :
    ∃ Q : EvenSourceNC W L τ, PhaseOriginNC Q.phaseData := by
  have hf : ∀ D, evenFilter W.S τ D → D ∈ P.retained := by
    intro D hD
    exact P.filter_mem _ ((s0Filter_iff_type hS.1 hS.2.1 hD₀.2.2.1).2
      ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.trans hD₀.2.2.2.symm⟩)
  have h₀' : L.Lstar ((-1 : ℤ) * (D₀ : ℤ)) ≠ 0 := by simpa [hL] using h₀
  obtain ⟨r, hr, δ, ⟨D, hD, hne, hval⟩, hlower⟩ :=
    P.minimum_onNB hW hE (Or.inr rfl) h₀' hcont hTM h9 {D | evenFilter W.S τ D}
      (fun D hD => hf D hD) hD₀
  refine ⟨⟨D₀, hD₀, h₀, P, r, ?_, δ, ⟨D, hD, hne, hval⟩, hlower⟩, hP⟩
  intro D hD
  simpa using hr D (hf D hD)

/-- **The fixed negative source, with order** (PROVED; the proof of
`EvenPlace.evenSource_with_order_of_prints`, Waldspurger's input from clause (c)). -/
theorem evenSource_with_order_of_printsAtNBNC {ℓ : ℕ} {W : WData ℓ} (hS : SupportSpec W)
    {L : CentralNormalizationNC (Ecurve ℓ)} (hL : L.Lstar = W.Lstar) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hH : HasseConvergence)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt (Ecurve ℓ) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ W.S)
    (h9 : EvenLowerBoundNC (Ecurve ℓ) L) {τ : SqClass (conductor W.S)}
    (hRef : HasReference W τ) : ∃ P : EvenSourceNC W L τ, PhaseOriginNC P.phaseData := by
  let _ : (Ecurve ℓ).IsElliptic := PoleRC.curve_isElliptic (by exact_mod_cast hℓ.1.ne')
  obtain ⟨D₀, hD₀, h₀⟩ := hRef
  have h₀' : L.Lstar ((-1 : ℤ) * (D₀ : ℤ)) ≠ 0 := by simpa [hL] using h₀
  obtain ⟨P, hP⟩ := phaseData_with_order_of_printsAtNBNC hW hR HalfIntegral.halfIntegralTwist hH
    (hB.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ))
    (ZInQ.Manuscript.RC.BirchManin.twistOddModel_ecurve (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) L (Or.inr rfl) W.S hS.1 hS.2.1
    hcond hD₀.1 hD₀.2.1
    ((coprime_conductor hS.1 hS.2.1 _).1 hD₀.2.2.1) h₀' (hWN.source ℓ hℓ.1 W.S D₀)
  exact evenSource_with_originWNBNC hS hL inferInstance hW
    (GlueSweep.Even.twistContinuation_of_bcdtNB hH (Ecurve ℓ)
      (hB.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)))
    (ZInQ.Manuscript.RC.BirchManin.twistOddModel_ecurve (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) h9 hD₀ h₀ P hP

/-- **The App E witness once per type** (PROVED; the proof of
`EvenPlace.sourceFamily_with_order_of_prints`, Waldspurger's input from clause (c)). -/
theorem sourceFamily_with_order_of_printsAtNBNC {ℓ : ℕ} {W : WData ℓ}
    {L : CentralNormalizationNC (Ecurve ℓ)} (hS : SupportSpec W) (hL : L.Lstar = W.Lstar)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hH : HasseConvergence)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt (Ecurve ℓ) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ W.S) (h9 : EvenLowerBoundNC (Ecurve ℓ) L) :
    ∃ P : SourceFamilyNC W L, ∀ τ h, PhaseOriginNC (P τ h).phaseData := by
  classical
  have hex (τ : SqClass (conductor W.S)) (h : HasReference W τ) :=
    evenSource_with_order_of_printsAtNBNC hS hL hℓ hWN hW hR hB hH hcond h9 h
  exact ⟨fun τ h => (hex τ h).choose, fun τ h => (hex τ h).choose_spec⟩

/-- **Every such family exists from the prints of App E** (PROVED; the proof of
`AppFRealization.exists_family_with_origin`, Waldspurger's input from clause (c)). -/
theorem exists_family_with_originAtNBNC {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalizationNC (Ecurve ℓ)}
    (hS : SupportSpec W) (hL : C.Lstar = W.Lstar) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hWN : WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hH : PrintsAnalytic.HasseConvergence)
    (hcond : ∀ (N : ℕ) (w : ℤ), PrintsAnalytic.RootNumberAt (Ecurve ℓ) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ W.S) (h9 : EvenLowerBoundNC (Ecurve ℓ) C) :
    ∃ P : SourceFamilyNC W C, ∀ τ h, PhaseOriginNC (P τ h).phaseData :=
  sourceFamily_with_order_of_printsAtNBNC hS hL hℓ hWN hW hR hB hH hcond h9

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
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC EvenLowerBoundNC)
/-- **`SourceJointNC` from Carayol's joint leaf** (PROVED; the proof of
`Ms2Final.w2f_sourceJoint_of_joint`, Waldspurger's input from clause (c)). -/
theorem w2f_sourceJoint_of_jointAtNBNC {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalizationNC (Ecurve ℓ)}
    (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hP : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32NC (Ecurve ℓ) (N₀ ℓ) C)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) : SourceJointNC W hS := by
  obtain ⟨P, hO⟩ := exists_family_with_originAtNBNC hS hCW hℓ hWN hW hR hP.oddModular hH
    (hcond_of_supportNB hS hℓ hM) (evenLowerBound_of_scalar32NBNC hℓ hP hH hs)
  exact sourceJoint_of_scopedNBNC hS P _ (scopedRealizations_of_jointNC hS P hO hJoint hMiy hOld) hCW
    hℓ hM hH hs

end Joint

section F3

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.AuxInputs
open ZInQ.Manuscript.RC.MsSourceTable (sourceTable)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms7E7
attribute [local instance] Nat.fact_prime_two
/-- **(F.3) on the intrinsic filter with the partitionability of the fixed support** (PROVED; the
proof of `Ms7E7.f3Target_intrinsicE7`, Waldspurger's input from clause (c)). -/
theorem f3Target_intrinsicE7AtNBNC {ℓ : ℕ} {W : WData ℓ} {Su : Finset ℕ}
    (hS : SupportSpec (intrinsicData W Su))
    {C : CentralNormalizationNC (Ecurve ℓ)} (hCW : C.Lstar = W.Lstar) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hWN : WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32NC (Ecurve ℓ) (EvenUpperText.N₀ ℓ) C)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
    (hMiy : ZInQ.Manuscript.RC.MsAppFLocal.MiyakeThm4617)
    (hOld : ZInQ.Manuscript.RC.Ms2AppFLocal.CasselmanOldspacePS)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hRN : Nonvanishing.FromRC8.RootNumberExistsM) (I : GenusOddInstanceNC W) :
    F3Target (intrinsicDataE7 W Su hS) := by
  have hJ := w2f_sourceJoint_of_jointAtNBNC (C := C) (supportSpec_intrinsicE7 hS) hCW hℓ P hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hWN hW hR hs hJoint hMiy hOld
  obtain ⟨haux, heven⟩ := pre2_auxEven_of_sourceJointNC hJ (bridge_intrinsicE7 hS)
  have hL : LstarTargetOdd W.toRCData :=
    lstarTarget_ofNBNC hℓ hRN (lstarNormalized_of_instanceNC I) P.oddModular
  obtain ⟨A₀, hA⟩ := auxFactor_of_inputs (intrinsicDataE7 W Su hS) (supportSpec_intrinsicE7 hS) haux
  obtain ⟨C₁, h33b⟩ := evenUpper33b_of_RC11InputsNBNC (intrinsicDataE7 W Su hS) P hℓ hL
    (lstarNormalized_of_instanceNC I :) heven
  exact f3Target_ofNB (intrinsicDataE7 W Su hS) P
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
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7
/-- **(F.3) on the intrinsic filter at one setup** (PROVED; the proof of
`Ms7E7.f3_intrinsic_atE7`, Waldspurger's input from clause (c)). -/
theorem f3_intrinsic_atE7AtNBNC {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNGNC} {T : ℕ → ℤ → Finset ℕ}
    {ℓ : ℕ} {h : ℤ} (P' : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM' : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (shim' : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car' : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal' : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hWN : WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32NC (Ecurve ℓ) (EvenUpperText.N₀ ℓ) (C₀ ℓ hadm.1))
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
    (hMiy : ZInQ.Manuscript.RC.MsAppFLocal.MiyakeThm4617)
    (hOld : ZInQ.Manuscript.RC.Ms2AppFLocal.CasselmanOldspacePS)
    (hHL : Nonvanishing.HoffsteinLuo) :
    F3Target (intrinsicDataE7 ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSANC s hadm.1)) :=
  f3Target_intrinsicE7AtNBNC (hSANC s hadm.1) (C := C₀ ℓ hadm.1)
    (pinLstarG_LstarNC (thetaPt D₀ s.rep) C₀ hadm.1 h).symm hadm P' hM' hWN hW hR hs hJoint hMiy
    hOld hHL (OddStagedLeaf.bfhTwistSign_of_fieldsNB P' shim' car' fal')
    (fun _ hA hMA => PrintsAnalytic.exists_rootNumberNB hM'
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA hMA)
    (rethetaInstanceNC s.I s.rep)

end Point

section Guard

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC
  ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenUpperText
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.MsSourceTable
open ZInQ.Manuscript.RC.MsAppFLocal ZInQ.Manuscript.RC.Ms2AppFLocal
open ZInQ.Manuscript.RC.PrintsAnalytic (WaldspurgerNonvanishing WaldspurgerCor2)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms6Final
/-- **The core inputs of the joint route at the guarded normalizations, with Waldspurger's input
at the instances read** (definition, data): `Ms6Final.W2fCoreG` with the field `waldNV` the
clauses `WaldspurgerNonvanishingAt`. -/
structure W2fCoreGWNBNC (C₀ : CNGNC) : Type 1 where
  prints : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB
  modular : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd
  waldNV : WaldspurgerNonvanishingAt
  waldCor : WaldspurgerCor2
  ramsey : AppE.RamseyAlgebraicModel
  scalar32 : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, Even.EvenScalar32NC (Ecurve ℓ) (N₀ ℓ) (C₀ ℓ hadm.1)
  joint : EvenDensity.BridgeB.CarayolThmAJointDet
  miyake : MiyakeThm4617
  oldspacePS : CasselmanOldspacePS

/-- **The joint-route inputs with the partition bridge, over the guarded data** (definition,
data): `Ms6Final.W2fInputsG` over `W2fCoreGWNBNC`. -/
structure W2fInputsGWNBNC (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ) : Type 1
    extends W2fCoreGWNBNC C₀ where
  partition : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (h : ℤ), IsGenusPartner ℓ h →
    pre2Gap_partition ((dataMGNC D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecGNC D₀ C₀ T hadm.1 h)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNGNC} {T : ℕ → ℤ → Finset ℕ}
/-- **`SourceJointNC` at the guarded canonical pre datum** (PROVED; the proof of
`Ms6Final.w2f_sourceJointG`, Waldspurger's input from clause (c)). -/
theorem w2f_sourceJointGWNBNC (I : W2fCoreGWNBNC C₀) {ℓ : ℕ} (hadm : Adm ℓ) (h : ℤ) :
    SourceJointNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecGNC D₀ C₀ T hadm.1 h) :=
  w2f_sourceJoint_of_jointAtNBNC (C := C₀ ℓ hadm.1) (pre2_supportSpecGNC D₀ C₀ T hadm.1 h)
    (pinLstarG_LstarNC D₀ C₀ hadm.1 h).symm hadm I.prints
    I.modular ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved I.waldNV I.waldCor I.ramsey
    (I.scalar32 ℓ hadm) I.joint I.miyake I.oldspacePS

/-- **Both leaves at the guarded canonical pre datum** (PROVED; the proof of
`Ms6Final.w2f_auxEvenG`). -/
theorem w2f_auxEvenGWNBNC (I : W2fInputsGWNBNC D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataMGNC D₀ C₀ T ℓ h).withHstar h) ∧
        EvenUpperRC11InputsNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm _ h hG => pre2_auxEven_of_sourceJointNC (w2f_sourceJointGWNBNC I.toW2fCoreGWNBNC hadm h)
    (I.partition ℓ hadm h hG)

/-- **The field `aux_factor`** (PROVED; as `Ms6Final.w2f_aux_factorG`). -/
theorem w2f_aux_factorGWNBNC (I : W2fInputsGWNBNC D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataMGNC D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (w2f_auxEvenGWNBNC I ℓ hadm hSel h hG).1

/-- **The field `even_upper`** (PROVED; as `Ms6Final.w2f_even_upperG`). -/
theorem w2f_even_upperGWNBNC (I : W2fInputsGWNBNC D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      EvenUpperRC11InputsNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (w2f_auxEvenGWNBNC I ℓ hadm hSel h hG).2

end Guard

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
