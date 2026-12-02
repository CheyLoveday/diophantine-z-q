import ZInQKernel.Contrib.OneProof.Ms7E7.FinalS
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageAtForm

/-!
# The stage forms of the row

The two clauses of the odd stage form, `FormClause` and `UnaryClause`, give `OddStageForm`
(`oddStageForm_of_clauses`). For a faithful theta-side input, the actual stage at every index has
Schwartz weights, so `stageAt_form` gives the form clause at any type data whose good primes are
good for the stage (`formClause_of_faithful`). At the row's type data this holds at every stage
(`w4o_hgood_of`), so the `stageForm` field of the odd App F leaves follows from the unary clause
(`stageForm_of_unary`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E7

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound (neZero_newformLevel neZero_level isElliptic_EcurveZ)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3HalfWeight (OddStageForm Wt32 HasQSeries)
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOdd)
open ZInQ.Manuscript.RC.Ms2Constituents.OddPkg (aQ ηQ unaryC)

section Clauses

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
  (T : ZInQ.Contrib.CloudB3RC53.CoefficientDictionary.TypeData L ε)
  {F : IntermediateField ℚ ℂ} [NumberField F] {V : EvenPlace.Place F}
  {N₀ M₀ : ℕ} {hN₀ : 0 < N₀} {m₀ : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N₀ M₀ hN₀ m₀)

/-- The first clause of the odd stage form: a form of weight `3/2` with the stage series, bad
level primes, and character `±η` at good primes. -/
def FormClause : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ (4 * N)) (g : Wt32 N ψ),
    HasQSeries g.toFun (fun n => (aQ st n : ℂ)) ∧ (∀ q, q.Prime → q ∣ 4 * N → ¬ T.Good q) ∧
    ∀ r, T.Good r → ψ (r : ZMod (4 * N)) = (ηQ st r : ℂ) ∨ ψ (r : ZMod (4 * N)) = -(ηQ st r : ℂ)

/-- The second clause of the odd stage form: the unary coefficients are an odd character. -/
def UnaryClause : Prop :=
  ∃ (M : ℕ) (_ : NeZero M) (ψ₁ : DirichletCharacter ℂ M), ψ₁.Odd ∧
    (∀ q, q.Prime → q ∣ M → ¬ T.Good q) ∧
    (∀ k, k ≠ 0 → unaryC st 1 (k ^ 2) = ψ₁ (k : ZMod M) * k) ∧
    ∀ r, T.Good r → ψ₁ (r : ZMod M) =
      (ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (Ms3HalfWeight.stParity st : ℕ)

/-- **The odd stage form from its two clauses.** -/
theorem oddStageForm_of_clauses (hf : FormClause T st) (hu : UnaryClause T st) :
    OddStageForm T st :=
  ⟨hf, hu⟩

end Clauses

section Faithful

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L' : ℕ} {s : StageKummer.Setup I L'}
  [NeZero (newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ).baseChange ℚ).IsElliptic]

/-- **The form clause at every actual stage of a faithful input**, for type data whose good primes
are good for the stage. -/
theorem formClause_of_faithful (Φ : ThetaBound.ThetaSideFaithful I s) (θ : ℕ)
    {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
    (T : ZInQ.Contrib.CloudB3RC53.CoefficientDictionary.TypeData L ε)
    (hT : ∀ p, T.Good p → p.Prime ∧ p ∉ (Φ.stage θ).weights.support) :
    FormClause (V := faithfulPlace Φ) T (Φ.stage θ) := by
  have _ : Fact (Φ.stage θ).ell.Prime := (Φ.stage θ).prime
  set H := Φ.H θ
  set C := ThetaClose.levelRoots Φ.hN H Φ.F.signs
  have hne := ThetaClose.exceptionalProduct_ne_zero Φ.hN H
  have hgood : ∀ r, T.Good r → r.Prime ∧ ¬ r ∣ 2 * Φ.m * StageKummer.level ℓ * (Φ.stage θ).ell := by
    intro r hr
    obtain ⟨hrp, hrs⟩ := hT r hr
    refine ⟨hrp, fun hd => hrs ?_⟩
    change r ∈ (ThetaJoin.phaseFor C hne).support
    exact ((ThetaJoin.phaseFor C hne).mem_support ⟨r, hrp⟩).2
      ((ThetaJoin.mem_exceptionalPlaces _ _ _ hne _).2 hd)
  exact Ms3HalfWeight.Ternary.stageAt_form (Φ.stage θ)
    ((Ms2Constituents.Global.QbarC.val.toRingHom).comp
      (Ms2Constituents.OddPkg.qS (faithfulPlace Φ))) T.Good C Φ.m hne
    (ThetaJoin.levelNormCharacter (Φ.stage θ).mod_four Φ.hN C hne)
    (ThetaJoin.levelNormCovariance (Φ.stage θ).mod_four Φ.hN C hne
      (ThetaClose.discriminantDisjoint H))
    (fun _ _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) hgood

end Faithful

section Row

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}

/-- **The `stageForm` field of the odd App F leaves from the unary clause.** -/
theorem stageForm_of_unary {hK : KSpec (kSelectionG C₀ T)}
    {s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)} {hadm : Adm ℓ}
    {hSel : SelmerCorankOne (Ecurve ℓ)} {X : Odd2Leaves P hM hadm.1 s}
    {hB : supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B} {δ : ℤ}
    {hodd : ¬ ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)}
    (hunary : ∀ᶠ θ in (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
      let _ := neZero_newformLevel P hadm.1
      let _ := neZero_level P hadm.1
      let _ := isElliptic_EcurveZ hadm.1
      UnaryClause (V := faithfulPlace (odd2_faithful X))
        ((canonCoordInputsK (pinLstarG (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
          (oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X))
          (odd2_odd_BP P hM shim car fal s hadm hSel X hB)).labelData.T₁ θ)
        (odd2_stage X θ)) :
    ∀ᶠ θ in (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
      let _ := neZero_newformLevel P hadm.1
      let _ := neZero_level P hadm.1
      let _ := isElliptic_EcurveZ hadm.1
      OddStageForm (V := faithfulPlace (odd2_faithful X))
        ((canonCoordInputsK (pinLstarG (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
          (oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X))
          (odd2_odd_BP P hM shim car fal s hadm hSel X hB)).labelData.T₁ θ)
        (odd2_stage X θ) :=
  hunary.mono fun θ hu => by
    let _ := neZero_newformLevel P hadm.1
    let _ := neZero_level P hadm.1
    let _ := isElliptic_EcurveZ hadm.1
    exact oddStageForm_of_clauses _ _
      (formClause_of_faithful (odd2_faithful X) θ _
        (fun p hp => w4o_hgood_of (odd2_faithful X) _ θ (w4o_unit_dvd_of (odd2_faithful X) _ rfl)
          rfl p hp)) hu

/-- **The odd App F leaves with the unary clause in place of the stage forms** (definition,
data): the row references at the extra indices and, eventually on the ultrafilter, the unary
clause of the odd stage form. -/
structure Ms3OddAppFLeavesE7U (hK : KSpec (kSelectionG C₀ T))
    (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome) :
    Type 1 where
  /-- the extended row references at the extra indices -/
  refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
    (extraRows_hSunitP s hadm X) selOdd
  /-- the unary clause of the odd stage form, eventually on the ultrafilter -/
  stageUnary : ∀ᶠ θ in (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages :
      Filter ℕ),
    let _ := neZero_newformLevel P hadm.1
    let _ := neZero_level P hadm.1
    let _ := isElliptic_EcurveZ hadm.1
    UnaryClause (V := faithfulPlace (odd2_faithful X))
      ((canonCoordInputsK (pinLstarG (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X))
        (odd2_odd_BP P hM shim car fal s hadm hSel X hB)).labelData.T₁ θ)
      (odd2_stage X θ)

/-- **The odd App F leaves from the unary clause** (definition): the row references copied, the
stage forms by `stageForm_of_unary`. -/
def Ms3OddAppFLeavesE7U.toE7 {hK : KSpec (kSelectionG C₀ T)}
    {s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)} {hadm : Adm ℓ}
    {hSel : SelmerCorankOne (Ecurve ℓ)} {X : Odd2Leaves P hM hadm.1 s}
    {hB : supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B} {δ : ℤ}
    {hodd : ¬ ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)}
    {selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome}
    (U : Ms3OddAppFLeavesE7U (shim := shim) (car := car) (fal := fal) hK s hadm hSel X hB hodd
      hℓ c selOdd) :
    Ms3OddAppFLeavesE7 (shim := shim) (car := car) (fal := fal) hK s hadm hSel X hB hodd hℓ c
      selOdd where
  refsOdd := U.refsOdd
  stageForm := stageForm_of_unary (hB := hB) U.stageUnary

end Row

end ZInQ.Contrib.OneProof.Ms7E7
