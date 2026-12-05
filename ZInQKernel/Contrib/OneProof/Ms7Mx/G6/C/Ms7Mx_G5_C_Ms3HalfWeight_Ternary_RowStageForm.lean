import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3HalfWeight_Ternary_RowStageForm
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms3HalfWeight_Ternary_RowForm
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3HalfWeight_OddStageUnary

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3HalfWeight_Ternary_RowStageForm` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms7E7

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound (neZero_newformLevelNB neZero_levelNB isElliptic_EcurveZ)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3HalfWeight (OddStageForm)
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOddNC)
variable {P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNGNC}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
/-- **The `stageForm` field of the odd App F leaves holds.** -/
theorem stageForm_holdsNBNC {hK : KSpecNB (kSelectionGNC C₀ T)}
    {s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)} {hadm : Adm ℓ}
    {hSel : SelmerCorankOne (Ecurve ℓ)} {X : Odd2LeavesNBNC P hM hadm s}
    {hB : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B} {δ : ℤ}
    {hodd : ¬ ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)} :
    ∀ᶠ θ in (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
      let _ := neZero_newformLevelNB P hadm
      let _ := neZero_levelNB P hadm
      let _ := isElliptic_EcurveZ hadm.1
      OddStageForm (V := faithfulPlaceNC (odd2_faithfulNBNC X))
        ((canonCoordInputsKNBNC (pinLstarGNC (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
          (oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X))
          (odd2_odd_BPNBNC P hM shim car fal s hadm hSel X hB)).labelData.T₁ θ)
        (odd2_stageNBNC X θ) :=
  stageForm_of_unaryNBNC (hB := hB) (Filter.Eventually.of_forall fun θ => by
    let _ := neZero_newformLevelNB P hadm
    let _ := neZero_levelNB P hadm
    let _ := isElliptic_EcurveZ hadm.1
    have _ : Fact (s.s.q.stage θ).p.Prime := (odd2_stageNBNC X θ).prime
    exact Ms3HalfWeight.oddStageForm_unary_faithfulNC (odd2_faithfulNBNC X) θ _
      (w4o_unit_dvd_ofNC (odd2_faithfulNBNC X) _ rfl) rfl)

/-- **The odd App F leaves without the stage forms** (definition, data): the row references at
the extra indices. -/
structure Ms3OddAppFLeavesE7RNBNC (hK : KSpecNB (kSelectionGNC C₀ T))
    (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s)
    (hB : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome) :
    Type 1 where
  /-- the extended row references at the extra indices -/
  refsOdd : @RefsOddNC ℓ _ _ _ _ (neZero_newformLevelNB P hadm) (neZero_levelNB P hadm)
    (isElliptic_EcurveZ hadm.1) (odd2_faithfulNBNC X) (avoidSet ℓ h)
    (extraRows_hSunitPNBNC s hadm X) selOdd

/-- **The odd App F leaves from the row references** (definition): the stage forms by
`stageForm_holdsNBNC`. -/
def Ms3OddAppFLeavesE7RNBNC.toE7 {hK : KSpecNB (kSelectionGNC C₀ T)}
    {s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)} {hadm : Adm ℓ}
    {hSel : SelmerCorankOne (Ecurve ℓ)} {X : Odd2LeavesNBNC P hM hadm s}
    {hB : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B} {δ : ℤ}
    {hodd : ¬ ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)}
    {selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome}
    (R : Ms3OddAppFLeavesE7RNBNC hK s hadm hSel X hB hodd hℓ c selOdd) :
    Ms3OddAppFLeavesE7NBNC (shim := shim) (car := car) (fal := fal) hK s hadm hSel X hB hodd hℓ c
      selOdd where
  refsOdd := R.refsOdd
  stageForm := stageForm_holdsNBNC (hB := hB)

end ZInQ.Contrib.OneProof.Ms7E7
