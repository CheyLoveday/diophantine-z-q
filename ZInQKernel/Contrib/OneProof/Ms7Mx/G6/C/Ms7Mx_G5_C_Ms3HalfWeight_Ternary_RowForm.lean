import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3HalfWeight_Ternary_RowForm
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7E7_FinalS
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3HalfWeight_Ternary_RowForm

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3HalfWeight_Ternary_RowForm` (generated): its declarations over the central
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
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound (neZero_newformLevelNB neZero_levelNB isElliptic_EcurveZ)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3HalfWeight (OddStageForm Wt32 HasQSeries)
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOddNC)
open ZInQ.Manuscript.RC.Ms2Constituents.OddPkg (aQ ηQ unaryC)
section Row

variable {P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNGNC}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
/-- **The `stageForm` field of the odd App F leaves from the unary clause.** -/
theorem stageForm_of_unaryNBNC {hK : KSpecNB (kSelectionGNC C₀ T)}
    {s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)} {hadm : Adm ℓ}
    {hSel : SelmerCorankOne (Ecurve ℓ)} {X : Odd2LeavesNBNC P hM hadm s}
    {hB : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B} {δ : ℤ}
    {hodd : ¬ ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)}
    (hunary : ∀ᶠ θ in (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
      let _ := neZero_newformLevelNB P hadm
      let _ := neZero_levelNB P hadm
      let _ := isElliptic_EcurveZ hadm.1
      UnaryClause (V := faithfulPlaceNC (odd2_faithfulNBNC X))
        ((canonCoordInputsKNBNC (pinLstarGNC (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
          (oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X))
          (odd2_odd_BPNBNC P hM shim car fal s hadm hSel X hB)).labelData.T₁ θ)
        (odd2_stageNBNC X θ)) :
    ∀ᶠ θ in (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
      let _ := neZero_newformLevelNB P hadm
      let _ := neZero_levelNB P hadm
      let _ := isElliptic_EcurveZ hadm.1
      OddStageForm (V := faithfulPlaceNC (odd2_faithfulNBNC X))
        ((canonCoordInputsKNBNC (pinLstarGNC (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
          (oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X))
          (odd2_odd_BPNBNC P hM shim car fal s hadm hSel X hB)).labelData.T₁ θ)
        (odd2_stageNBNC X θ) :=
  hunary.mono fun θ hu => by
    let _ := neZero_newformLevelNB P hadm
    let _ := neZero_levelNB P hadm
    let _ := isElliptic_EcurveZ hadm.1
    exact oddStageForm_of_clauses _ _
      (formClause_of_faithfulNC (odd2_faithfulNBNC X) θ _
        (fun p hp => w4o_hgood_ofNC (odd2_faithfulNBNC X) _ θ (w4o_unit_dvd_ofNC (odd2_faithfulNBNC X) _ rfl)
          rfl p hp)) hu

end Row

end ZInQ.Contrib.OneProof.Ms7E7
