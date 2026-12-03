import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E7_FinalS
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E7_FinalS
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7E7_Intrinsic_Point

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E7_FinalS` (generated): its declarations over the central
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

open scoped WeierstrassCurve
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
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevelNB neZero_levelNB isElliptic_EcurveZ)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Calibration (KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta OddStageForm)
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOddNC SievedConstituentInputs)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
section OddLeaves

variable {P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNGNC}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
/-- **The odd App F leaves at one setup with the stage forms** (definition, data): the row
references at the extra indices (as `Ms3OddAppFLeavesBPNBNC.refsOdd`) and, eventually on the
ultrafilter, the manuscript's statement that the actual stage form is a form of weight `3/2`
with odd unary character (`Ms3HalfWeight.OddStageForm`, tex 8930–9010, 9450–9480,
9618–9622), at the type data of the canonical label data. -/
structure Ms3OddAppFLeavesE7NBNC (hK : KSpecNB (kSelectionGNC C₀ T))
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
  /-- MANUSCRIPT (tex 8930–9010, 9450–9480, 9618–9622): the actual stage form is a form of
  weight `3/2` and its unary coefficient function is an odd Dirichlet character -/
  stageForm : ∀ᶠ θ in (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
    let _ := neZero_newformLevelNB P hadm
    let _ := neZero_levelNB P hadm
    let _ := isElliptic_EcurveZ hadm.1
    OddStageForm (V := faithfulPlaceNC (odd2_faithfulNBNC X))
      ((canonCoordInputsKNBNC (pinLstarGNC (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X))
        (odd2_odd_BPNBNC P hM shim car fal s hadm hSel X hB)).labelData.T₁ θ)
      (odd2_stageNBNC X θ)

/-- **The MS6 odd App F leaves from the stage forms** (definition; the adapter producing the MS6
input `Ms3OddAppFLeavesBPNBNC`, in particular its field `hdata`): at every stage where the stage form
holds, the constituent inputs of the sieved lift are `sievedConstituentInputs_of_stageForm` at
the coefficient field `Ms3AddrEven.coeffRealization`, with the unit support in the type modulus
(`LabelData.T₁_m`) and the good primes of the type data good for the actual stage
(`w4o_hgood_ofNC`). -/
def Ms3OddAppFLeavesE7NBNC.toBP {hK : KSpecNB (kSelectionGNC C₀ T)}
    {s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)} {hadm : Adm ℓ}
    {hSel : SelmerCorankOne (Ecurve ℓ)} {X : Odd2LeavesNBNC P hM hadm s}
    {hB : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B} {δ : ℤ}
    {hodd : ¬ ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)}
    {selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome}
    (O : Ms3OddAppFLeavesE7NBNC (shim := shim) (car := car) (fal := fal) hK s hadm hSel X hB hodd hℓ
      c selOdd)
    (mgl : ModularGaloisLeaves) (hθ : ThetaMultiplierLaw) (hUn : ShimuraUnaryTheta) :
    Ms3OddAppFLeavesBPNBNC (shim := shim) (car := car) (fal := fal) hK s hadm hSel X hB hodd hℓ c
      selOdd where
  refsOdd := O.refsOdd
  hdata := fun Wc => O.stageForm.mono fun θ hst => by
    let _ := neZero_newformLevelNB P hadm
    let _ := neZero_levelNB P hadm
    let _ := isElliptic_EcurveZ hadm.1
    exact ⟨sievedConstituentInputs_of_stageForm (V := faithfulPlaceNC (odd2_faithfulNBNC X)) mgl
      (Ms3AddrEven.coeffRealization _) hθ hUn hst
      (fun q hq => by
        rw [AddressGenuine.LabelData.T₁_m]
        exact dvd_mul_of_dvd_left (AddressLeaf.dvd_modOf_of_mem hq) _)
      (fun r hr => (MsOddModel.actualS_good _ _ r).mpr
        (w4o_hgood_ofNC (odd2_faithfulNBNC X) _ θ (w4o_unit_dvd_ofNC (odd2_faithfulNBNC X) _ rfl) rfl r
          hr))⟩

end OddLeaves

end ZInQ.Contrib.OneProof.Ms7E7
