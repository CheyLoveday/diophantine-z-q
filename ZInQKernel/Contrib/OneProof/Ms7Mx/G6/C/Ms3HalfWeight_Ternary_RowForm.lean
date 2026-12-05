import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.RowForm
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E7_FinalS

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.RowForm` (generated): its declarations over the central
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
open ZInQ.Manuscript.RC.ThetaBound (neZero_newformLevel neZero_level isElliptic_EcurveZ)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3HalfWeight (OddStageForm Wt32 HasQSeries)
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOddNC)
open ZInQ.Manuscript.RC.Ms2Constituents.OddPkg (aQ ηQ unaryC)

section Faithful

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L' : ℕ} {s : StageKummer.SetupNC I L'}
  [NeZero (newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ).baseChange ℚ).IsElliptic]
/-- **The form clause at every actual stage of a faithful input**, for type data whose good primes
are good for the stage. -/
theorem formClause_of_faithfulNC (Φ : ThetaBound.ThetaSideFaithfulNC I s) (θ : ℕ)
    {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
    (T : ZInQ.Contrib.CloudB3RC53.CoefficientDictionary.TypeData L ε)
    (hT : ∀ p, T.Good p → p.Prime ∧ p ∉ (Φ.stage θ).weights.support) :
    FormClause (V := faithfulPlaceNC Φ) T (Φ.stage θ) := by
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
      (Ms2Constituents.OddPkg.qS (faithfulPlaceNC Φ))) T.Good C Φ.m hne
    (ThetaJoin.levelNormCharacter (Φ.stage θ).mod_four Φ.hN C hne)
    (ThetaJoin.levelNormCovariance (Φ.stage θ).mod_four Φ.hN C hne
      (ThetaClose.discriminantDisjoint H))
    (fun _ _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) hgood

end Faithful

end ZInQ.Contrib.OneProof.Ms7E7
