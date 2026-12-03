import ZInQKernel.Contrib.OneProof.Ms3OddAppF.SievedFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsEvenModel_Local
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_W4OddSide
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2OddSide_SievedModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3OddAppF.SievedFinal` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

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
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff SupportVanish)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC dataM pinLstar oddStagedWithChoicesNC
  canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final
section Generic

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
/-- **The Legendre vanishing of the actual coefficients** (PROVED; tex 2531–2532, from the proved
division-prime local support), read on the theta side of any datum `W'` with the theta stages,
precision and `h_*` of the faithful input. -/
theorem ms3_hleg_ofNC (Φ : ThetaSideFaithfulNC I s) {W' : WData ℓ}
    (T : Visibility.ThetaSide W'.toRCData Φ.Coeff) (θ : ℕ)
    (hT : ∀ x, Visibility.thetaCoeff (T.S θ) x = Visibility.thetaCoeff (Φ.theta.S θ) x)
    (hM : W'.Mθ θ = W.Mθ θ) (hh : W'.hstar = W.hstar) (n : ℕ)
    (hleg : legendreSym (Φ.stage θ).ell (n : ℤ) ≠ 1) :
    (2 : Φ.Coeff) ^ W'.Mθ θ ∣ Visibility.thetaCoeff (T.S θ) ((-W'.hstar * n : ℤ) : ℚ) := by
  have hz := Ms2OddSide.stageCoeff_eq_zero_of_legendreNC Φ θ n hleg
  rw [ThetaSideFaithfulNC.stageCoeff, Ms2OddSide.mk_eq_zero_iff] at hz
  rw [hT, hM, hh]
  exact hz

end Generic

end ZInQ.Contrib.OneProof.Ms3OddAppF
