import ZInQKernel.Contrib.OneProof.Ms3Interface.Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_Pre
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2ThetaRows_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2AppFLocal_Route
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_W7Constituents

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3Interface.Base` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms3Interface

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.GenusData (GenusLeaves GenusConventions genusData
  genusOddInstance_of_leaves)
open ZInQ.Manuscript.RC.Ms2ThetaRows (TameExclusionNC)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC dataM pinLstar)
open ZInQ.Contrib.OneProof.Ms2Final (pre2Base pre2Gap_partition pre2_supportSpec)
variable (Lv : GenusLeaves) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
  (C₀ : ∀ ℓ : ℕ, Even.CentralNormalizationNC (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
variable {Lv D₀ C₀ T}
/-- The rational scale is carried along an identification of instances (PROVED). -/
theorem hr_of_heqNC {ℓ : ℕ} {W W' : WData ℓ} (e : W' = W) {I : GenusOddInstanceNC W}
    {I' : GenusOddInstanceNC W'} (hI : HEq I I') (h : ∃ c : ℚ, (c : ℂ) = I'.κ) :
    ∃ c : ℚ, (c : ℂ) = I.κ := by
  subst e
  obtain rfl := eq_of_heq hI
  exact h

/-- The row-total selection is carried along an identification of instances (PROVED). -/
theorem sel_of_heqNC {ℓ : ℕ} {W W' : WData ℓ} (e : W' = W) {I : GenusOddInstanceNC W}
    {I' : GenusOddInstanceNC W'} (hI : HEq I I') (h : ∀ D, W'.prepared D → (I'.selG D).isSome) :
    ∀ D, W.prepared D → (I.selG D).isSome := by
  subst e
  obtain rfl := eq_of_heq hI
  exact h

end ZInQ.Contrib.OneProof.Ms3Interface
