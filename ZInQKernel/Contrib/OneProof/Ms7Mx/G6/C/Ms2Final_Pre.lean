import ZInQKernel.Contrib.OneProof.Ms2Final.Pre
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsSourceTable_Joint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsFinalGlue_ThetaBinding
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsRetarget_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Final.Pre` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms2Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes EvenPlace
open ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Manuscript.RC.MsSourceTable
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC EvenLowerBoundNC)
/-- **Both leaves from `SourceJointNC` and the bridge.** Kind: PROVED. -/
theorem pre2_auxEven_of_sourceJointNC {ℓ : ℕ} {W : WData ℓ} {hS : SupportSpec W}
    (hJ : SourceJointNC W hS) (hG : pre2Gap_partition W hS) :
    AuxFactorInputs W ∧ EvenUpperRC11InputsNC W := by
  obtain ⟨ha, -, he⟩ := sourceJoint_leavesNC hJ
  rw [pre2_sourceRecord_eq hG] at ha he
  exact ⟨ha, he⟩

end ZInQ.Contrib.OneProof.Ms2Final
