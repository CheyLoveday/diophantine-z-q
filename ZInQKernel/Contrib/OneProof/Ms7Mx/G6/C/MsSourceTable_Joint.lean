import ZInQKernel.Contrib.OneProof.MsSourceTable.Joint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.AppFRealization_Printed
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsSourceTable_Canonical

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsSourceTable.Joint` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.MsSourceTable

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary
variable {ℓ : ℕ}
  {W : WData ℓ}
/-- **Both leaves at the source table.** No alphabet, type data or table
is left free. -/
def SourceJointNC (W : WData ℓ) (hS : SupportSpec W) : Prop :=
  JointAtNC (sourceRecord W hS) (evenTypes W.S hS.1) (sourceTable W hS)

/-- The fixed joint shape implies both existing leaves on its record. -/
theorem sourceJoint_leavesNC {hS : SupportSpec W} (h : SourceJointNC W hS) :
    AuxFactorInputs (sourceRecord W hS) ∧ EvenUpperFaithfulNC (sourceRecord W hS) ∧
      EvenUpperRC11InputsNC (sourceRecord W hS) := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact leaves_of_jointFaithfulNC (jointFaithful_of_jointAtNC h)

end ZInQ.Manuscript.RC.MsSourceTable
