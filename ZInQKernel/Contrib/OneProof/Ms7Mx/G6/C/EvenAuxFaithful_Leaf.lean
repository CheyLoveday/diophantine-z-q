import ZInQKernel.Contrib.OneProof.EvenAuxFaithful.Leaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_StageData
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenUpperCubes_Application

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.EvenAuxFaithful.Leaf` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.EvenAuxFaithful

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary
variable {ℓ : ℕ}
/-- **The faithful even upper content**: type data and a table with the
fixed-level source consequences. -/
def EvenUpperFaithfulNC (W : WData ℓ) : Prop :=
  ∃ (L : Type) (_ : AddCommGroup L) (ε : L →+ ZMod 2) (T : TypeData L ε)
    (A : L → Config L → ZMod 2), SourceConsequenceInputsNC W T A

theorem evenUpperFaithful_of_sourceConsequencesNC {W : WData ℓ} {L : Type} [AddCommGroup L]
    {ε : L →+ ZMod 2} {T : TypeData L ε} {A : L → Config L → ZMod 2}
    (h : SourceConsequenceInputsNC W T A) : EvenUpperFaithfulNC W :=
  ⟨L, inferInstance, ε, T, A, h⟩

/-- **Both leaves at one data record, one type data and one table.** -/
structure JointAtNC (W : WData ℓ) {L : Type} [AddCommGroup L] {ε : L →+ ZMod 2}
    (T : TypeData L ε) (A : L → Config L → ZMod 2) : Prop where
  aux : AuxFactorAt W T A
  upper : SourceConsequenceInputsNC W T A

/-- The joint shape over a finite alphabet. -/
def JointFaithfulNC (W : WData ℓ) : Prop :=
  ∃ (L : Type) (_ : AddCommGroup L) (_ : Fintype L) (ε : L →+ ZMod 2) (T : TypeData L ε)
    (A : L → Config L → ZMod 2), JointAtNC W T A

theorem jointFaithful_of_jointAtNC {W : WData ℓ} {L : Type} [AddCommGroup L] [Fintype L]
    {ε : L →+ ZMod 2} {T : TypeData L ε} {A : L → Config L → ZMod 2} (h : JointAtNC W T A) :
    JointFaithfulNC W :=
  ⟨L, inferInstance, inferInstance, ε, T, A, h⟩

/-- **The joint shape implies both existing leaves at the same data.** -/
theorem leaves_of_jointFaithfulNC {W : WData ℓ} (h : JointFaithfulNC W) :
    AuxFactorInputs W ∧ EvenUpperFaithfulNC W ∧ EvenUpperRC11InputsNC W := by
  obtain ⟨L, _, _, ε, T, A, hJ⟩ := h
  exact ⟨auxFactorInputs_of_auxFactorAt hJ.aux, evenUpperFaithful_of_sourceConsequencesNC hJ.upper,
    rc11Inputs_of_sourceConsequencesNC hJ.upper⟩

end ZInQ.Manuscript.RC.EvenAuxFaithful
