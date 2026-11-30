import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Leaves
import ZInQKernel.Contrib.PAdicHodge.LogChi

/-! # Witness-side facts for the native local data on `V₂(E)`

* `t2Space_V2Carrier`: `V₂(E)` with its module topology is Hausdorff (a basis identifies it with `ℚ₂²`);
* `katoFormulaInput_V2E`: P1's `KatoFormulaLeaf` (from `TateSenH1` by PK-E2) gives the `hK` input of `loc2Native`
  for `V₂(E)`, given the de Rham leaf L-C. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.PAdicHodge
open scoped TensorProduct

attribute [local instance] v2Top v2_isModuleTopology v2_continuousSMul v2_isTopologicalAddGroup

section Witness

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The coordinates of the base-changed Tate basis, `V₂(E) ≃L (Fin 2 → ℚ₂)`. -/
def v2CoordEquiv : V2Carrier E ≃L[ℚ_[2]] (Fin 2 → ℚ_[2]) where
  toLinearEquiv := (Algebra.TensorProduct.basis ℚ_[2] (tateBasis E)).equivFun
  continuous_toFun := IsModuleTopology.continuous_of_linearMap _
  continuous_invFun :=
    IsModuleTopology.continuous_of_linearMap (Algebra.TensorProduct.basis ℚ_[2] (tateBasis E)).equivFun.symm.toLinearMap

/-- **`V₂(E)` is Hausdorff** (PROVED). -/
theorem t2Space_V2Carrier : T2Space (V2Carrier E) :=
  (v2CoordEquiv E).toHomeomorph.isEmbedding.t2Space

/-- **The `hK` input of `loc2Native` for `V₂(E)`** (PROVED from `KatoFormulaLeaf` and L-C). -/
theorem katoFormulaInput_V2E (hKF : KatoFormulaLeaf) (hC : V2DeRhamLeaf E) :
    KatoFormulaInput (logChi 2 ⊥) (V2E E) :=
  haveI := finiteDimensional_V2E E
  haveI : T2Space (V2E E) := t2Space_V2Carrier E
  hKF 2 ⊥ (V2E E) (isContAct_V2E E) hC

end Witness

end ZInQ.Manuscript.RC.Even.ExpStar
