import ZInQKernel.Contrib.OneProof.Ms2AppFLocal.Model
import ZInQKernel.Contrib.OneProof.Ms7Mx.R1.Oldspace

/-!
# The oldspace row, proved

`CasselmanOldspacePS` (the binder `oldspacePS` of the Theorem 5.3 leaves) is proved outright from
`casselmanOldspace_of_ramified`: the fixed-space dimensions of the explicit principal series
with an unramified and a conductor-one character are computed in the model itself. The binder
is therefore no longer an input.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R1

/-- **`CasselmanOldspacePS`, PROVED.** -/
theorem casselmanOldspacePS_proved : ZInQ.Manuscript.RC.Ms2AppFLocal.CasselmanOldspacePS := by
  intro p _ E _ _ _ ν₁ ν₂ hν₁ hν₂ c hc
  exact casselmanOldspace_of_ramified hν₁ hν₂ hc

end ZInQ.Contrib.OneProof.Ms7Mx.R1
