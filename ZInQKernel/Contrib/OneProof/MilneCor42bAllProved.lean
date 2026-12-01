import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll
import ZInQKernel.Contrib.OneProof.MilneCor42bProved

/-!
# The headline node `MilneEC2Cor42bAll` (PROVED)

`MilneEC2Cor42bAll` (`ConstituentOutputEll`) holds outright (`milneEC2Cor42bAll_proved`), from
`milneEC2Cor42bLocal_proved`. Consumers are unchanged; the `hM42b` binder can be discharged by this
theorem in a later headline edition.

Local instances: none.
-/

namespace ZInQ.Manuscript.RC.Even

/-- **`MilneEC2Cor42bAll`** (PROVED; the hypothesis `q ∤ 6` is not used). -/
theorem milneEC2Cor42bAll_proved : MilneEC2Cor42bAll :=
  fun q _ _ E => ZInQ.Contrib.K16LocalCone.milneEC2Cor42bLocal_proved q E

end ZInQ.Manuscript.RC.Even
