import ZInQKernel.Contrib.OneProof.K16AppEUnusedCore
import ZInQKernel.Contrib.OneProof.TorsionReductionQp

/-!
# Milne's Corollary 4.2(b) leaf, PROVED from TauCeti's torsion reduction

`MilneEC2Cor42bLocal q E` (`K16AppEUnusedCore`) holds for every prime `q` and every `E/ℚ_q`
(`milneEC2Cor42bLocal_proved`), hence `MilneEC2Cor42b W q` for every integral `W`
(`milneEC2Cor42b_proved`). No restriction `q ∤ 6` is needed. The proof is
`TorsionReductionQp.torsionReduction_nonempty`: TauCeti's `torsionReductionAddEquiv` at the place
`q` of `ℚ`, transported along Mathlib's `ℚ_q ≃ ℚ` completed at `q`.

Local instances: none.
-/

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TorsionReductionQp

/-- **Milne, EC2, Cor. 4.2(b) with Rem. 4.3, local form** (PROVED, every prime `q`). -/
theorem milneEC2Cor42bLocal_proved (q : ℕ) [Fact q.Prime] (E : WeierstrassCurve ℚ_[q]) :
    MilneEC2Cor42bLocal q E := by
  intro h m hm
  classical
  exact torsionReduction_nonempty q E hm

/-- **The node at an integral model** (PROVED, every prime `q`). -/
theorem milneEC2Cor42b_proved (W : WeierstrassCurve ℤ) (q : ℕ) : MilneEC2Cor42b W q := by
  intro _
  exact milneEC2Cor42bLocal_proved q _

end ZInQ.Contrib.K16LocalCone
