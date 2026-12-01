import ZInQKernel.Contrib.OneProof.MsHeegnerStages.SplitStage
import ZInQKernel.Contrib.CloudB3E2Norm.RingClassMono

/-!
# `H_1 ⊆ H_r`: the inclusion of ring class fields at the base stage

Manuscript `diophantine_zq.tex`, (4.1) at `(d, q) = (1, r)` (tex 2914–2936): the split relation
`Tr_{H_r/H_1} y_r = (a_r − σ_r − σ_r⁻¹) y_1` takes place inside `H_r ⊇ H_1`.

The base stage (`splitNormStageOfAnchor`) was built over the compositum `F_r = H_1 H_r` because
the statement `RingClassOneLe K r` (`H_1 ⊆ H_r`) was not available there. It is the case `d = 1`,
`q = r` of the library's `ringClassField_le_mul` (`H_d ⊆ H_{dq}`, from the order inclusion
`ℤ + dq𝒪_K ⊆ ℤ + d𝒪_K` and the order reversal of the global class-field correspondence; Cox,
*Primes of the Form x² + ny²*, §9, cited there, UNREAD).

* **`ringClassOneLe`** (PROVED): `RingClassOneLe K r` for every `r ≠ 0`, with no hypothesis on the
  number field `K`;
* **`stageField_eq_ringField`** (PROVED): the stage field `H_1 H_r` is `H_r`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.CloudB3E2.NormCochain (ringClassField_le_mul)

variable {K : Type} [Field K] [NumberField K]

/-- **`H_1 ⊆ H_r`** (PROVED: `ringClassField_le_mul` at `d = 1`, `q = r`). -/
theorem ringClassOneLe (r : ℕ) [NeZero r] : RingClassOneLe K r := by
  have : NeZero (1 * r) := ⟨by rw [one_mul]; exact NeZero.ne r⟩
  have h := ringClassField_le_mul (K := K) 1 r
  unfold RingClassOneLe ringField
  convert h using 3
  rw [one_mul]

/-- **The stage field `H_1 H_r` is `H_r`** (PROVED). -/
theorem stageField_eq_ringField (r : ℕ) [NeZero r] : stageField K r = ringField K r :=
  stageField_eq_of_le r (ringClassOneLe r)

end ZInQ.Contrib.OneProof.Ms2Heegner
