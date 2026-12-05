import ZInQKernel.Contrib.OneProof.GuardUnused.NoSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.Adapter
import ZInQKernel.Contrib.OneProof.Ms3Clearing.NewPlaces

/-!
# The clearing inputs fail on a final family with the three-prime value pattern

`Ms7Mx.E3.ClearingInputsE3 pkg cE dK hK tK` asks, for every final family `F` (`W.FinalFamilyAt Co Ce F`),
for a clearing source `Z` whose source meets the old guard `E3Gap_genuineStageSource`. If some final
family carries the three-prime value pattern, its pull-back is a final family on which every address
has an unused prime (`exists_final_no_allActive`), and there no source meets the guard
(`not_genuineStageSource_of_unused`). So the clearing inputs fail for every `dK`, `hK`, `tK`
(`not_clearingInputsE3`).
-/

namespace ZInQ.Contrib.OneProof.GuardUnused

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms3Clearing (ms3Fintype ms3DecEq)

attribute [local instance] ms3Fintype ms3DecEq

/-- **The clearing inputs fail under the family hypothesis.** If a final family `F` of `W`
carries three primes with value pattern `(1,0,1)` at `u` and `(0,1,1)` at `w`, then for every
package `pkg` and every `cE`, there are no `dK`, `hK`, `tK` with `ClearingInputsE3 pkg cE dK hK tK`.
PROVED. -/
theorem not_clearingInputsE3 {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {W : WData ℓ} (pkg : Ms5Final.EmptyChain.GenuineSelmerPackageE W) (cE : ℕ) {Co Ce : ℤ}
    {F : Family} (hF : W.FinalFamilyAt Co Ce F) {q1 q2 q3 : ℕ} (h1 : q1 ∈ F.Q) (h2 : q2 ∈ F.Q)
    (h3 : q3 ∈ F.Q) {u w : Addr F.b} (hu1 : F.lam q1 u = 1) (hu2 : F.lam q2 u = 0)
    (hu3 : F.lam q3 u = 1) (hw1 : F.lam q1 w = 0) (hw2 : F.lam q2 w = 1) (hw3 : F.lam q3 w = 1) :
    ¬ ∃ dK hK tK : ℕ, Ms7Mx.E3.ClearingInputsE3 pkg cE dK hK tK := by
  rintro ⟨dK, hK, tK, hC⟩
  obtain ⟨F', hF', hun⟩ :=
    exists_final_no_allActive W.toRCData hF h1 h2 h3 hu1 hu2 hu3 hw1 hw2 hw3
  obtain ⟨Z, -, -⟩ := hC Co Ce F' hF'
  exact not_genuineStageSource_of_unused Z.src hun Z.hX

end ZInQ.Contrib.OneProof.GuardUnused
