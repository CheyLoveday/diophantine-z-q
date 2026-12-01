import ZInQKernel.Contrib.OneProof.Ms3Eq35.Cal.Adapter
import ZInQKernel.Contrib.OneProof.Ms2Final.W8AppE

/-!
# Lane T7a: fit check of the calibration adapter against the (3.5) inputs

`W8aEq35Inputs W` (the (3.5) inputs of the final theorem) has the field `cal` for its retained
package `ret`. This file builds the structure with `cal` produced by `cal_of_inputs` from the finer
calibration inputs, the other fields passed through unchanged.

* **`w8aEq35Inputs_of_calInputs`** (definition): `W8aEq35Inputs W` from `pr`, `ret`, `central`,
  `hreg`, `hout` and the calibration inputs (`RIMovingInputs ret c_E` and `CalRIInputs` at every
  ring instance).
* `w8aEq35Inputs_of_calInputs_ret` (PROVED): its package is `ret` (definitional).

Kinds: definition and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedPackage)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CentralComparisonRep)
open ZInQ.Contrib.OneProof.Ms2Final (W8aEq35Inputs)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The (3.5) inputs with `cal` from the finer calibration inputs** (tex 3987–4141 at the ring
instances, tex 4909–4972). Kind: definition. -/
def w8aEq35Inputs_of_calInputs (pr : RIPrints) (ret : RetainedPackage W pr)
    (central : ∀ r, CentralComparisonRep ret.toPackage r) (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL)
    (hmov : RIMovingInputs ret cE)
    (hin : ∀ r : RingInstance W,
      Nonempty (CalRIInputs W vL G₀ r.h r.k (ret.toPackage.uprim r)))
    (hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (ret.toPackage.uprim r))
    (hout : ∀ A, ZInQ.Manuscript.MsEq35.OuterPinnedNoGen ret.toPackage A) : W8aEq35Inputs W where
  pr := pr
  ret := ret
  central := central
  cal := cal_of_inputs ret cE vL G₀ hvL hmov hin
  hreg := hreg
  hout := hout

/-- The package of the built inputs is `ret`. Kind: PROVED. -/
theorem w8aEq35Inputs_of_calInputs_ret (pr : RIPrints) (ret : RetainedPackage W pr)
    (central : ∀ r, CentralComparisonRep ret.toPackage r) (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL)
    (hmov : RIMovingInputs ret cE)
    (hin : ∀ r : RingInstance W,
      Nonempty (CalRIInputs W vL G₀ r.h r.k (ret.toPackage.uprim r)))
    (hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (ret.toPackage.uprim r))
    (hout : ∀ A, ZInQ.Manuscript.MsEq35.OuterPinnedNoGen ret.toPackage A) :
    (w8aEq35Inputs_of_calInputs pr ret central cE vL G₀ hvL hmov hin hreg hout).ret = ret :=
  rfl

end ZInQ.Contrib.OneProof.Ms3Eq35
