import ZInQKernel.Contrib.OneProof.Ms7Mx.R2.ThetaMultiplier
import ZInQKernel.Contrib.OneProof.Ms7Mx.R2.ThetaProduct

/-!
# Two rows of the restricted converse, proved

* `thetaMultiplierLaw_proof : Ms3HalfWeight.ThetaMultiplierLaw`: the theta transformation law on
  `Γ₀(4)` (`ThetaMultiplier.lean`).
* `shimuraThetaProduct_proof : Ms2Constituents.ShimuraThetaProduct`: for `f` of weight `3/2`,
  level `4N` and character `ψ`, `θ f` is a modular form of weight two on `Γ₁(4N)` with character
  `ψ` on `Γ₀(4N)` (`ThetaProduct.lean`, with the theta law supplied by the first theorem).

Both are stated at the exact types of the consumer's fields, so they can be passed as those
fields unchanged.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R2

/-- **The theta product, PROVED.** -/
theorem shimuraThetaProduct_proof : ZInQ.Manuscript.RC.Ms2Constituents.ShimuraThetaProduct :=
  shimuraThetaProduct_of_thetaLaw thetaMultiplierLaw_proof

end ZInQ.Contrib.OneProof.Ms7Mx.R2
