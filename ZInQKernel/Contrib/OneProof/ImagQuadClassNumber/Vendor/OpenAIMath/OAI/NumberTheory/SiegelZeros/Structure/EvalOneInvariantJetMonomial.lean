/-
Vendored from openai/math (https://github.com/openai/math), commit
301488868beec11bfd897168433b0a64f5258559, file lean/OAI/NumberTheory/SiegelZeros/Structure/EvalOneInvariantJetMonomial.lean, Apache-2.0.
Upstream module: OAI.NumberTheory.SiegelZeros.Structure.EvalOneInvariantJetMonomial
Received as lean/vendor/openai-math/OAI/NumberTheory/SiegelZeros/Structure/EvalOneInvariantJetMonomial.lean in iwaokimura/cln-imq-2k,
commit ebe695355f8e8d519264040819309fb6152030fd, whose lean/vendor/check.sh re-creates the copy from the origin.
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/OpenAIMath/LICENSE.
-/
import Mathlib
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.PrimeNumberTheoremAnd.PrimeNumberTheoremAnd.SiegelZeros.HadamardSupport
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.OpenAIMath.OAI.NumberTheory.SiegelZeros.Structure.InvariantJetMonomial

namespace OAI

namespace SiegelZeros

open scoped BigOperators

namespace WeightedTorusJets.Geometry

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

theorem eval_one_invariantJet_monomial (c : Fin 3 → ι → R) (a : Fin 3 → ℕ)
    (m : ι →₀ ℕ) (r : R) :
    MvPolynomial.eval (fun _ => 1) (invariantJet c a (MvPolynomial.monomial m r)) =
      ((∑ i, c 0 i * (m i : R)) ^ a 0 *
        (∑ i, c 1 i * (m i : R)) ^ a 1 *
        (∑ i, c 2 i * (m i : R)) ^ a 2) * r := by
  rw [invariantJet_monomial, MvPolynomial.smul_eval, MvPolynomial.eval_monomial]
  simp

end WeightedTorusJets.Geometry


end SiegelZeros

end OAI
