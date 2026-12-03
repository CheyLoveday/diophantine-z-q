/-
Vendored from openai/math (https://github.com/openai/math), commit
301488868beec11bfd897168433b0a64f5258559, file lean/OAI/NumberTheory/SiegelZeros/Selection/InvariantBox.lean, Apache-2.0.
Upstream module: OAI.NumberTheory.SiegelZeros.Selection.InvariantBox
Received as lean/vendor/openai-math/OAI/NumberTheory/SiegelZeros/Selection/InvariantBox.lean in iwaokimura/cln-imq-2k,
commit ebe695355f8e8d519264040819309fb6152030fd, whose lean/vendor/check.sh re-creates the copy from the origin.
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/OpenAIMath/LICENSE.
-/
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.OpenAIMath.OAI.NumberTheory.SiegelZeros.Differentials.InvariantDerivation
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.OpenAIMath.OAI.NumberTheory.SiegelZeros.LocalAlgebra.BoxPolynomials

namespace OAI

namespace SiegelZeros


namespace W17

variable {K : Type*} [Field K]

theorem invariantDerivation_mem_boxPolynomials (v : Fin 4 → K) {N : ℕ}
    {F : MvPolynomial (Fin 4) K} (hF : F ∈ boxPolynomials K N) :
    WeightedTorusJets.W18.invariantDerivation v F ∈ boxPolynomials K N :=
  WeightedTorusJets.W18.inBox_invariantDerivation v hF

end W17


end SiegelZeros

end OAI
