/-
Vendored from openai/math (https://github.com/openai/math), commit
301488868beec11bfd897168433b0a64f5258559, file lean/OAI/NumberTheory/SiegelZeros/Determinants/NormalizedMasterBound.lean, Apache-2.0.
Upstream module: OAI.NumberTheory.SiegelZeros.Determinants.NormalizedMasterBound
Received as lean/vendor/openai-math/OAI/NumberTheory/SiegelZeros/Determinants/NormalizedMasterBound.lean in iwaokimura/cln-imq-2k,
commit ebe695355f8e8d519264040819309fb6152030fd, whose lean/vendor/check.sh re-creates the copy from the origin.
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/OpenAIMath/LICENSE.
-/
import Mathlib
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.PrimeNumberTheoremAnd.PrimeNumberTheoremAnd.SiegelZeros.HadamardSupport

namespace OAI

namespace SiegelZeros

namespace WeightedTorusJets.FinalComparison

theorem normalized_master_bound
    {L S₁ S₂ M U ℓ logN logU logM δ C C_H : ℝ}
    (hS₁ : 0 < S₁) (hlogU : 0 < logU) (hℓ : 0 < ℓ)
    (hN : logN = 3 / 4 * logU)
    (harch : L ≤ M / 2 * logM + (S₁ + S₂) * (logN + 1 / 2 * ℓ + Real.log 8))
    (hlower : S₁ * (logU - C * ℓ - C * δ * logU ^ 2 / ℓ - C_H) - C * M * U ≤ L) :
    1 ≤ 3 / 4 * (1 + S₂ / S₁) +
      (C + 1 / 2 * (1 + S₂ / S₁)) * (ℓ / logU) + C * δ * (logU / ℓ) +
      (C_H + (1 + S₂ / S₁) * Real.log 8) / logU +
      (C * M * U + 1 / 2 * M * logM) / (S₁ * logU) := by
  apply (mul_le_mul_iff_left₀ (mul_pos hS₁ hlogU)).mp
  have hEq : S₁ * logU *
      (3 / 4 * (1 + S₂ / S₁) +
        (C + 1 / 2 * (1 + S₂ / S₁)) * (ℓ / logU) + C * δ * (logU / ℓ) +
        (C_H + (1 + S₂ / S₁) * Real.log 8) / logU +
        (C * M * U + 1 / 2 * M * logM) / (S₁ * logU)) =
      M / 2 * logM + (S₁ + S₂) * (logN + 1 / 2 * ℓ + Real.log 8) +
        S₁ * (C * ℓ + C * δ * logU ^ 2 / ℓ + C_H) + C * M * U := by
    rw [hN]
    field_simp
    ring
  conv_rhs => rw [mul_comm]
  rw [hEq, one_mul]
  linarith

end WeightedTorusJets.FinalComparison


end SiegelZeros

end OAI
