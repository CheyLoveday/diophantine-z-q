/-
Vendored from openai/math (https://github.com/openai/math), commit
301488868beec11bfd897168433b0a64f5258559, file lean/OAI/NumberTheory/SiegelZeros/EntireFunctions/ZeroContribution.lean, Apache-2.0.
Upstream module: OAI.NumberTheory.SiegelZeros.EntireFunctions.ZeroContribution
Received as lean/vendor/openai-math/OAI/NumberTheory/SiegelZeros/EntireFunctions/ZeroContribution.lean in iwaokimura/cln-imq-2k,
commit ebe695355f8e8d519264040819309fb6152030fd, whose lean/vendor/check.sh re-creates the copy from the origin.
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/OpenAIMath/LICENSE.
-/
import Mathlib.NumberTheory.LSeries.Nonvanishing
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.OpenAIMath.OAI.NumberTheory.SiegelZeros.Differentials.LogDerivative

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W03

variable {q : ℕ} [NeZero q]

theorem LFunction_zero_re_lt_one (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) : ρ.re < 1 := by
  by_contra h
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
    (le_of_not_gt h) hρ

theorem actual_zero_contribution_nonneg (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0)
    {s : ℝ} (hs : 1 < s) : 0 ≤ (((s : ℂ) - ρ)⁻¹).re :=
  zero_contribution_nonneg hs (LFunction_zero_re_lt_one χ hχ hρ).le

theorem retain_real_zero {ι : Type*} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (ρ : ι → ℂ) (hzeros : ∀ i, DirichletCharacter.LFunction χ (ρ i) = 0)
    {s β : ℝ} (hs : 1 < s) (iβ : ι) (hiβ : ρ iβ = (β : ℂ))
    (hsum : Summable (fun i => (((s : ℂ) - ρ i)⁻¹).re)) :
    (s - β)⁻¹ ≤ ∑' i, (((s : ℂ) - ρ i)⁻¹).re := by
  have hle := hsum.le_tsum iβ (fun i _ =>
    actual_zero_contribution_nonneg χ hχ (hzeros i) hs)
  simpa only [hiβ, real_zero_contribution] using hle

end SiegelZerosAwei.W03

end

end SiegelZeros

end OAI
