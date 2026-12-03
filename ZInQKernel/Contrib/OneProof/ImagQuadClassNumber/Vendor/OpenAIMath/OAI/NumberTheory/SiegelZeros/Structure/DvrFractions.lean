/-
Vendored from openai/math (https://github.com/openai/math), commit
301488868beec11bfd897168433b0a64f5258559, file lean/OAI/NumberTheory/SiegelZeros/Structure/DvrFractions.lean, Apache-2.0.
Upstream module: OAI.NumberTheory.SiegelZeros.Structure.DvrFractions
Received as lean/vendor/openai-math/OAI/NumberTheory/SiegelZeros/Structure/DvrFractions.lean in iwaokimura/cln-imq-2k,
commit ebe695355f8e8d519264040819309fb6152030fd, whose lean/vendor/check.sh re-creates the copy from the origin.
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/OpenAIMath/LICENSE.
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.Workers.W14

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

theorem fraction_mem_range_of_addVal_le {x y : R} (hy : y ≠ 0)
    (hv : IsDiscreteValuationRing.addVal R y ≤ IsDiscreteValuationRing.addVal R x) :
    algebraMap R K x / algebraMap R K y ∈ (algebraMap R K).range := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp hv
  refine ⟨r, ?_⟩
  have hy0 : algebraMap R K y ≠ 0 := by
    intro h
    exact hy ((IsFractionRing.injective R K) (by simpa using h))
  rw [hr, map_mul, mul_div_cancel_left₀ _ hy0]

theorem fraction_and_inverse_mem_range_of_addVal_eq {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : IsDiscreteValuationRing.addVal R x = IsDiscreteValuationRing.addVal R y) :
    algebraMap R K x / algebraMap R K y ∈ (algebraMap R K).range ∧
    (algebraMap R K x / algebraMap R K y)⁻¹ ∈ (algebraMap R K).range := by
  constructor
  · exact fraction_mem_range_of_addVal_le hy hv.ge
  · rw [inv_div]
    exact fraction_mem_range_of_addVal_le hx hv.le

end SiegelZerosAwei.Workers.W14

end

end SiegelZeros

end OAI
