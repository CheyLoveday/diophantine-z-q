/-
Vendored from openai/math (https://github.com/openai/math), commit
301488868beec11bfd897168433b0a64f5258559, file lean/OAI/NumberTheory/SiegelZeros/EntireFunctions/RegularSequenceHomZero.lean, Apache-2.0.
Upstream module: OAI.NumberTheory.SiegelZeros.EntireFunctions.RegularSequenceHomZero
Received as lean/vendor/openai-math/OAI/NumberTheory/SiegelZeros/EntireFunctions/RegularSequenceHomZero.lean in iwaokimura/cln-imq-2k,
commit ebe695355f8e8d519264040819309fb6152030fd, whose lean/vendor/check.sh re-creates the copy from the origin.
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/OpenAIMath/LICENSE.
-/
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Regular.RegularSequence

namespace OAI

namespace SiegelZeros

section

namespace SiegelZerosAwei.W30
open Module
variable {R : Type*} [CommRing R]

theorem quotient_dual_eq_zero_of_regular (I : Ideal R) (r : R) (hrI : r ∈ I)
    (hr : IsSMulRegular R r) (φ : Dual R (R ⧸ I)) : φ = 0 := by
  apply LinearMap.ext
  intro x
  apply hr
  change r • φ x = r • (0 : R)
  rw [smul_zero, ← φ.map_smul]
  have hx : r • x = 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I x
    change r • (Submodule.Quotient.mk a : R ⧸ I) = 0
    rw [← Submodule.Quotient.mk_smul I]
    apply (Submodule.Quotient.mk_eq_zero I).mpr
    simpa only [smul_eq_mul, mul_comm] using I.smul_mem a hrI
  rw [hx, map_zero]

theorem regularSequenceQuotient_dual_subsingleton (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (hne : rs ≠ []) :
    Subsingleton (Dual R (R ⧸ Ideal.ofList rs)) := by
  cases rs with
  | nil => exact (hne rfl).elim
  | cons r rs =>
    apply subsingleton_of_forall_eq 0
    intro φ
    apply quotient_dual_eq_zero_of_regular (Ideal.ofList (r :: rs)) r
    · exact Ideal.subset_span (by simp)
    · exact ((RingTheory.Sequence.isRegular_cons_iff R r rs).mp hreg).1

end SiegelZerosAwei.W30

end

end SiegelZeros

end OAI
