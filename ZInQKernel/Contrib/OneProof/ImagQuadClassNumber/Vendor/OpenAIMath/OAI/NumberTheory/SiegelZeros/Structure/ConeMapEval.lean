/-
Vendored from openai/math (https://github.com/openai/math), commit
301488868beec11bfd897168433b0a64f5258559, file lean/OAI/NumberTheory/SiegelZeros/Structure/ConeMapEval.lean, Apache-2.0.
Upstream module: OAI.NumberTheory.SiegelZeros.Structure.ConeMapEval
Received as lean/vendor/openai-math/OAI/NumberTheory/SiegelZeros/Structure/ConeMapEval.lean in iwaokimura/cln-imq-2k,
commit ebe695355f8e8d519264040819309fb6152030fd, whose lean/vendor/check.sh re-creates the copy from the origin.
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/OpenAIMath/LICENSE.
-/
import Mathlib
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.PrimeNumberTheoremAnd.PrimeNumberTheoremAnd.SiegelZeros.HadamardSupport
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.OpenAIMath.OAI.NumberTheory.SiegelZeros.LocalAlgebra.CoeffPolynomialEvalMul

namespace OAI

namespace SiegelZeros


namespace WeightedTorusJets.Geometry

open MvPolynomial

variable {K σ : Type*} [CommRing K]

theorem coneMap_eq_eval₂ (p : Ideal (MvPolynomial σ K))
    (f : MvPolynomial (Option σ) K) :
    coneMap p f = f.eval₂ (Polynomial.C.comp (algebraMap K (MvPolynomial σ K ⧸ p)))
      (fun o : Option σ => Polynomial.C (o.elim 1 (fun i => Ideal.Quotient.mk p (X i))) *
        Polynomial.X) := by
  rw [coneMap, aeval_def]
  have halg : algebraMap K (Polynomial (MvPolynomial σ K ⧸ p)) =
      Polynomial.C.comp (algebraMap K (MvPolynomial σ K ⧸ p)) := by
    apply RingHom.ext
    intro r
    exact Polynomial.algebraMap_apply (A := MvPolynomial σ K ⧸ p) r
  rw [halg]
  congr 1
  funext o
  cases o <;> simp

theorem coneMap_homogeneousComponent (p : Ideal (MvPolynomial σ K))
    (f : MvPolynomial (Option σ) K) (n : ℕ) :
    coneMap p (homogeneousComponent n f) =
      Polynomial.C ((coneMap p f).coeff n) * Polynomial.X ^ n := by
  simp only [coneMap_eq_eval₂, polynomial_eval₂_homogeneousComponent]

attribute [local instance] MvPolynomial.gradedAlgebra

theorem coneIdeal_isHomogeneous (p : Ideal (MvPolynomial σ K)) :
    (coneIdeal p).IsHomogeneous (homogeneousSubmodule (Option σ) K) := by
  apply (Ideal.isHomogeneous_iff_forall_subset _ _).mpr
  intro n f hf
  change GradedRing.proj (homogeneousSubmodule (Option σ) K) n f ∈ coneIdeal p
  rw [GradedRing.proj_apply]
  change (MvPolynomial.decomposition.decompose' f n : MvPolynomial (Option σ) K) ∈ coneIdeal p
  rw [MvPolynomial.decomposition.decompose'_apply]
  change coneMap p (homogeneousComponent n f) = 0
  rw [coneMap_homogeneousComponent, show coneMap p f = 0 from hf,
    Polynomial.coeff_zero, map_zero, zero_mul]

end WeightedTorusJets.Geometry



end SiegelZeros

end OAI
