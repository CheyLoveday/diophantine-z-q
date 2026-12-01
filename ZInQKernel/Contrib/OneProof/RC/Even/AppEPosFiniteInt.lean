import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosFiniteReal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainScalars

/-!
# Appendix E: finiteness of `H^i(C⁺)` from integral finiteness of `H¹`, `H²`

* `finite_homology_posC_of_int` (PROVED): every `H^i(C⁺)` is a finite `R`-module, given that
  `H¹(G_S, M)` and `H²(G_S, M)` are finite with integral coefficients (the form in which the
  étale–Galois comparison delivers them), NSW (8.6.10)(ii), and `2 ∈ S`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT

section Galois

variable {S : Finset ℕ} {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M] [ContinuousSMul R M]
  [ContinuousSMul (GS S) M] [Finite M]

/-- **Every `H^i(C⁺)` is finite** (PROVED) from integral finiteness of `H¹(G_S, M)`, `H²(G_S, M)`. -/
theorem finite_homology_posC_of_int (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    (h1 : Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS S) M))))
    (h2 : Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 2 (TauCeti.ofDiscreteModule ℤ (GS S) M))))
    (i : ℤ) : Module.Finite R ((posC S R M).homology i) :=
  finite_homology_posC_of_h12 hN hS hM (finite_continuousCohomology_of_int (R := R) M 1 h1)
    (finite_continuousCohomology_of_int (R := R) M 2 h2) i

end Galois

end ZInQ.Manuscript.RC.Even.AppE

end
