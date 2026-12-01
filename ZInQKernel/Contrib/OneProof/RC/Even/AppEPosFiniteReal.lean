import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosFinite
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainFlat

/-!
# Appendix E: the real finiteness input, discharged

* `finite_hrealS` (PROVED): the real decomposition group is finite.
* `finite_resCohomology_real` (PROVED): every `H^q(H_ℝ, M)` is finite for finite `M`.
* `finite_homology_posC_of_h12` (PROVED): every `H^i(C⁺)` is finite given only `H¹(G_S, M)`,
  `H²(G_S, M)` finite (and NSW (8.6.10)(ii)).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT

/-- The real decomposition group is finite (PROVED): it is the image of `G(ℂ/ℝ)`. -/
theorem finite_hrealS (S : Finset ℕ) : Finite (HrealS S) := by
  have h : Finite (Set.range (locMapR S)) := Set.finite_range _
  exact h

section Galois

variable {S : Finset ℕ} {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M] [ContinuousSMul R M]
  [ContinuousSMul (GS S) M] [Finite M]

omit [DiscreteTopology R] [ContinuousSMul (GS S) M] in
/-- **The real cohomology is finite** (PROVED): a finite group with finite coefficients. -/
theorem finite_resCohomology_real (q : ℕ) :
    Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology q (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
        (TauCeti.ofDiscreteModule R (GS S) M)))) := by
  have := finite_hrealS S
  have hV : Finite (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
      (TauCeti.ofDiscreteModule R (GS S) M)).V := inferInstanceAs (Finite M)
  exact finite_continuousCohomology_of_finite _ q

/-- **Every `H^i(C⁺)` is finite** (PROVED) given finiteness of `H¹(G_S, M)` and `H²(G_S, M)`. -/
theorem finite_homology_posC_of_h12 (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    (h1 : Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule R (GS S) M))))
    (h2 : Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology 2 (TauCeti.ofDiscreteModule R (GS S) M))))
    (i : ℤ) : Module.Finite R ((posC S R M).homology i) :=
  moduleFinite_homology_posC hN hS hM (fun q => finite_resCohomology_real q) h1 h2 i

end Galois

end ZInQ.Manuscript.RC.Even.AppE

end
