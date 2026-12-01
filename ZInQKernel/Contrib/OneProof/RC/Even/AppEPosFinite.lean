import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCoeff

/-!
# Appendix E: finiteness of the cohomology of the positive complex

* `finite_of_finite_ker` (PROVED): a module with finite kernel over a finite target is finite.
* `finite_homology_posComplex_succ` (PROVED): `H^{q+1}(C⁺)` is finite when `H^q(H, X)` and
  `H^{q+1}(G, X)` are (the long exact sequence of the fiber).
* `finite_homology_posC` (PROVED): for a finite module killed by a power of two, every `H^i(C⁺)` is
  finite, given finiteness of `H^q(H_ℝ, M)` for all `q` (a finite group with finite coefficients)
  and of `H¹(G_S, M)`, `H²(G_S, M)`; degree zero is the invariants, degrees `≥ 3` are NSW
  (8.6.10)(ii).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT

/-- A linear map with finite kernel into a finite module has finite source (PROVED). -/
theorem finite_of_finite_ker {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Finite W] (f : V →ₗ[R] W)
    (hk : (LinearMap.ker f : Set V).Finite) : Finite V := by
  refine Set.finite_univ_iff.mp ?_
  have hU : (Set.univ : Set V) = ⋃ w ∈ Set.range f, {v | f v = w} := by
    ext v
    simp
  rw [hU]
  refine Set.Finite.biUnion (Set.toFinite _) ?_
  rintro w ⟨v₀, rfl⟩
  have hF : {v | f v = f v₀} = (fun k : V => v₀ + k) '' (LinearMap.ker f : Set V) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
    constructor
    · intro h
      exact ⟨v - v₀, by rw [map_sub, h, sub_self], by abel⟩
    · rintro ⟨k, hk, rfl⟩
      rw [map_add, hk, add_zero]
  rw [hF]
  exact hk.image _

section Generic

universe u v w

variable {R : Type u} [Ring R] [TopologicalSpace R]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (X : TopRep.{max v w} R G) (H : Subgroup G)

/-- **`H^{q+1}` of the positive complex is finite** (PROVED) when `H^q(H, X)` and `H^{q+1}(G, X)`
are. -/
theorem finite_homology_posComplex_succ (q : ℕ)
    (hG : Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology (q + 1) X)))
    (hH : Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology q (TopRep.res (subgroupInclusion H : H →* G) X)))) :
    Finite ((posComplex X H).homology ((q + 1 : ℕ) : ℤ)) := by
  have hex := (ShortComplex.moduleCat_exact_iff _).mp (exact_cohomologyToPos_posToCohomology X H q)
  apply finite_of_finite_ker (posToCohomology X H (q + 1)).hom
  refine (Set.finite_range (cohomologyToPos X H q).hom).subset ?_
  intro z hz
  exact hex z hz

end Generic

section Galois

variable {S : Finset ℕ} {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M] [ContinuousSMul R M]
  [ContinuousSMul (GS S) M] [Finite M]

/-- **Every `H^i(C⁺)` is finite** (PROVED) for a finite module killed by a power of two, given
finiteness of the real cohomology in every degree and of `H¹(G_S, M)`, `H²(G_S, M)`. -/
theorem finite_homology_posC (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    (hR : ∀ q : ℕ, Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology q (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
        (TauCeti.ofDiscreteModule R (GS S) M)))))
    (h1 : Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule R (GS S) M))))
    (h2 : Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology 2 (TauCeti.ofDiscreteModule R (GS S) M))))
    (i : ℤ) : Finite ((posC S R M).homology i) := by
  have hz : ∀ (Z : ModuleCat R), IsZero Z → Finite Z := fun Z hZ => by
    have : Subsingleton Z := ModuleCat.subsingleton_of_isZero hZ
    infer_instance
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact hz _ (isZero_homology_posComplex_of_neg _ _ hi)
  · exact hz _ isZero_homology_posC_zero
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = ((q + 1 : ℕ) : ℤ) := ⟨i.toNat - 1, by omega⟩
    apply finite_homology_posComplex_succ _ _ q _ (hR q)
    rcases Nat.lt_or_ge q 2 with hq | hq
    · interval_cases q
      · exact h1
      · exact h2
    · have hb := (hN hS R M hM (q + 1) (by omega))
      have hR' := hR (q + 1)
      exact Finite.of_injective _ hb.1

/-- **Every `H^i(C⁺)` is a finite `R`-module** (PROVED), in the form lane (a)'s level-`k` theorem
consumes, under the hypotheses of `finite_homology_posC`. -/
theorem moduleFinite_homology_posC (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    (hR : ∀ q : ℕ, Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology q (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
        (TauCeti.ofDiscreteModule R (GS S) M)))))
    (h1 : Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule R (GS S) M))))
    (h2 : Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology 2 (TauCeti.ofDiscreteModule R (GS S) M))))
    (i : ℤ) : Module.Finite R ((posC S R M).homology i) := by
  have := finite_homology_posC hN hS hM hR h1 h2 i
  exact Module.Finite.of_finite

end Galois

end ZInQ.Manuscript.RC.Even.AppE

end
