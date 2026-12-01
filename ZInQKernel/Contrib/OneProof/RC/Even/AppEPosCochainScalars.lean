import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosComplex

/-!
# Continuous cohomology of a discrete module does not depend on the scalars

For a discrete `R`-module `M` with a `G`-action, the continuous cochains of
`TauCeti.ofDiscreteModule R G M` and of `TauCeti.ofDiscreteModule ℤ G M` are the same continuous
maps with the same differentials; only the `R`-linear structure differs. Hence the underlying
abelian groups of the continuous cohomology modules agree (`continuousCohomologyIntAddEquiv`),
and finiteness over `ℤ` gives finiteness over `R` (`finite_continuousCohomology_of_int`).
The comparison commutes with restriction to a subgroup (`resCohomology_int_comm`), so
surjectivity and injectivity of restriction do not depend on the scalars either
(`surjective_resCohomology_iff_int`, `injective_resCohomology_iff_int`).

This is TauCeti's `TauCeti.ContCohomology.restrictScalarsIntEquiv`, read through the definitional
equality `TauCeti.ofDiscreteModule ℤ G M = TopRep.restrictScalarsInt.obj (TauCeti.ofDiscreteModule R G M)`
(the same equivalence as `TauCeti.ContCohomology.ofDiscreteModuleRestrictScalarsIntEquiv`).
-/

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.AppE

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : Type v) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]

/-- The underlying abelian groups of `H^q(G, M)` over `ℤ` and over `R` agree. -/
noncomputable def continuousCohomologyIntAddEquiv (q : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G M)) ≃+
      (forget₂ (TopModuleCat R) (ModuleCat R)).obj
        (continuousCohomology q (TauCeti.ofDiscreteModule R G M)) :=
  TauCeti.ContCohomology.restrictScalarsIntEquiv (TauCeti.ofDiscreteModule R G M) q

/-- PROVED: if `H^q(G, M)` is finite over `ℤ`, it is finite over `R`. -/
theorem finite_continuousCohomology_of_int (q : ℕ)
    (h : Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G M)))) :
    Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
      (continuousCohomology q (TauCeti.ofDiscreteModule R G M))) :=
  Finite.of_equiv _ (continuousCohomologyIntAddEquiv M q).toEquiv

/-- PROVED: `H^q(G, M)` is finite over `R` if and only if it is finite over `ℤ`. -/
theorem finite_continuousCohomology_iff_int (q : ℕ) :
    Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj
        (continuousCohomology q (TauCeti.ofDiscreteModule R G M))) ↔
      Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G M))) :=
  ⟨fun _ => Finite.of_equiv _ (continuousCohomologyIntAddEquiv (R := R) M q).symm.toEquiv,
    finite_continuousCohomology_of_int (R := R) M q⟩

/-! ### Compatibility with restriction to a subgroup -/

section Restriction

variable (H : Subgroup G)

/-- The underlying abelian groups of `H^q(H, M)` over `ℤ` and over `R`, for the restriction of
`M` to a subgroup `H`. -/
noncomputable def resContinuousCohomologyIntAddEquiv (q : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology q
        (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M))) ≃+
      (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology q
        (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule R G M))) :=
  TauCeti.ContCohomology.restrictScalarsIntEquiv
    (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule R G M)) q

/-- PROVED: the comparison between `ℤ` and `R` commutes with restriction to `H`. -/
theorem resCohomology_int_comm (q : ℕ)
    (x : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G M))) :
    (resCohomology (TauCeti.ofDiscreteModule R G M) H q).hom
        (continuousCohomologyIntAddEquiv M q x) =
      resContinuousCohomologyIntAddEquiv M H q
        ((resCohomology (TauCeti.ofDiscreteModule ℤ G M) H q).hom x) := by
  have h := TauCeti.ContCohomology.map_comp_restrictScalarsIntIso_hom_of_hom (subgroupInclusion H)
    (𝟙 (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule R G M))) q
  exact (congrArg (fun F => F.hom x) h).symm

/-- PROVED: restriction to `H` is surjective over `R` if and only if it is over `ℤ`. -/
theorem surjective_resCohomology_iff_int (q : ℕ) :
    Function.Surjective (resCohomology (TauCeti.ofDiscreteModule R G M) H q).hom ↔
      Function.Surjective (resCohomology (TauCeti.ofDiscreteModule ℤ G M) H q).hom := by
  constructor
  · intro hs y
    obtain ⟨z, hz⟩ := hs (resContinuousCohomologyIntAddEquiv (R := R) M H q y)
    refine ⟨(continuousCohomologyIntAddEquiv (R := R) M q).symm z,
      (resContinuousCohomologyIntAddEquiv (R := R) M H q).injective ?_⟩
    rw [← resCohomology_int_comm (R := R) M H q, AddEquiv.apply_symm_apply, hz]
  · intro hs y
    obtain ⟨z, hz⟩ := hs ((resContinuousCohomologyIntAddEquiv (R := R) M H q).symm y)
    exact ⟨continuousCohomologyIntAddEquiv (R := R) M q z, by
      rw [resCohomology_int_comm (R := R) M H q, hz, AddEquiv.apply_symm_apply]⟩

/-- PROVED: if restriction to `H` is surjective over `ℤ`, it is surjective over `R`. -/
theorem surjective_resCohomology_of_int (q : ℕ)
    (h : Function.Surjective (resCohomology (TauCeti.ofDiscreteModule ℤ G M) H q).hom) :
    Function.Surjective (resCohomology (TauCeti.ofDiscreteModule R G M) H q).hom :=
  (surjective_resCohomology_iff_int M H q).2 h

/-- PROVED: restriction to `H` is injective over `R` if and only if it is over `ℤ`. -/
theorem injective_resCohomology_iff_int (q : ℕ) :
    Function.Injective (resCohomology (TauCeti.ofDiscreteModule R G M) H q).hom ↔
      Function.Injective (resCohomology (TauCeti.ofDiscreteModule ℤ G M) H q).hom := by
  constructor
  · intro hi x y hxy
    apply (continuousCohomologyIntAddEquiv (R := R) M q).injective
    apply hi
    rw [resCohomology_int_comm (R := R) M H q, resCohomology_int_comm (R := R) M H q, hxy]
  · intro hi x y hxy
    apply (continuousCohomologyIntAddEquiv (R := R) M q).symm.injective
    apply hi
    apply (resContinuousCohomologyIntAddEquiv (R := R) M H q).injective
    rw [← resCohomology_int_comm (R := R) M H q, ← resCohomology_int_comm (R := R) M H q,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hxy]

end Restriction

end ZInQ.Manuscript.RC.Even.AppE
