module

public import ZInQKernel.Contrib.OneProof.TwoAdicFrobenius
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.GroupTheory.Index

/-!
# Transport of `HasTwoAdicFrobenius` along an isomorphism of topological groups

If `e : G ≃ₜ* H` and `HasTwoAdicFrobenius N F` holds in `G`, then
`HasTwoAdicFrobenius (N.map e) (e F)` holds in `H` (`hasTwoAdicFrobenius_map_equiv`). This
moves the structure of an inertia group proved for a Galois group `Gal(Ω/Kˢʰ)` to any subgroup
identified with it, e.g. Mathlib's `inertiaSubgroup` inside a decomposition group.
-/

@[expose] public section

universe u v

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Type v} [Group H] [TopologicalSpace H]

/-- **Transport of `HasTwoAdicFrobenius`** along `e : G ≃ₜ* H`. -/
theorem hasTwoAdicFrobenius_map_equiv {N : Subgroup G} {F : G} (h : HasTwoAdicFrobenius N F)
    (e : G ≃ₜ* H) : HasTwoAdicFrobenius (N.map e.toMulEquiv.toMonoidHom) (e F) where
  normal := h.normal.map _ e.toMulEquiv.surjective
  odd_index U hU := by
    have hU' : IsOpen ((U.comap e.toMulEquiv.toMonoidHom : Subgroup G) : Set G) :=
      hU.preimage e.continuous
    have hodd := h.odd_index _ hU'
    have heq : ((U.comap e.toMulEquiv.toMonoidHom).subgroupOf N).index =
        (U.subgroupOf (N.map e.toMulEquiv.toMonoidHom)).index :=
      Subgroup.relIndex_comap U e.toMulEquiv.toMonoidHom N
    rwa [heq] at hodd
  quot U hU k := by
    have hU' : IsOpen ((U.comap e.toMulEquiv.toMonoidHom : Subgroup G) : Set G) :=
      hU.preimage e.continuous
    obtain ⟨V, hVn, hVo, hVU, ⟨M, hM⟩, hdiv, hgen⟩ := h.quot _ hU' k
    have hmem : ∀ x : H, x ∈ N.map e.toMulEquiv.toMonoidHom ⊔ V.map e.toMulEquiv.toMonoidHom ↔
        e.symm x ∈ N ⊔ V := by
      intro x
      rw [← Subgroup.map_sup]
      exact Subgroup.mem_map_equiv
    refine ⟨V.map e.toMulEquiv.toMonoidHom, hVn.map _ e.toMulEquiv.surjective, ?_, ?_, ⟨M, ?_⟩,
      fun j hj => hdiv j ?_, fun σ => ?_⟩
    · rw [Subgroup.coe_map]
      exact e.toHomeomorph.isOpenMap _ hVo
    · rw [Subgroup.map_le_iff_le_comap]
      exact hVU
    · rw [hmem, ← map_pow, ContinuousMulEquiv.symm_apply_apply]
      exact hM
    · rw [hmem, ← map_pow, ContinuousMulEquiv.symm_apply_apply] at hj
      exact hj
    · obtain ⟨j, hj⟩ := hgen (e.symm σ)
      refine ⟨j, ?_⟩
      rw [hmem, map_mul, map_inv, ← map_pow, ContinuousMulEquiv.symm_apply_apply]
      exact hj

end ZInQ.Contrib.K16LocalCone
