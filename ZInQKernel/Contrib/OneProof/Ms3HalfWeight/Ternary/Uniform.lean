import Mathlib

/-!
# Uniform local constancy of compactly supported locally constant functions

A locally constant function with compact support on a subset `S` of a Hausdorff topological
additive group `E` is uniformly locally constant: there is a neighbourhood `V` of `0` in `E` such
that `Φ X' = Φ X` whenever `X' - X ∈ V` (`exists_nhds_zero_eq_of_locallyConstant`). This is the
periodicity input for Schwartz–Bruhat weights: on a `p`-adic space the neighbourhood `V`
contains `p^k` times the integral lattice.
-/

noncomputable section

open Filter Topology Uniformity

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

/-- **Uniform local constancy** on a subset of a uniform additive group. -/
theorem exists_nhds_zero_eq_of_locallyConstant {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {S : Set E} {O : Type*} [Zero O] (Φ : S → O)
    (hΦ : IsLocallyConstant Φ) (hc : IsCompact (Function.support Φ)) :
    ∃ V ∈ 𝓝 (0 : E), ∀ X X' : S, (X' : E) - X ∈ V → Φ X' = Φ X := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let _ : UniformSpace O := ⊥
  have _ : DiscreteTopology O := ⟨rfl⟩
  have hcl : IsClosed (Function.support Φ) := hc.isClosed
  have hcs : HasCompactSupport Φ := by
    unfold HasCompactSupport tsupport
    rw [hcl.closure_eq]
    exact hc
  have hu : UniformContinuous Φ := hcs.uniformContinuous_of_continuous hΦ.continuous
  have hdiag : {p : O × O | p.1 = p.2} ∈ 𝓤 O := by
    change {p : O × O | p.1 = p.2} ∈ (⊥ : UniformSpace O).uniformity
    exact Filter.mem_principal.2 (fun p hp => hp)
  have h1 := hu hdiag
  rw [Filter.mem_map, uniformity_subtype, Filter.mem_comap] at h1
  obtain ⟨U, hU, hUsub⟩ := h1
  rw [uniformity_eq_comap_nhds_zero E, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVsub⟩ := hU
  refine ⟨V, hV, fun X X' hXX' => ?_⟩
  have : ((X, X') : S × S) ∈ (fun p : S × S => ((p.1 : E), (p.2 : E))) ⁻¹' U :=
    hVsub hXX'
  exact (hUsub this).symm

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
