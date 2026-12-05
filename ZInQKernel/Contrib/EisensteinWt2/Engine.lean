import Mathlib

/-!
# Vanishing of coefficients of joint eigenvectors in an invariant submodule

Let `T p` be a family of linear operators on a complex vector space `M`, and `e i` joint
eigenvectors, `T p (e i) = λ_i(p) e i`. Let `V` be a submodule stable under every `T p`. Suppose
that, for every finite set of indices sharing one eigenvalue system, a combination of the `e i`
lying in `V` has zero coefficients. Then the same holds for every finite set of indices.

This is used twice: with `V = 0` it gives linear independence, and with `V` a growth class it
separates cusp forms from Eisenstein series.
-/

namespace ZInQ.Contrib.EisensteinWt2

open Finset

/-- **Coefficients of joint eigenvectors in an invariant submodule vanish**, given the statement
for each single eigenvalue system. -/
theorem coeff_eq_zero_of_sum_mem {ι P M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : P → M →ₗ[ℂ] M) (e : ι → M) (lam : ι → P → ℂ)
    (hT : ∀ i p, T p (e i) = lam i p • e i)
    (V : Submodule ℂ M) (hV : ∀ p, ∀ x ∈ V, T p x ∈ V)
    (hblock : ∀ (s : Finset ι) (g : ι → ℂ), (∀ i ∈ s, ∀ j ∈ s, lam i = lam j) →
      ∑ i ∈ s, g i • e i ∈ V → ∀ i ∈ s, g i = 0) :
    ∀ (s : Finset ι) (g : ι → ℂ), ∑ i ∈ s, g i • e i ∈ V → ∀ i ∈ s, g i = 0 := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hsum
    by_cases hall : ∀ i ∈ s, ∀ j ∈ s, lam i = lam j
    · exact hblock s g hall hsum
    · push Not at hall
      obtain ⟨j, hj, j', hj', hne⟩ := hall
      obtain ⟨p, hp⟩ : ∃ p, lam j p ≠ lam j' p := by
        by_contra h
        push Not at h
        exact hne (funext h)
      set s' := s.filter (fun i => lam i p ≠ lam j p) with hs'
      have hs's : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : j ∈ s' := h ▸ hj
        exact (Finset.mem_filter.mp this).2 rfl
      -- apply `T p - λ_j(p)`
      have happ : ∑ i ∈ s', (g i * (lam i p - lam j p)) • e i ∈ V := by
        have h1 : T p (∑ i ∈ s, g i • e i) - lam j p • ∑ i ∈ s, g i • e i ∈ V :=
          V.sub_mem (hV p _ hsum) (V.smul_mem _ hsum)
        have h2 : T p (∑ i ∈ s, g i • e i) - lam j p • ∑ i ∈ s, g i • e i =
            ∑ i ∈ s, (g i * (lam i p - lam j p)) • e i := by
          simp only [map_sum, map_smul, hT, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, ← sub_smul]
          congr 1
          ring
        have h3 : ∑ i ∈ s, (g i * (lam i p - lam j p)) • e i =
            ∑ i ∈ s', (g i * (lam i p - lam j p)) • e i := by
          rw [hs', Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h
          · rfl
          · push Not at h
            rw [h, sub_self, mul_zero, zero_smul]
        rw [← h3, ← h2]
        exact h1
      have hzero' : ∀ i ∈ s', g i = 0 := by
        intro i hi
        have := ih s' hs's (fun i => g i * (lam i p - lam j p)) happ i hi
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
      -- the remaining indices
      set s'' := s.filter (fun i => lam i p = lam j p) with hs''
      have hs''s : s'' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : j' ∈ s'' := h ▸ hj'
        exact hp ((Finset.mem_filter.mp this).2).symm
      have hrest : ∑ i ∈ s'', g i • e i ∈ V := by
        have hsplit : ∑ i ∈ s, g i • e i = ∑ i ∈ s'', g i • e i + ∑ i ∈ s', g i • e i := by
          rw [hs'', hs', Finset.sum_filter_add_sum_filter_not]
        have hz : ∑ i ∈ s', g i • e i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hzero' i hi, zero_smul]
        rw [hsplit, hz, add_zero] at hsum
        exact hsum
      intro i hi
      by_cases h : lam i p = lam j p
      · exact ih s'' hs''s g hrest i (Finset.mem_filter.mpr ⟨hi, h⟩)
      · exact hzero' i (Finset.mem_filter.mpr ⟨hi, h⟩)

end ZInQ.Contrib.EisensteinWt2
