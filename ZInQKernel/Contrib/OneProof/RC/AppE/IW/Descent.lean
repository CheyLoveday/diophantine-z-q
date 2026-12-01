import ZInQKernel.Contrib.OneProof.RC.AppE.IW.FixedField
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Galois descent for subspaces of `ℂ^ι` from `ℂ` to `ℚ̄`

`descent_span`: a finite-dimensional subspace `W` of `ι → ℂ` that is stable under the
coordinatewise action of every `σ ∈ Aut(ℂ/ℚ̄)` is spanned by its vectors with all coordinates in
`ℚ̄`. The coordinate functionals span the dual of `W`; a basis of the dual chosen among them has a
dual basis `w_i` in `W` with `w_i(n_j) = δ_{ij}`; each `σ ∘ w_i - w_i` lies in `W` and vanishes at
every `n_j`, hence is `0`, so the coordinates of `w_i` are fixed by `Aut(ℂ/ℚ̄)` and lie in `ℚ̄`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open Module

theorem descent_span {ι : Type*} (W : Submodule ℂ (ι → ℂ)) [FiniteDimensional ℂ W]
    (hW : ∀ σ : ℂ ≃ₐ[QbarC] ℂ, ∀ w ∈ W, (fun i => σ (w i)) ∈ W) :
    W ≤ Submodule.span ℂ {w | w ∈ W ∧ ∀ i, w i ∈ QbarC} := by
  classical
  -- the coordinate functionals on `W`
  let ev : ι → Dual ℂ W := fun i => (LinearMap.proj i).comp W.subtype
  have hspan : Submodule.span ℂ (Set.range ev) = ⊤ := by
    have hco : (Submodule.span ℂ (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      have hv' : ∀ i, (v : ι → ℂ) i = 0 := fun i =>
        hv (ev i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [Submodule.mem_bot]
      exact Subtype.ext (funext hv')
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range ev)),
      hco, Submodule.dualAnnihilator_bot]
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ (Set.range ev)
  let B : Basis b ℂ (Dual ℂ W) := Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hspan])
  have hBev : ∀ j : b, ∃ i, (B j : Dual ℂ W) = ev i := by
    intro j
    obtain ⟨i, hi⟩ := hbsub j.2
    exact ⟨i, by simp [B, Basis.mk_apply, hi]⟩
  choose n hn using hBev
  have : Finite b := Module.Finite.finite_basis B
  -- the dual basis in `W`
  let w : b → W := fun i => (evalEquiv ℂ W).symm (B.dualBasis i)
  have hw : ∀ i j, (B j) (w i) = if j = i then 1 else 0 := by
    intro i j
    have h := B.dualBasis_apply_self i j
    rw [← h]
    have := (evalEquiv ℂ W).apply_symm_apply (B.dualBasis i)
    rw [← this]
    rfl
  -- every `w i` has coordinates in `ℚ̄`
  have halg : ∀ i (k : ι), ((w i : W) : ι → ℂ) k ∈ QbarC := by
    intro i k
    apply mem_qbar_of_forall_algEquiv_apply_eq
    intro σ
    have hmem := hW σ _ (w i).2
    let u : W := ⟨fun k => σ (((w i : W) : ι → ℂ) k), hmem⟩ - w i
    have hu : u = 0 := by
      apply (forall_dual_apply_eq_zero_iff ℂ u).mp
      intro φ
      have hφ : φ ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; trivial
      induction hφ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        have h1 : (B j) (w i) = ((w i : W) : ι → ℂ) (n j) := by rw [hn j]; rfl
        have h2 : (B j) ⟨fun k => σ (((w i : W) : ι → ℂ) k), hmem⟩ =
            σ (((w i : W) : ι → ℂ) (n j)) := by rw [hn j]; rfl
        rw [map_sub, h2, ← h1, hw i j]
        split_ifs <;> simp
      | zero => rfl
      | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
    have hk := congrArg (fun v : W => (v : ι → ℂ) k) hu
    simp only [u, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_zero, Pi.zero_apply] at hk
    exact sub_eq_zero.mp hk
  -- the `w i` span `W`
  have hwspan : Submodule.span ℂ (Set.range w) = ⊤ := by
    have hb := (B.dualBasis.map (evalEquiv ℂ W).symm).span_eq
    have hr : Set.range w = Set.range (B.dualBasis.map (evalEquiv ℂ W).symm) := by
      congr 1
    rw [hr]
    exact hb
  intro v hv
  have hv' : (⟨v, hv⟩ : W) ∈ Submodule.span ℂ (Set.range w) := by rw [hwspan]; trivial
  have hmap := Submodule.mem_map_of_mem (f := W.subtype) hv'
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨(w i).2, halg i⟩

end ZInQ.Manuscript.RC.AppE.IW
