import Mathlib

/-! A finite Galois extension of `ℚ` inside `ℂ` containing a given finite-dimensional subfield and
finitely many algebraic numbers, and the fixed-field criterion inside it. -/

noncomputable section

open Polynomial IntermediateField

namespace ZInQ.Manuscript.RC.CMBranch

/-- A finite Galois hull. -/
theorem exists_galois_hull (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (V : Finset ℂ)
    (hV : ∀ v ∈ V, IsIntegral ℚ v) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ F ≤ L ∧ ∀ v ∈ V, v ∈ L := by
  classical
  let b := Module.finBasis ℚ F
  let W : Finset ℂ := V ∪ Finset.univ.image (fun i => (b i : ℂ))
  have hW : ∀ w ∈ W, IsIntegral ℚ w := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact hV w h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact (Algebra.IsIntegral.isIntegral (b i)).map (IsScalarTower.toAlgHom ℚ F ℂ)
  let P : ℚ[X] := ∏ w ∈ W, minpoly ℚ w
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw => minpoly.ne_zero (hW w hw)
  have hroot : ∀ w ∈ W, w ∈ P.rootSet ℂ := by
    intro w hw
    rw [mem_rootSet]
    refine ⟨hP0, ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_zero hw (minpoly.aeval ℚ w)
  let L := IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have hsplit : IsSplittingField ℚ L P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfin : FiniteDimensional ℚ L := hsplit.finiteDimensional
  have hnorm : Normal ℚ L := Normal.of_isSplittingField P
  have hgal : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, hnorm⟩
  have hWL : ∀ w ∈ W, w ∈ L := fun w hw => IntermediateField.subset_adjoin ℚ _ (hroot w hw)
  refine ⟨L, hfin, hgal, ?_, fun v hv => hWL v (Finset.mem_union_left _ hv)⟩
  intro x hx
  have hsum := b.sum_repr ⟨x, hx⟩
  have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i : ℂ) * (b i : ℂ) := by
    have := congrArg (fun y : F => (y : ℂ)) hsum
    simp only [AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_smul] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def]
  rw [hx']
  refine L.sum_mem fun i _ => L.mul_mem (L.algebraMap_mem _) (hWL _ ?_)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- **Fixed-field criterion.** An element of a finite Galois `L ⊆ ℂ` fixed by every automorphism
fixing a subfield `F ≤ L` lies in `F`. -/
theorem mem_of_forall_fixed {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {F : IntermediateField ℚ ℂ} (hF : F ≤ L) {y : ℂ} (hy : y ∈ L)
    (hfix : ∀ σ : L ≃ₐ[ℚ] L, (∀ x : L, (x : ℂ) ∈ F → σ x = x) → σ ⟨y, hy⟩ = ⟨y, hy⟩) : y ∈ F := by
  let F' : IntermediateField ℚ L := IntermediateField.restrict hF
  have hmem : (⟨y, hy⟩ : L) ∈ IntermediateField.fixedField F'.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    exact hfix σ fun x hx => hσ x ((IntermediateField.mem_restrict hF x).mpr hx)
  rw [IsGalois.fixedField_fixingSubgroup] at hmem
  exact (IntermediateField.mem_restrict hF _).mp hmem

end ZInQ.Manuscript.RC.CMBranch
