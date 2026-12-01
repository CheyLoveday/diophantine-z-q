import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Clearing construction, S2: Nakayama for minimal complexes

Lemma 9.7 (tex 5409–5411): "A homotopy equivalence between minimal bounded free complexes over a
local ring is degreewise invertible, by reduction modulo its maximal ideal and Nakayama."

Bounded complexes of finite free modules in degrees `0, …, 3` over a local ring are given by their
differential matrices. A complex is minimal when every entry of every differential lies in the
maximal ideal.

Main results:
* `exists_inv_of_mul_eq_one_add`: if `g * f` and `f * g` are the identity modulo the maximal
  ideal, then `f` has a two-sided inverse;
* `homotopyEquiv_degreewise_inv`: a homotopy equivalence between minimal complexes is degreewise
  invertible;
* `eq_conj_of_chain`: a degreewise-invertible chain map identifies the target differentials with
  the conjugates of the source differentials.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Matrix

section Nakayama

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- All entries of a matrix lie in the maximal ideal. -/
def MaxEntries {m n : Type*} (M : Matrix m n R) : Prop :=
  ∀ i j, M i j ∈ IsLocalRing.maximalIdeal R

theorem MaxEntries.mul_left {l m n : Type*} [Fintype m] (M : Matrix l m R) {N : Matrix m n R}
    (h : MaxEntries N) : MaxEntries (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (h k j)

theorem MaxEntries.mul_right {l m n : Type*} [Fintype m] {M : Matrix l m R} (h : MaxEntries M)
    (N : Matrix m n R) : MaxEntries (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (h i k)

theorem MaxEntries.add {m n : Type*} {M N : Matrix m n R} (hM : MaxEntries M)
    (hN : MaxEntries N) : MaxEntries (M + N) := fun i j => by
  rw [Matrix.add_apply]
  exact Ideal.add_mem _ (hM i j) (hN i j)

/-- A square matrix congruent to the identity modulo the maximal ideal has unit determinant. -/
theorem isUnit_det_one_add {n : Type*} [Fintype n] [DecidableEq n] {E : Matrix n n R}
    (h : MaxEntries E) : IsUnit (1 + E).det := by
  have hmap : (1 + E).map (IsLocalRing.residue R) = 1 := by
    ext i j
    have hE : IsLocalRing.residue R (E i j) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
    by_cases hij : i = j
    · subst hij
      simp [hE]
    · simp [Matrix.one_apply_ne hij, hE]
  have hdet : IsLocalRing.residue R (1 + E).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [hdet]; exact one_ne_zero)

/-- **Nakayama for matrices.** If `g * f` and `f * g` are the identity modulo the maximal ideal,
then `f` has a two-sided inverse. -/
theorem exists_inv_of_mul_eq_one_add {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (f : Matrix m n R) (g : Matrix n m R) {E : Matrix n n R} {E' : Matrix m m R}
    (hE : MaxEntries E) (hE' : MaxEntries E') (h1 : g * f = 1 + E) (h2 : f * g = 1 + E') :
    ∃ f' : Matrix n m R, f * f' = 1 ∧ f' * f = 1 := by
  have hu : (1 + E)⁻¹ * (1 + E) = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_one_add hE)
  have hv : (1 + E') * (1 + E')⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_one_add hE')
  have hL : ((1 + E)⁻¹ * g) * f = 1 := by rw [Matrix.mul_assoc, h1, hu]
  have hR : f * (g * (1 + E')⁻¹) = 1 := by rw [← Matrix.mul_assoc, h2, hv]
  have hLR : (1 + E)⁻¹ * g = g * (1 + E')⁻¹ := by
    calc (1 + E)⁻¹ * g = ((1 + E)⁻¹ * g) * (f * (g * (1 + E')⁻¹)) := by rw [hR, Matrix.mul_one]
      _ = (((1 + E)⁻¹ * g) * f) * (g * (1 + E')⁻¹) :=
        (Matrix.mul_assoc ((1 + E)⁻¹ * g) f (g * (1 + E')⁻¹)).symm
      _ = g * (1 + E')⁻¹ := by rw [hL, Matrix.one_mul]
  exact ⟨g * (1 + E')⁻¹, hR, by rw [← hLR, hL]⟩

/-- **Homotopy equivalences of minimal complexes are degreewise invertible** (tex 5409–5411).
The complexes `X` (differentials `dX₀ dX₁ dX₂`) and `Y` (`dY₀ dY₁ dY₂`) sit in degrees `0, …, 3`;
`f` and `g` are degreewise maps, and `h`, `k` are homotopies with `g f = 1 + (d h + h d)` on `X`
and `f g = 1 + (d k + k d)` on `Y`. If both complexes are minimal, every `fᵢ` has a two-sided
inverse. -/
theorem homotopyEquiv_degreewise_inv {n₀ n₁ n₂ n₃ p₀ p₁ p₂ p₃ : Type*}
    [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃] [Fintype p₀] [DecidableEq p₀] [Fintype p₁] [DecidableEq p₁]
    [Fintype p₂] [DecidableEq p₂] [Fintype p₃] [DecidableEq p₃]
    {dX₀ : Matrix n₁ n₀ R} {dX₁ : Matrix n₂ n₁ R} {dX₂ : Matrix n₃ n₂ R}
    {dY₀ : Matrix p₁ p₀ R} {dY₁ : Matrix p₂ p₁ R} {dY₂ : Matrix p₃ p₂ R}
    (hX₀ : MaxEntries dX₀) (hX₁ : MaxEntries dX₁) (hX₂ : MaxEntries dX₂)
    (hY₀ : MaxEntries dY₀) (hY₁ : MaxEntries dY₁) (hY₂ : MaxEntries dY₂)
    (f₀ : Matrix p₀ n₀ R) (f₁ : Matrix p₁ n₁ R) (f₂ : Matrix p₂ n₂ R) (f₃ : Matrix p₃ n₃ R)
    (g₀ : Matrix n₀ p₀ R) (g₁ : Matrix n₁ p₁ R) (g₂ : Matrix n₂ p₂ R) (g₃ : Matrix n₃ p₃ R)
    (h₁ : Matrix n₀ n₁ R) (h₂ : Matrix n₁ n₂ R) (h₃ : Matrix n₂ n₃ R)
    (k₁ : Matrix p₀ p₁ R) (k₂ : Matrix p₁ p₂ R) (k₃ : Matrix p₂ p₃ R)
    (hgf₀ : g₀ * f₀ = 1 + h₁ * dX₀) (hgf₁ : g₁ * f₁ = 1 + (dX₀ * h₁ + h₂ * dX₁))
    (hgf₂ : g₂ * f₂ = 1 + (dX₁ * h₂ + h₃ * dX₂)) (hgf₃ : g₃ * f₃ = 1 + dX₂ * h₃)
    (hfg₀ : f₀ * g₀ = 1 + k₁ * dY₀) (hfg₁ : f₁ * g₁ = 1 + (dY₀ * k₁ + k₂ * dY₁))
    (hfg₂ : f₂ * g₂ = 1 + (dY₁ * k₂ + k₃ * dY₂)) (hfg₃ : f₃ * g₃ = 1 + dY₂ * k₃) :
    (∃ f₀' : Matrix n₀ p₀ R, f₀ * f₀' = 1 ∧ f₀' * f₀ = 1) ∧
      (∃ f₁' : Matrix n₁ p₁ R, f₁ * f₁' = 1 ∧ f₁' * f₁ = 1) ∧
      (∃ f₂' : Matrix n₂ p₂ R, f₂ * f₂' = 1 ∧ f₂' * f₂ = 1) ∧
      (∃ f₃' : Matrix n₃ p₃ R, f₃ * f₃' = 1 ∧ f₃' * f₃ = 1) :=
  ⟨exists_inv_of_mul_eq_one_add f₀ g₀ (hX₀.mul_left h₁) (hY₀.mul_left k₁) hgf₀ hfg₀,
    exists_inv_of_mul_eq_one_add f₁ g₁ ((hX₀.mul_right h₁).add (hX₁.mul_left h₂))
      ((hY₀.mul_right k₁).add (hY₁.mul_left k₂)) hgf₁ hfg₁,
    exists_inv_of_mul_eq_one_add f₂ g₂ ((hX₁.mul_right h₂).add (hX₂.mul_left h₃))
      ((hY₁.mul_right k₂).add (hY₂.mul_left k₃)) hgf₂ hfg₂,
    exists_inv_of_mul_eq_one_add f₃ g₃ (hX₂.mul_right h₃) (hY₂.mul_right k₃) hgf₃ hfg₃⟩

end Nakayama

/-- A chain map whose source component is invertible identifies the target differential with the
conjugate of the source differential. -/
theorem eq_conj_of_chain {R : Type*} [CommRing R] {n₀ n₁ p₀ p₁ : Type*} [Fintype n₀]
    [Fintype n₁] [Fintype p₀] [DecidableEq p₀] {dX : Matrix n₁ n₀ R} {dY : Matrix p₁ p₀ R}
    (f₀ : Matrix p₀ n₀ R) (f₀' : Matrix n₀ p₀ R) (hf₀ : f₀ * f₀' = 1) (f₁ : Matrix p₁ n₁ R)
    (hc : f₁ * dX = dY * f₀) : dY = f₁ * dX * f₀' := by
  rw [hc, Matrix.mul_assoc, hf₀, Matrix.mul_one]

end ZInQ.Contrib.OneProof.Ms7Mx.E3
