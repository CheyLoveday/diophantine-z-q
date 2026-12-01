import ZInQKernel.Contrib.CloudB3RC53.RankCounts.SmithBudget

/-!
# Clearing construction, B3: homology of three-term diagrams

`HomAt f g` is the homology at the middle term of `M₁ →f M₂ →g M₃` (kernel of `g` modulo the image
of `f`). It is invariant under isomorphisms of three-term diagrams (`homAtEquiv`); for matrix
maps the commuting squares come from matrix identities (`toLin'_square`). An invertible matrix
gives a linear equivalence (`matEquiv`).
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

section HomAt

variable {R : Type*} [CommRing R]
  {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃]

/-- Homology at the middle term of `M₁ →f M₂ →g M₃`. -/
abbrev HomAt (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) : Type _ :=
  ↥(LinearMap.ker g) ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype

theorem map_ker_eq_of_square {g : M₂ →ₗ[R] M₃} {g' : N₂ →ₗ[R] N₃} (e₂ : M₂ ≃ₗ[R] N₂)
    (e₃ : M₃ ≃ₗ[R] N₃) (hg : ∀ y, g' (e₂ y) = e₃ (g y)) :
    (LinearMap.ker g).map (e₂ : M₂ →ₗ[R] N₂) = LinearMap.ker g' := by
  ext y
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  have h := hg (e₂.symm y)
  rw [LinearEquiv.apply_symm_apply] at h
  constructor
  · intro h0
    rw [h, h0, map_zero]
  · intro h0
    rw [h0] at h
    exact e₃.map_eq_zero_iff.mp h.symm

/-- **Homology is invariant under isomorphisms of three-term diagrams.** -/
def homAtEquiv {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} {f' : N₁ →ₗ[R] N₂} {g' : N₂ →ₗ[R] N₃}
    (e₁ : M₁ ≃ₗ[R] N₁) (e₂ : M₂ ≃ₗ[R] N₂) (e₃ : M₃ ≃ₗ[R] N₃)
    (hf : ∀ x, f' (e₁ x) = e₂ (f x)) (hg : ∀ y, g' (e₂ y) = e₃ (g y)) :
    HomAt f g ≃ₗ[R] HomAt f' g' :=
  Submodule.Quotient.equiv _ _
    (e₂.ofSubmodules (LinearMap.ker g) (LinearMap.ker g') (map_ker_eq_of_square e₂ e₃ hg)) (by
      ext ⟨y, hy⟩
      rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
        Submodule.subtype_apply, LinearEquiv.ofSubmodules_symm_apply, Submodule.subtype_apply]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨e₁ x, by rw [hf, hx, LinearEquiv.apply_symm_apply]⟩
      · rintro ⟨x, hx⟩
        refine ⟨e₁.symm x, e₂.injective ?_⟩
        rw [← hf, LinearEquiv.apply_symm_apply, hx, LinearEquiv.apply_symm_apply])

end HomAt

section Matrices

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear equivalence of a pair of mutually inverse matrices. -/
def matEquiv (G H : Matrix n n R) (hGH : G * H = 1) (hHG : H * G = 1) :
    (n → R) ≃ₗ[R] (n → R) where
  toLinearMap := Matrix.toLin' G
  invFun := Matrix.toLin' H
  left_inv v := by
    change Matrix.toLin' H (Matrix.toLin' G v) = v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec]
  right_inv v := by
    change Matrix.toLin' G (Matrix.toLin' H v) = v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec]

theorem matEquiv_apply (G H : Matrix n n R) (hGH : G * H = 1) (hHG : H * G = 1) (v : n → R) :
    matEquiv G H hGH hHG v = G.mulVec v := rfl

/-- A matrix identity `A' * G = H * A` gives the commuting square of the matrix maps. -/
theorem toLin'_square {m p q : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] {A : Matrix p m R} {A' : Matrix q n R} {G : Matrix n m R}
    {H : Matrix q p R} (h : A' * G = H * A) (x : m → R) :
    Matrix.toLin' A' (G.mulVec x) = H.mulVec (Matrix.toLin' A x) := by
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

end Matrices

end ZInQ.Contrib.OneProof.Ms7Mx.E3
