import Mathlib

/-!
# Sweep A: carrier-size lemmas

Two-sided inverse matrices over a nontrivial commutative ring are square,
so a pinned invertible coordinate change between two index types forces
equal cardinalities. This is the cardinality tool used to check carrier
sizes demanded by the post-leaf inputs against what their pins force.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepA

open Matrix

theorem card_eq_of_two_sided_inverse {R : Type*} [CommRing R] [Nontrivial R]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m n R) (Q : Matrix n m R) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Fintype.card m = Fintype.card n := by
  let e : (n → R) ≃ₗ[R] (m → R) :=
    { toLinearMap := Matrix.toLin' P
      invFun := Matrix.toLin' Q
      left_inv := fun v => by
        change (Matrix.toLin' Q) ((Matrix.toLin' P) v) = v
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hQP, Matrix.toLin'_one]
        rfl
      right_inv := fun v => by
        change (Matrix.toLin' P) ((Matrix.toLin' Q) v) = v
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hPQ, Matrix.toLin'_one]
        rfl }
  have h := e.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  exact h.symm

/-- The two Tate generators at each of `n` places: `2 n` coordinates. -/
theorem card_fin_two_prod (N : Type*) [Fintype N] :
    Fintype.card (Fin 2 × N) = 2 * Fintype.card N := by
  simp

/-- Two singular disks of rank two: four coordinates. -/
theorem card_two_disks : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by
  simp

end ZInQ.Contrib.OneProof.Ms7Final.SweepA
