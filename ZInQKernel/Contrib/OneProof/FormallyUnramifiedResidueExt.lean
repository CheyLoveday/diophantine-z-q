module

public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Maps out of an unramified algebra into a local ring are determined modulo the maximal ideal

Let `B` be a formally unramified `R`-algebra of finite type and `O` a local ring.  Two ring maps
`f g : B → O`, agreeing on `R`, which agree modulo the maximal ideal of `O` are equal.

This is the algebraic content of "the diagonal of an unramified morphism is an open immersion"
(Stacks, Lemma 29.36.13, tag 02GE; Stacks, Lemma 10.151.4, tag 02FL, for the idempotent
`e ∈ S ⊗_R S` cutting out the diagonal): the element `t ∈ B ⊗_R B` with `(1 ⊗ b - b ⊗ 1) t = 0` and
`μ(t) = 1` (`Algebra.FormallyUnramified.elem`) maps under `f ⊗ g` to an element whose residue
is `1`, hence to a unit, which forces `g b = f b`.  This is the same argument as in
`StrictHenselization.Nbhd.isFiltered` (the `cocone_maps` field).
-/

public section

namespace FormallyUnramifiedResidueExt

open IsLocalRing TensorProduct

variable {R B O : Type*} [CommRing R] [CommRing B] [Algebra R B] [Algebra.FormallyUnramified R B]
  [Algebra.EssFiniteType R B] [CommRing O] [IsLocalRing O]

/-- Two `R`-algebra maps from a formally unramified finite-type `R`-algebra into a local ring that
agree modulo the maximal ideal are equal. -/
theorem algHom_eq [Algebra R O] (f g : B →ₐ[R] O)
    (h : ∀ b, residue O (f b) = residue O (g b)) : f = g := by
  set t := Algebra.FormallyUnramified.elem R B
  set φ := Algebra.TensorProduct.productMap f g
  have hres : ∀ s : B ⊗[R] B,
      residue O (φ s) = residue O (f (Algebra.TensorProduct.lmul' R s)) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        map_mul, map_mul, map_mul, h b]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
  have hunit : IsUnit (φ t) := by
    rw [← residue_ne_zero_iff_isUnit, hres, Algebra.FormallyUnramified.lmul_elem, map_one,
      map_one]
    exact one_ne_zero
  ext b
  have h0 := congrArg φ (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := R) b)
  rw [map_mul, map_sub, map_zero, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, one_mul, mul_one] at h0
  exact (sub_eq_zero.mp (hunit.mul_left_eq_zero.mp h0)).symm

/-- Ring-map version: two ring maps from a formally unramified finite-type `R`-algebra into a local
ring, agreeing on the image of `R` and modulo the maximal ideal, are equal. -/
theorem ringHom_eq (f g : B →+* O) (hR : ∀ r : R, f (algebraMap R B r) = g (algebraMap R B r))
    (h : ∀ b, residue O (f b) = residue O (g b)) : f = g := by
  let _ : Algebra R O := (f.comp (algebraMap R B)).toAlgebra
  let f' : B →ₐ[R] O := { f with commutes' := fun _ => rfl }
  let g' : B →ₐ[R] O := { g with commutes' := fun r => (hR r).symm }
  have := algHom_eq f' g' h
  ext b
  exact congrArg (fun φ : B →ₐ[R] O => φ b) this

end FormallyUnramifiedResidueExt
