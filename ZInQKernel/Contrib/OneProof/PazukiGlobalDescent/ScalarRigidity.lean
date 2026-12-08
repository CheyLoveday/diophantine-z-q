import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Ring

/-!
The matrix and tensor-algebra parts of the Pazuki global scalar descent.
Uncompiled research source on Lean 4.35.0 and Mathlib 56a005855.
-/

open scoped TensorProduct
open Module

namespace ZInQ.PazukiGlobalDescent

/-- LP1–LP3. A zero specialization of an idempotent matrix over a domain
forces the matrix to be zero. The index type may be empty. -/
theorem idempotent_eq_zero_of_map_eq_zero
    {R k ι : Type*} [CommRing R] [IsDomain R] [Field k]
    [Fintype ι] [DecidableEq ι]
    (f : R →+* k) (P : Matrix ι ι R)
    (hP : P * P = P) (hsp : f.mapMatrix P = 0) : P = 0 := by
  have hsp' : f.mapMatrix (1 - P) = 1 := by
    rw [map_sub, map_one, hsp, sub_zero]
  have hdet : (1 - P).det ≠ 0 := by
    intro hd
    have h := f.map_det (1 - P)
    rw [hd, map_zero, hsp', Matrix.det_one] at h
    exact zero_ne_one h
  have hzero : (1 - P) * P = 0 := by
    rw [sub_mul, one_mul, hP, sub_self]
  have hz : ((1 - P).det • (1 : Matrix ι ι R)) * P = 0 := by
    rw [← Matrix.adjugate_mul, mul_assoc, hzero, mul_zero]
  have hs : (1 - P).det • P = 0 := by
    simpa only [smul_mul_assoc, one_mul] using hz
  ext i j
  have h := congrArg (fun M : Matrix ι ι R => M i j) hs
  change (1 - P).det * P i j = 0 at h
  exact (mul_eq_zero.mp h).resolve_left hdet

section Tensor

variable {k R C : Type*} [Field k] [CommRing R] [Algebra k R]
  [CommRing C] [Algebra k C]

/-- The actual map on the tensor algebra induced by a k-valued point of Spec R. -/
noncomputable def specialize (t₀ : R →ₐ[k] k) : R ⊗[k] C →ₐ[k] C :=
  (Algebra.TensorProduct.lid k C).toAlgHom.comp
    (Algebra.TensorProduct.map t₀ (AlgHom.id k C))

@[simp]
theorem specialize_tmul (t₀ : R →ₐ[k] k) (r : R) (x : C) :
    specialize t₀ (r ⊗ₜ[k] x) = t₀ r • x := by
  rw [specialize, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Algebra.TensorProduct.lid_tmul]

/-- The specialization map takes coefficients in the extended basis to the
corresponding coefficients in the original k-basis. -/
theorem specialize_repr {ι : Type*} (b : Basis ι k C) (t₀ : R →ₐ[k] k)
    (x : R ⊗[k] C) (i : ι) :
    t₀ ((b.baseChange R).repr x i) = b.repr (specialize t₀ x) i := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
      rw [Basis.baseChange_repr_tmul, specialize_tmul, map_smul, Finsupp.smul_apply]
      simp [Algebra.smul_def, AlgHom.commutes, mul_comm]
  | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]

/-- The left multiplication representation transfers LP1–LP3 to the actual
finite free tensor algebra. This assertion does not use that 2 is a unit. -/
theorem tensor_idempotent_eq_zero [IsDomain R] {ι : Type*} [Fintype ι]
    (b : Basis ι k C) (t₀ : R →ₐ[k] k) (e : R ⊗[k] C)
    (he : e * e = e) (hsp : specialize t₀ e = 0) : e = 0 := by
  classical
  let M := Algebra.leftMulMatrix (b.baseChange R)
  have hP : M e * M e = M e := by rw [← map_mul, he]
  have hP₀ : t₀.toRingHom.mapMatrix (M e) = 0 := by
    ext i j
    change t₀ (Algebra.leftMulMatrix (b.baseChange R) e i j) = 0
    rw [Algebra.leftMulMatrix_eq_repr_mul, specialize_repr, map_mul, hsp,
      zero_mul, map_zero, Finsupp.zero_apply]
  apply Algebra.leftMulMatrix_injective (b.baseChange R)
  rw [map_zero]
  exact idempotent_eq_zero_of_map_eq_zero t₀.toRingHom (M e) hP hP₀

/-- Scalar sign rigidity for the whole algebra, with no decomposition of C into
points. Only the sign-to-idempotent step needs 2 to be a unit. -/
theorem tensor_sign_eq_one [IsDomain R] {ι : Type*} [Fintype ι]
    (b : Basis ι k C) (t₀ : R →ₐ[k] k) (c : R ⊗[k] C) (hTwo : IsUnit (2 : k))
    (hc : c * c = 1) (hsp : specialize t₀ c = 1) : c = 1 := by
  have hTwo' : IsUnit (2 : R ⊗[k] C) := by
    simpa using hTwo.map (algebraMap k (R ⊗[k] C))
  obtain ⟨u, hu⟩ := hTwo'
  let d : R ⊗[k] C := ↑(u⁻¹)
  have hd : 2 * d = 1 := by
    simpa [d, hu] using congrArg (fun v : (R ⊗[k] C)ˣ => (v : R ⊗[k] C))
      (mul_inv_cancel u)
  let e := (1 - c) * d
  have hsquare : (1 - c) * (1 - c) = 2 * (1 - c) := by
    calc
      (1 - c) * (1 - c) = 1 - 2 * c + c * c := by ring
      _ = 2 * (1 - c) := by rw [hc]; ring
  have he : e * e = e := by
    change ((1 - c) * d) * ((1 - c) * d) = (1 - c) * d
    calc
      _ = ((1 - c) * (1 - c)) * (d * d) := by ring
      _ = (1 - c) * ((2 * d) * d) := by rw [hsquare]; ring
      _ = _ := by rw [hd, one_mul]
  have he₀ : specialize t₀ e = 0 := by simp [e, hsp]
  have hz := tensor_idempotent_eq_zero b t₀ e he he₀
  have hdifference : 1 - c = 0 := by
    calc
      1 - c = (1 - c) * (2 * d) := by rw [hd, mul_one]
      _ = 2 * e := by dsimp [e]; ring
      _ = 0 := by rw [hz, mul_zero]
  exact (sub_eq_zero.mp hdifference).symm

end Tensor

end ZInQ.PazukiGlobalDescent
