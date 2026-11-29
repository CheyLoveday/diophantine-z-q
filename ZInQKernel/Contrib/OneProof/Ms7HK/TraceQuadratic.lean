import Mathlib

/-!
# Trace and determinant of a non-scalar endomorphism with a quadratic relation (rank 2)

Let `R` be an integral domain and `T` a free `R`-module of rank `2`. If an endomorphism `f` of `T`
satisfies `f² - t f + q = 0` and is not a scalar, then `tr f = t` and `det f = q`, so the
characteristic polynomial of `f` is `X² - t X + q`.

Proof: in a basis, Cayley–Hamilton for `2 × 2` matrices gives `A² - (tr A) A + (det A) = 0`;
subtracting, `(tr A - t) A = (det A - q) · 1`. If `tr A ≠ t`, the off-diagonal entries of `A`
vanish and its diagonal entries agree (`R` is a domain), so `A` is a scalar.

This is the linear algebra behind `tr(π | T₂) = π + π̂` for the Frobenius endomorphism `π` of an
elliptic curve over `𝔽_r` (Hasse's relation `π² - (π + π̂) π + r = 0`, with `π` not a scalar on
`T₂`).

All results are PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7HK

open Matrix

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- Cayley–Hamilton for `2 × 2` matrices: `A² - (tr A) A + (det A) 1 = 0`. -/
theorem fin_two_sq_sub_trace_add_det (A : Matrix (Fin 2) (Fin 2) R) :
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- **The matrix form**: a non-scalar `2 × 2` matrix over a domain with `A² - t A + q = 0` has
trace `t` and determinant `q`. -/
theorem fin_two_trace_det_of_quadratic (A : Matrix (Fin 2) (Fin 2) R) (t q : R)
    (hA : A * A - t • A + q • (1 : Matrix (Fin 2) (Fin 2) R) = 0)
    (hns : ∀ c : R, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) R)) :
    A.trace = t ∧ A.det = q := by
  have hCH := fin_two_sq_sub_trace_add_det A
  have hdiff : (A.trace - t) • A = (A.det - q) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    have h1 := congrFun (congrFun hCH i) j
    have h2 := congrFun (congrFun hA i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at h1 h2 ⊢
    linear_combination h2 - h1
  have htr : A.trace = t := by
    by_contra hne
    have hne' : A.trace - t ≠ 0 := sub_ne_zero.mpr hne
    have e01 := congrFun (congrFun hdiff 0) 1
    have e10 := congrFun (congrFun hdiff 1) 0
    have e00 := congrFun (congrFun hdiff 0) 0
    have e11 := congrFun (congrFun hdiff 1) 1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply_eq, mul_zero,
      mul_one] at e01 e10 e00 e11
    have a01 : A 0 1 = 0 := (mul_eq_zero.mp e01).resolve_left hne'
    have a10 : A 1 0 = 0 := (mul_eq_zero.mp e10).resolve_left hne'
    have a11 : A 1 1 = A 0 0 := mul_left_cancel₀ hne' (e11.trans e00.symm)
    apply hns (A 0 0)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a01, a10, a11]
  refine ⟨htr, ?_⟩
  rw [htr, sub_self, zero_smul] at hdiff
  have e00 := congrFun (congrFun hdiff 0) 0
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at e00
  exact (sub_eq_zero.mp e00.symm)

variable {T : Type*} [AddCommGroup T] [Module R T]

/-- **The endomorphism form**: on a module with a basis indexed by `Fin 2`, a non-scalar
endomorphism `f` with `f² - t f + q = 0` has trace `t` and determinant `q`. -/
theorem trace_det_of_quadratic (b : Module.Basis (Fin 2) R T) (f : T →ₗ[R] T) (t q : R)
    (hf : f * f - t • f + q • (1 : T →ₗ[R] T) = 0)
    (hns : ∀ c : R, f ≠ c • (1 : T →ₗ[R] T)) :
    LinearMap.trace R T f = t ∧ LinearMap.det f = q := by
  have hA : LinearMap.toMatrix b b f * LinearMap.toMatrix b b f -
      t • LinearMap.toMatrix b b f + q • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
    have h := congrArg (LinearMap.toMatrix b b) hf
    rwa [map_add, map_sub, map_smul, map_smul, LinearMap.toMatrix_mul, LinearMap.toMatrix_one,
      map_zero] at h
  have hns' : ∀ c : R, LinearMap.toMatrix b b f ≠ c • (1 : Matrix (Fin 2) (Fin 2) R) := by
    intro c hc
    apply hns c
    apply (LinearMap.toMatrix b b).injective
    rw [hc, map_smul, LinearMap.toMatrix_one]
  obtain ⟨h1, h2⟩ := fin_two_trace_det_of_quadratic _ t q hA hns'
  refine ⟨?_, ?_⟩
  · rw [LinearMap.trace_eq_matrix_trace R b, h1]
  · rw [← LinearMap.det_toMatrix b, h2]

end ZInQ.Contrib.OneProof.Ms7HK
