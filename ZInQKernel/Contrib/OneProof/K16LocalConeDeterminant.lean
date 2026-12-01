import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# K16 lane L4a: the determinant of the local cone at a good prime

Manuscript (Deicyde/diophantine-z-q, commit fd94625, tex line numbers):

* (K9), tex 7012–7019: the Euler factor at a good prime `q` is
  `E_q(χ) = 1 - (a_q χ(q) / q) σ_q⁻¹ + (1/q) σ_q⁻²`, and "In Kato 13.1 the polynomial is
  `P_q(X) = det(1 - Fr_q X | Tχ)` and the norm factor is `P_q(q⁻¹ σ_q⁻¹)`, exactly (K9)."
* (K16), tex 7258–7262: the rational cone is `[W_q ⊗ A --(1 - σ_q⁻¹ Fr_{W_q})--> W_q ⊗ A]`,
  `W_q = H¹(I_q, Vχ)`, and its determinant is `D_q = det(1 - σ_q⁻¹ Fr_{W_q})`.
* ¶8, tex 7272–7273: at a good inactive prime `W_q = Vχ(-1)`, so `D_q = E_q(χ)`.

## Conventions (read off (K9), (K16) and the repository file `Kato.lean`)

* `σ_q` is the **arithmetic** Frobenius of `q` in `Gal(ℚ(ζ_m)/ℚ) ≅ (ℤ/m)ˣ` (`ζ ↦ ζ^q`); this is
  the repository's `frobUnit m q`. The group-ring variable enters through `σ_q⁻¹`, exactly as in
  the repository's `eulerFactor P ℓinv σ = ∑ c_i ℓinv^i [σ⁻¹ ^ i] = P(ℓ⁻¹ σ⁻¹)`.
* `Fr = Fr_q` acting on `V = V₂E` (homological Tate module) is the arithmetic Frobenius, whose
  characteristic polynomial is `X² - a_q X + q`; the repository's
  `katoP E q = 1 - a_q t + q t² = det(1 - Fr_q t | T₂E)` is its reversed polynomial.
* The Tate twist `(-1)` multiplies the arithmetic Frobenius by `χ_cyc(Fr_q)⁻¹ = q⁻¹`, and the
  twist by the Dirichlet character `χ` multiplies it by `χ(Fr_q) = χ(q) ∈ {±1}`. So on
  `W_q = Vχ(-1)` the Frobenius is `χ(q) q⁻¹ Fr`, and
  `D_q = det(1 - σ⁻¹ χ(q) q⁻¹ Fr | V) = 1 - a χ(q) q⁻¹ σ⁻¹ + q χ(q)² q⁻² σ⁻²`, which is (K9)
  because `χ(q)² = 1`.
* These conventions are forced: with the geometric Frobenius `Fr⁻¹` on `V`, the Frobenius of
  `V(-1)` has eigenvalues `q/α = β` and `q/β = α`, so `det(1 - σ⁻¹ F | V(-1))` would be
  `1 - a σ⁻¹ + q σ⁻²`, which is not (K9).

In the repository convention, `E_q(χ)` is therefore `eulerFactor (katoP E q) (χ(q) · q⁻¹) σ_q`,
equivalently `eulerFactor P_χ (q⁻¹) σ_q` for the twisted polynomial `P_χ = 1 - a χ(q) t + q t²`
(`katoP` with `a_q` replaced by `a_q χ(q)`); for trivial `χ` it is literally
`eulerFactor (katoP E q) (invNat _ q) σ_q`.

All statements below are Mathlib-only; nothing from the repository is imported.
-/

universe u v w x

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open Polynomial

/-! ### Local restatements of repository definitions -/

/-- Restated from the repository's `eulerFactor` (file `Kato.lean`, namespace
`ZInQ.Manuscript.RC.PrintsArith`), unchanged in body: `P(ℓ⁻¹ σ⁻¹) ∈ O[G]` for
`P = ∑ c_i t^i ∈ O[t]`, i.e. `∑ c_i ℓ^{-i} [σ^{-i}]`. -/
def eulerFactorL4 {O : Type u} {G : Type v} [CommRing O] [CommGroup G] (P : Polynomial O)
    (ℓinv : O) (σ : G) : MonoidAlgebra O G :=
  ∑ i ∈ P.support, MonoidAlgebra.single (σ⁻¹ ^ i) (P.coeff i * ℓinv ^ i)

open Classical in
/-- Restated from the repository's `invNat` (file `Kato.lean`), unchanged in body:
`ℓ⁻¹ ∈ O` when `ℓ` is a unit of `O` (junk value `0` otherwise). -/
def invNatL4 (O : Type u) [CommRing O] (ℓ : ℕ) : O :=
  if h : IsUnit (ℓ : O) then ↑h.unit⁻¹ else 0

/-- Restated from the repository's `katoP` (file `Kato.lean`) with the coefficient ring `ℤ_[2]`
generalised to `O` and the integer `E.LFunction ℓ` (the trace `a_ℓ`) abstracted to `a`:
`1 - a t + ℓ t²`. The repository's `katoP E ℓ` is `katoPL4 ℤ_[2] (E.LFunction ℓ) ℓ` with the
same casts. -/
def katoPL4 (O : Type u) [CommRing O] (a : ℤ) (ℓ : ℕ) : Polynomial O :=
  1 - Polynomial.C ((a : ℤ) : O) * Polynomial.X + Polynomial.C (ℓ : O) * Polynomial.X ^ 2

/-- The reversed characteristic polynomial `1 - a t + q t²` of an endomorphism with
characteristic polynomial `X² - a X + q`, for arbitrary ring elements `a q`. -/
def revCharPoly {O : Type u} [CommRing O] (a q : O) : Polynomial O :=
  1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2

theorem katoPL4_eq_revCharPoly (O : Type u) [CommRing O] (a : ℤ) (ℓ : ℕ) :
    katoPL4 O a ℓ = revCharPoly ((a : ℤ) : O) (ℓ : O) := rfl

theorem natCast_mul_invNatL4 {O : Type u} [CommRing O] {ℓ : ℕ} (h : IsUnit (ℓ : O)) :
    (ℓ : O) * invNatL4 O ℓ = 1 := by
  simp only [invNatL4, h, ↓reduceDIte]
  exact h.mul_val_inv

/-- The repository's Euler factor is the evaluation of `P` at `ℓinv · [σ⁻¹]`. -/
theorem eulerFactorL4_eq_aeval {O : Type u} {G : Type v} [CommRing O] [CommGroup G]
    (P : Polynomial O) (ℓinv : O) (σ : G) :
    eulerFactorL4 P ℓinv σ = Polynomial.aeval (MonoidAlgebra.single σ⁻¹ ℓinv) P := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidAlgebra.single_pow, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
    MonoidAlgebra.single_mul_single, one_mul, Algebra.algebraMap_self, RingHom.id_apply]

theorem aeval_revCharPoly {O : Type u} {B : Type v} [CommRing O] [CommRing B] [Algebra O B]
    (a q : O) (t : B) :
    Polynomial.aeval t (revCharPoly a q) = 1 - algebraMap O B a * t + algebraMap O B q * t ^ 2 := by
  simp [revCharPoly]

/-! ### The determinant identity -/

/-- `det(1 - t N) = 1 - t tr N + t² det N` for a `2 × 2` matrix. -/
theorem det_one_sub_smul_fin_two {B : Type u} [CommRing B] (N : Matrix (Fin 2) (Fin 2) B)
    (t : B) : (1 - t • N).det = 1 - t * N.trace + t ^ 2 * N.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- Trace and determinant of a `2 × 2` matrix from its characteristic polynomial. -/
theorem trace_det_of_charpoly {R : Type u} [CommRing R] [Nontrivial R]
    (N : Matrix (Fin 2) (Fin 2) R) (a q : R) (h : N.charpoly = X ^ 2 - C a * X + C q) :
    N.trace = a ∧ N.det = q := by
  rw [Matrix.charpoly_fin_two] at h
  have h1 := congrArg (fun p : Polynomial R => p.coeff 1) h
  have h0 := congrArg (fun p : Polynomial R => p.coeff 0) h
  simp [coeff_X, coeff_C] at h1 h0
  exact ⟨h1, h0⟩

section Determinant

variable {R : Type u} [CommRing R] [Nontrivial R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]
variable {B : Type w} [CommRing B] [Algebra R B]

/-- **L4a, base-changed form.** Let `Fr` be an endomorphism of a free rank-two `R`-module with
characteristic polynomial `X² - a X + q`. For every commutative `R`-algebra `B` and every
`t ∈ B`, `det_B(1 - t · Fr_B) = 1 - a t + q t²`, i.e. the reversed characteristic polynomial
evaluated at `t`. -/
theorem det_one_sub_smul_baseChange (b : Module.Basis (Fin 2) R V) (Fr : V →ₗ[R] V) (a q : R)
    (h : Fr.charpoly = X ^ 2 - C a * X + C q) (t : B) :
    LinearMap.det (1 - t • Fr.baseChange B) =
      1 - algebraMap R B a * t + algebraMap R B q * t ^ 2 := by
  obtain ⟨htr, hdet⟩ := trace_det_of_charpoly (LinearMap.toMatrix b b Fr) a q
    (by rw [LinearMap.charpoly_toMatrix]; exact h)
  have hm := map_sub (LinearMap.toMatrix (Algebra.TensorProduct.basis B b)
    (Algebra.TensorProduct.basis B b)) (1 : Module.End B (TensorProduct R B V))
    (t • Fr.baseChange B)
  rw [LinearMap.toMatrix_one, LinearEquiv.map_smul, LinearMap.toMatrix_baseChange] at hm
  rw [← LinearMap.det_toMatrix (Algebra.TensorProduct.basis B b), hm,
    det_one_sub_smul_fin_two]
  have hd : ((LinearMap.toMatrix b b Fr).map (algebraMap R B)).det = algebraMap R B q := by
    rw [← hdet]
    exact (RingHom.map_det _ _).symm
  have ht : ((LinearMap.toMatrix b b Fr).map (algebraMap R B)).trace = algebraMap R B a := by
    rw [← htr, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp
  rw [hd, ht]
  ring

/-- **L4a, polynomial form.** `det_B(1 - t · Fr_B) = P(t)` for the reversed characteristic
polynomial `P = 1 - a t + q t²`. -/
theorem det_one_sub_smul_baseChange_eq_aeval (b : Module.Basis (Fin 2) R V) (Fr : V →ₗ[R] V)
    (a q : R) (h : Fr.charpoly = X ^ 2 - C a * X + C q) (t : B) :
    LinearMap.det (1 - t • Fr.baseChange B) = Polynomial.aeval t (revCharPoly a q) := by
  rw [aeval_revCharPoly, det_one_sub_smul_baseChange b Fr a q h t]

variable {G : Type x} [CommGroup G]

/-- **L4a in the group ring.** For `σ ∈ G` and `qinv ∈ R`, the determinant of
`1 - σ⁻¹ qinv Fr` on `R[G] ⊗ V` is the repository-style Euler factor
`eulerFactor (1 - a t + q t²) qinv σ`. No invertibility is needed for this form. -/
theorem det_eq_eulerFactorL4 (b : Module.Basis (Fin 2) R V) (Fr : V →ₗ[R] V) (a q : R)
    (h : Fr.charpoly = X ^ 2 - C a * X + C q) (qinv : R) (σ : G) :
    LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ qinv • Fr.baseChange (MonoidAlgebra R G)) =
      eulerFactorL4 (revCharPoly a q) qinv σ := by
  rw [eulerFactorL4_eq_aeval, det_one_sub_smul_baseChange_eq_aeval b Fr a q h]

/-- **L4a, explicit form.** If `q · qinv = 1` then
`det(1 - σ⁻¹ q⁻¹ Fr | R[G] ⊗ V) = 1 - (a/q) σ⁻¹ + (1/q) σ⁻²`; this is the determinant on
`V(-1)`. -/
theorem det_eq_explicit (b : Module.Basis (Fin 2) R V) (Fr : V →ₗ[R] V) (a q : R)
    (h : Fr.charpoly = X ^ 2 - C a * X + C q) (qinv : R) (hq : q * qinv = 1) (σ : G) :
    LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ qinv • Fr.baseChange (MonoidAlgebra R G)) =
      1 - MonoidAlgebra.single σ⁻¹ (a * qinv) + MonoidAlgebra.single (σ⁻¹ ^ 2) qinv := by
  rw [det_one_sub_smul_baseChange b Fr a q h]
  simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_mul]
  congr 2
  rw [pow_two, ← mul_assoc, hq, one_mul]

/-- **L4a in the repository's convention** (`eulerFactor (katoP E q) (invNat _ q) σ`, with
`katoP E q = katoPL4 ℤ_[2] (E.LFunction q) q`): if `Fr` has characteristic polynomial
`X² - a X + q` with `a : ℤ`, `q : ℕ`, then `det(1 - σ⁻¹ q⁻¹ Fr) = eulerFactor (katoP) (q⁻¹) σ`. -/
theorem det_eq_eulerFactorL4_katoPL4 (b : Module.Basis (Fin 2) R V) (Fr : V →ₗ[R] V) (a : ℤ)
    (q : ℕ) (h : Fr.charpoly = X ^ 2 - C ((a : ℤ) : R) * X + C (q : R)) (σ : G) :
    LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (invNatL4 R q) •
        Fr.baseChange (MonoidAlgebra R G)) =
      eulerFactorL4 (katoPL4 R a q) (invNatL4 R q) σ := by
  rw [katoPL4_eq_revCharPoly]
  exact det_eq_eulerFactorL4 b Fr _ _ h _ σ

end Determinant

end ZInQ.Contrib.K16LocalCone
