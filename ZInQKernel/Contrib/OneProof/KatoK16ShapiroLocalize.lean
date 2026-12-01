module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Defs

/-!
# Injectivity of the (K16) cone map after localization (lane L2c)

Source: manuscript excerpt `tex-6826-7400.txt`, ¶8 at 7258–7268: the cone (K16) is
`[W_q ⊗ A →(1 - σ_q⁻¹ Fr_{W_q}) W_q ⊗ A]`, "Its determinant `D_q` is nonzero ... The map is
injective even after localization at a prime dividing `D_q`; it is not being reduced modulo
that prime. Thus the cone contributes only degree-two length `v_𝔭(D_q)`."

Abstractly: `M` is a finite free module over a domain `A` and `φ : M →ₗ[A] M`.
* `injective_iff_det_ne_zero`: `φ` is injective iff `det φ ≠ 0`.
* `baseChange_injective_of_det_ne_zero`: if `det φ ≠ 0`, then for every domain `R` with an
  injective structure map `A → R`, `R ⊗ φ` is injective and `det (R ⊗ φ) = D` (the image of
  `det φ`) is nonzero. This applies to every localization `A_𝔭` at a prime `𝔭`, in particular to
  a prime containing `D = det φ` (`localization_injective_of_det_ne_zero`): injectivity does not
  depend on `D` being a unit at `𝔭`.
* `k16ConeLocalized`: the family packaging for the receiver `appE_K2_of_cone` (module
  `ZInQKernel/Contrib/OneProof/RC/AppE/K2Length.lean`): `W q := A_𝔭 ⊗ W_q` is finite free over
  `A_𝔭`, `φ q := A_𝔭 ⊗ φ_q` is injective, and `D_q := LinearMap.det (φ q)` is the image of
  `det φ_q`.
-/

universe u v w

@[expose] public section

namespace ZInQ.Manuscript.RC.K16Shapiro

open Module

section Det

variable {A : Type u} [CommRing A] [IsDomain A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Free A M] [Module.Finite A M]

/-- Over a domain, an endomorphism of a finite free module is injective iff its determinant is
nonzero. -/
theorem injective_iff_det_ne_zero (φ : M →ₗ[A] M) :
    Function.Injective φ ↔ LinearMap.det φ ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis A M
  have hrepr : ∀ x : M, (LinearMap.toMatrix b b φ).mulVec (b.repr x) = b.repr (φ x) :=
    fun x => LinearMap.toMatrix_mulVec_repr b b φ x
  rw [← LinearMap.det_toMatrix b, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro hinj ⟨v, hv0, hv⟩
    apply hv0
    have h1 : φ (b.equivFun.symm v) = 0 := by
      apply b.equivFun.injective
      rw [map_zero, Basis.equivFun_apply, ← hrepr]
      have h2 : (b.repr (b.equivFun.symm v) : _ → A) = v := by
        rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      rw [h2, hv]
    have h3 : b.equivFun.symm v = 0 := hinj (h1.trans (map_zero φ).symm)
    rw [← b.equivFun.apply_symm_apply v, h3, map_zero]
  · intro hno
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    by_contra hx0
    apply hno
    refine ⟨b.repr x, ?_, ?_⟩
    · intro h
      apply hx0
      apply b.repr.injective
      rw [map_zero]
      exact DFunLike.coe_injective (h.trans rfl)
    · rw [hrepr, hx, map_zero]
      rfl

omit [IsDomain A] in
/-- If `det φ ≠ 0`, then `φ` stays injective after base change to any domain `R` with injective
structure map, and its determinant there is the image of `det φ`, still nonzero. -/
theorem baseChange_injective_of_det_ne_zero (R : Type w) [CommRing R] [IsDomain R] [Algebra A R]
    (hR : Function.Injective (algebraMap A R)) (φ : M →ₗ[A] M) (hφ : LinearMap.det φ ≠ 0) :
    Function.Injective (φ.baseChange R) ∧
      LinearMap.det (φ.baseChange R) = algebraMap A R (LinearMap.det φ) ∧
      LinearMap.det (φ.baseChange R) ≠ 0 := by
  have hdet : LinearMap.det (φ.baseChange R) = algebraMap A R (LinearMap.det φ) :=
    LinearMap.det_baseChange φ
  have hne : LinearMap.det (φ.baseChange R) ≠ 0 := by
    rw [hdet]
    exact (map_ne_zero_iff _ hR).mpr hφ
  exact ⟨(injective_iff_det_ne_zero _).mpr hne, hdet, hne⟩

/-- **L2c.** If `det φ ≠ 0`, then `φ` is injective after localization at *every* prime `𝔭`,
including the primes containing `det φ`; the localized determinant is the image of `det φ`. -/
theorem localization_injective_of_det_ne_zero (𝔭 : Ideal A) [𝔭.IsPrime] (φ : M →ₗ[A] M)
    (hφ : LinearMap.det φ ≠ 0) :
    Function.Injective (φ.baseChange (Localization.AtPrime 𝔭)) ∧
      LinearMap.det (φ.baseChange (Localization.AtPrime 𝔭)) =
        algebraMap A (Localization.AtPrime 𝔭) (LinearMap.det φ) ∧
      LinearMap.det (φ.baseChange (Localization.AtPrime 𝔭)) ≠ 0 :=
  baseChange_injective_of_det_ne_zero _
    (IsLocalization.injective (Localization.AtPrime 𝔭) (Ideal.primeCompl_le_nonZeroDivisors 𝔭))
    φ hφ

end Det

section Package

variable {A : Type u} [CommRing A] [IsDomain A]
variable {ι : Type*} {W : ι → Type v} [∀ q, AddCommGroup (W q)] [∀ q, Module A (W q)]
variable [∀ q, Module.Free A (W q)] [∀ q, Module.Finite A (W q)]

/-- The localized (K16) cone data at a prime `𝔭`, in the shape consumed by `appE_K2_of_cone`:
`W q ↦ A_𝔭 ⊗ W_q` (finite free over `A_𝔭`), `φ q ↦ A_𝔭 ⊗ φ_q` injective, and
`D_q = LinearMap.det (A_𝔭 ⊗ φ_q)` equal to the image of `det φ_q`. -/
theorem k16ConeLocalized (𝔭 : Ideal A) [𝔭.IsPrime] (φ : ∀ q, W q →ₗ[A] W q)
    (hφ : ∀ q, LinearMap.det (φ q) ≠ 0) :
    (∀ q, Function.Injective ((φ q).baseChange (Localization.AtPrime 𝔭))) ∧
      ∀ q, LinearMap.det ((φ q).baseChange (Localization.AtPrime 𝔭)) =
        algebraMap A (Localization.AtPrime 𝔭) (LinearMap.det (φ q)) :=
  ⟨fun q => (localization_injective_of_det_ne_zero 𝔭 (φ q) (hφ q)).1,
    fun q => (localization_injective_of_det_ne_zero 𝔭 (φ q) (hφ q)).2.1⟩

end Package

end ZInQ.Manuscript.RC.K16Shapiro
