import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The fixed field of `Aut(Ω/k)` for a relatively algebraically closed `k`

If `Ω` is algebraically closed and `k ⊆ Ω` contains every element of `Ω` algebraic over `k`, then
an element of `Ω` fixed by every `k`-automorphism of `Ω` lies in `k`. For `x` outside `k` we choose
a transcendence basis of `Ω/k` through `x`, move `x ↦ x + 1` on the polynomial ring of the basis,
and extend to the algebraic closure `Ω` (`IsAlgClosure.equivOfEquiv`).

The case used later is `Ω = ℂ`, `k = ℚ̄ = algebraicClosure ℚ ℂ`: `ℂ^{Aut(ℂ/ℚ̄)} = ℚ̄`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open MvPolynomial

section General

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- The shift `X_{i₀} ↦ X_{i₀} + 1` (other variables fixed), an automorphism of the polynomial
ring. -/
def shiftAlgEquiv {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k :=
  AlgEquiv.ofAlgHom (aeval fun i => if i = i₀ then X i + 1 else X i)
    (aeval fun i => if i = i₀ then X i - 1 else X i)
    (by
      ext i
      by_cases h : i = i₀ <;> simp [h])
    (by
      ext i
      by_cases h : i = i₀ <;> simp [h])

theorem shiftAlgEquiv_X_self {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    shiftAlgEquiv (k := k) i₀ (X i₀) = X i₀ + 1 := by
  simp [shiftAlgEquiv]

/-- **A transcendental element is moved by some automorphism.** If `x ∈ Ω` is transcendental
over `k`, some `k`-automorphism of `Ω` sends `x` to `x + 1`. -/
theorem exists_algEquiv_apply_eq_add_one {x : Ω} (hx : Transcendental k x) :
    ∃ σ : Ω ≃ₐ[k] Ω, σ x = x + 1 := by
  classical
  have hind : AlgebraicIndepOn k id ({x} : Set Ω) := by
    rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set Ω))]
    exact hx
  obtain ⟨t, hxt, hv⟩ := exists_isTranscendenceBasis_superset hind
  let i₀ : t := ⟨x, hxt rfl⟩
  let A := Algebra.adjoin k (Set.range ((↑) : t → Ω))
  let e : A ≃ₐ[k] A :=
    hv.1.aevalEquiv.symm.trans ((shiftAlgEquiv i₀).trans hv.1.aevalEquiv)
  let _ : IsAlgClosure A Ω := ⟨inferInstance, hv.isAlgebraic⟩
  let σ₀ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have hσ₀ : ∀ a : A, σ₀ (algebraMap A Ω a) = algebraMap A Ω (e a) := fun a =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv a
  have hfix : ∀ c : k, σ₀ (algebraMap k Ω c) = algebraMap k Ω c := by
    intro c
    have h1 : algebraMap k Ω c = algebraMap A Ω (algebraMap k A c) := rfl
    rw [h1, hσ₀, e.commutes]
  refine ⟨AlgEquiv.ofRingEquiv (f := σ₀) hfix, ?_⟩
  have hX : (hv.1.aevalEquiv (X i₀) : Ω) = x := by
    simp [AlgebraicIndependent.aevalEquiv, i₀]
  have hX1 : (hv.1.aevalEquiv (X i₀ + 1) : Ω) = x + 1 := by
    rw [map_add, map_one, Subalgebra.coe_add, hX, Subalgebra.coe_one]
  have hxA : x = algebraMap A Ω (hv.1.aevalEquiv (X i₀)) := hX.symm
  change σ₀ x = x + 1
  rw [hxA, hσ₀]
  change ((e (hv.1.aevalEquiv (X i₀)) : A) : Ω) = _
  simp only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, shiftAlgEquiv_X_self]
  rw [← hxA]
  exact hX1

/-- **The fixed field of `Aut(Ω/k)`.** If every element of `Ω` algebraic over `k` lies in `k`,
then every element fixed by all `k`-automorphisms of `Ω` lies in `k`. -/
theorem mem_range_of_forall_algEquiv_apply_eq
    (hk : ∀ y : Ω, IsAlgebraic k y → y ∈ (algebraMap k Ω).range) {x : Ω}
    (hx : ∀ σ : Ω ≃ₐ[k] Ω, σ x = x) : x ∈ (algebraMap k Ω).range := by
  by_contra h
  have htr : Transcendental k x := fun ha => h (hk x ha)
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_add_one htr
  have h1 : x + 1 = x := hσ ▸ hx σ
  have : (1 : Ω) = 0 := by
    calc (1 : Ω) = (x + 1) - x := by ring
      _ = 0 := by rw [h1, sub_self]
  exact one_ne_zero this

end General

/-- `ℚ̄`, the algebraic numbers inside `ℂ` (the same field as `AppE.Qbar`). -/
abbrev QbarC : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- **`ℂ^{Aut(ℂ/ℚ̄)} = ℚ̄`.** A complex number fixed by every `ℚ̄`-automorphism of `ℂ` is algebraic
over `ℚ`. -/
theorem mem_qbar_of_forall_algEquiv_apply_eq {x : ℂ}
    (hx : ∀ σ : ℂ ≃ₐ[QbarC] ℂ, σ x = x) : x ∈ QbarC := by
  have hk : ∀ y : ℂ, IsAlgebraic QbarC y → y ∈ (algebraMap QbarC ℂ).range := by
    intro y hy
    have hyQ : IsAlgebraic ℚ y := hy.restrictScalars ℚ
    exact ⟨⟨y, mem_algebraicClosure_iff.mpr hyQ⟩, rfl⟩
  obtain ⟨c, hc⟩ := mem_range_of_forall_algEquiv_apply_eq hk hx
  rw [← hc]
  exact c.2

end ZInQ.Manuscript.RC.AppE.IW
