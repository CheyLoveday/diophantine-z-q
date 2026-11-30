import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Rat

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): finitely many vanishing twisted `L`-values

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7210–7217):

> "Theorems 6.6 and 9.7 apply with the same `ξ, c, d_s`. Their smoothing factors are nonzero,
> since `c, d_s > 1` cannot be roots of unity. Theorem 13.5(2), p. 227, gives only finitely many
> zero `L`-values among characters supported on the fixed finite set `prime(2Nd)`."

This file holds the analytic bookkeeping of that sentence for an arbitrary function
`LS : Finset ℕ → (m : ℕ) → DirichletCharacter ℂ m → ℂ` (Kato's `L_S(f, χ, 1)`). All of it is
PROVED, Mathlib only.

* `KatoThm13_5_2 LS`: Kato's Theorem 13.5 (2), p. 227, at `k = 2` (quoted below), as a `Prop` on
  `LS`. The union over the levels `m` with the identification `Hom((ℤ/m)^×, ℂ^×) ⊂ Hom((ℤ/m′)^×, ℂ^×)`
  is the set of primitive characters. A character is identified with its primitive character.
* `smoothing_ne_zero`: `(c:ℂ)² − c · conj(χ(c)) ≠ 0` for an integer `c` with `|c| > 1`. Here
  `‖χ(c)‖ ≤ 1`, so `c` is not `conj χ(c)`.
* `finite_of_katoThm13_5_2`: let characters `chr i` be indexed injectively up to the
  identification, with levels supported in `S`. Then only finitely many `i` can have
  `L_S(f, chr i, 1) = 0`.
* `eq_zero_of_smul_eq`: the cancellation at the end of 9.7 + 6.6. If the `χ`-weighted sum vanishes
  and Theorem 6.6 writes it as `L · s · v` with `s ≠ 0` and `v ≠ 0`, then `L = 0`.
* `sum_smul_eq_zero_of_baseChange`: a weighted sum with coefficients in a number field `K` that
  vanishes after `K → F̄` vanishes after `K → ℂ` (the 2-adic and complex sides of 9.7 + 6.6).
-/

open ComplexConjugate

namespace ZInQ.Manuscript.RC.Even.AppE

/-- **Kato, Thm. 13.5 (2), p. 227** (PRINTED; verbatim from the page render): "(Rohrlich [Ro2]).
Assume k is even. Let S be a finite set of prime numbers. Then the set {χ ∈ ⋃_{m⩾1, prime(m)⊂S}
Hom((ℤ/m)^×, ℂ^×) ; L_S(f, χ, k/2) = 0} is finite. (When m | m′, we regard Hom((ℤ/m)^×, ℂ^×) ⊂
Hom((ℤ/m′)^×, ℂ^×).)" At `k = 2`, `k/2 = 1`, with `LS S m χ = L_S(f, χ, 1)`. Under the stated
identification, an element of the union is its primitive character `⟨conductor, primitive⟩`. -/
def KatoThm13_5_2 (LS : Finset ℕ → (m : ℕ) → DirichletCharacter ℂ m → ℂ) : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    {ψ : Σ m : ℕ, DirichletCharacter ℂ m | ∃ (m : ℕ) (χ : DirichletCharacter ℂ m), 1 ≤ m ∧
      m.primeFactors ⊆ S ∧ LS S m χ = 0 ∧ ψ = ⟨χ.conductor, χ.primitiveCharacter⟩}.Finite

/-- **The smoothing factors are nonzero** (PROVED; tex 7214: "since `c, d_s > 1` cannot be roots of
unity"). For an integer `c` with `|c| > 1` and any Dirichlet character `χ`,
`(c:ℂ)² − c · conj(χ(c)) ≠ 0`. -/
theorem smoothing_ne_zero {m : ℕ} (χ : DirichletCharacter ℂ m) {c : ℤ} (hc : 1 < |c|) :
    (c : ℂ) ^ 2 - c * conj (χ c) ≠ 0 := by
  have hc0 : (c : ℂ) ≠ 0 := by
    have : c ≠ 0 := by
      intro h
      rw [h, abs_zero] at hc
      exact absurd hc (by norm_num)
    exact_mod_cast this
  have hnorm : ‖conj (χ c)‖ ≤ 1 := by
    rw [Complex.norm_conj]
    exact DirichletCharacter.norm_le_one χ c
  have hcn : (1 : ℝ) < ‖(c : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast hc
  intro h
  have h' : (c : ℂ) * ((c : ℂ) - conj (χ c)) = 0 := by
    rw [← h]
    ring
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact hc0 h1
  · have : (c : ℂ) = conj (χ c) := sub_eq_zero.mp h1
    rw [this] at hcn
    linarith

/-- **Finitely many vanishing `L`-values among injectively indexed characters** (PROVED from
`KatoThm13_5_2`; tex 7215–7217). -/
theorem finite_of_katoThm13_5_2 {LS : Finset ℕ → (m : ℕ) → DirichletCharacter ℂ m → ℂ}
    (hK : KatoThm13_5_2 LS) {ι : Type*} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (chr : ι → Σ m : ℕ, DirichletCharacter ℂ m) (hpos : ∀ i, 1 ≤ (chr i).1)
    (hsupp : ∀ i, (chr i).1.primeFactors ⊆ S)
    (hinj : Function.Injective fun i =>
      (⟨(chr i).2.conductor, (chr i).2.primitiveCharacter⟩ : Σ m : ℕ, DirichletCharacter ℂ m))
    (P : ι → Prop) (hP : ∀ i, P i → LS S (chr i).1 (chr i).2 = 0) :
    {i | P i}.Finite := by
  refine ((hK S hS).preimage hinj.injOn).subset fun i hi => ?_
  exact ⟨(chr i).1, (chr i).2, hpos i, hsupp i, hP i hi, rfl⟩

/-- **The cancellation of 9.7 + 6.6** (PROVED). If the `χ`-weighted sum vanishes and
Theorem 6.6 writes it as `L • (s • v)` with `s ≠ 0` and `v ≠ 0` in a complex vector space, then
`L = 0`. -/
theorem eq_zero_of_smul_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {sumv v : V} {L s : ℂ}
    (h66 : sumv = L • (s • v)) (h0 : sumv = 0) (hs : s ≠ 0) (hv : v ≠ 0) : L = 0 := by
  rw [h0, smul_smul] at h66
  rcases smul_eq_zero.mp h66.symm with h | h
  · exact (mul_eq_zero.mp h).resolve_right hs
  · exact absurd h hv

/-- **Change of coefficient field for a vanishing weighted sum** (PROVED). Let `K` be a field with
embeddings `ιF : K → F̄` and `ιC : K → W`'s scalars. Suppose the `F̄`-weighted sum
`Σ ιF(a_b) ⊗ v_b` vanishes in `F̄ ⊗_ℚ V`. Then the same weights through `ιC` give a vanishing sum
`Σ ιC(a_b) • Φ(v_b)` for every `ℚ`-linear `Φ : V → W` into a complex vector space. The sum is the
image of one element of `K ⊗_ℚ V`, and `K ⊗_ℚ V → F̄ ⊗_ℚ V` is injective. -/
theorem sum_smul_eq_zero_of_baseChange {V : Type*} [AddCommGroup V] [Module ℚ V] {K : Type*}
    [Field K] [CharZero K] {Fb : Type*} [Field Fb] [CharZero Fb] (ιF : K →+* Fb) (ιC : K →+* ℂ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℚ W] [IsScalarTower ℚ ℂ W]
    {n : Type*} [Fintype n] (a : n → K) (v : n → V)
    (h : ∑ b, ιF (a b) • ((1 : Fb) ⊗ₜ[ℚ] v b) = 0) (Φ : V →ₗ[ℚ] W) :
    ∑ b, ιC (a b) • Φ (v b) = 0 := by
  let Y : TensorProduct ℚ K V := ∑ b, a b ⊗ₜ[ℚ] v b
  let jF : K →ₗ[ℚ] Fb :=
    { toFun := ιF
      map_add' := map_add ιF
      map_smul' := fun q k => map_rat_smul ιF q k }
  have hjF : Function.Injective jF := ιF.injective
  have _hflat : Module.Flat ℚ V := Module.Flat.of_free
  have hY : LinearMap.rTensor V jF Y = 0 := by
    rw [map_sum]
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  have hY0 : Y = 0 :=
    (Module.Flat.rTensor_preserves_injective_linearMap jF hjF) (hY.trans (map_zero _).symm)
  let ψ : TensorProduct ℚ K V →ₗ[ℚ] W :=
    TensorProduct.lift
      { toFun := fun k => (ιC k • Φ : V →ₗ[ℚ] W)
        map_add' := fun k k' => by
          ext x
          simp [add_smul]
        map_smul' := fun q k => by
          ext x
          simp only [LinearMap.smul_apply, RingHom.id_apply, map_rat_smul ιC, smul_assoc] }
  have hψ := congrArg ψ hY0
  rw [map_zero, map_sum] at hψ
  rw [← hψ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rfl

end ZInQ.Manuscript.RC.Even.AppE
