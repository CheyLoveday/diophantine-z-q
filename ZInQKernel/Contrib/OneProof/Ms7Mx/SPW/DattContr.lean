import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.LocalTame

/-!
# S2-datT: the Frobenius contraction at a moving place

Manuscript `diophantine_zq.tex`, tex 3763–3766 (the moving place at `(t)`): with an Iwasawa triple
`(φ, σ, P)` at `v`, `σ` acting by a scalar `c`, `φ σ φ⁻¹ = σ^q` and Cayley–Hamilton
`φ² − t φ + n = 0` on the module, the adjugates of `φ − 1` and of `φ − S_q`, `S_q = Σ_{i<q} c^i`,
give a local contraction with constant `(S_q² − S_q t + n)(1 − t + n)`.

* `Datt.adjS`, `Datt.adjS_left`, `Datt.adjS_right` (definition, PROVED): the adjugate
  `(t − S) − φ` of `φ − S` under Cayley–Hamilton;
* `Datt.ev1_pow_of_scalar` (PROVED): `f(σ^n) = (Σ_{i<n} c^i) f(σ)` for a cocycle;
* **`Datt.frobContractionC`** (definition): the contraction.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.SPW.A3i

variable {k : Type} [CommRing k] {G : Type} [Group G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

namespace Datt

/-- The action of `g` as a `k`-linear map. Definition. -/
abbrev actL (g : G) : M →ₗ[k] M := DistribSMul.toLinearMap k M g

/-- **The adjugate of `φ − S`** under Cayley–Hamilton: `(t − S) − φ`. Definition. -/
def adjS (φ : G) (t S : k) : M →ₗ[k] M := (t - S) • LinearMap.id - actL φ

/-- `adj (φ m − S m) = (S² − S t + n) m`. PROVED. -/
theorem adjS_left (φ : G) (t n S : k) (hF : ∀ m : M, φ • φ • m - t • φ • m + n • m = 0)
    (m : M) : adjS φ t S (φ • m - S • m) = (S ^ 2 - S * t + n) • m := by
  have h := hF m
  simp only [adjS, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    DistribSMul.toLinearMap_apply, smul_sub]
  rw [smul_comm φ S m]
  generalize φ • m = x at h ⊢
  generalize φ • x = y at h ⊢
  linear_combination (norm := module) (-1 : k) • h

/-- `φ (adj m) − S (adj m) = (S² − S t + n) m`. PROVED. -/
theorem adjS_right (φ : G) (t n S : k) (hF : ∀ m : M, φ • φ • m - t • φ • m + n • m = 0)
    (m : M) : φ • adjS φ t S m - S • adjS φ t S m = (S ^ 2 - S * t + n) • m := by
  have h := hF m
  simp only [adjS, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    DistribSMul.toLinearMap_apply, smul_sub]
  rw [smul_comm φ (t - S) m]
  generalize φ • m = x at h ⊢
  generalize φ • x = y at h ⊢
  linear_combination (norm := module) (-1 : k) • h

end Datt

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
  [ContinuousSMul G M]

namespace Datt

/-- **`f(σ^n) = (Σ_{i<n} c^i) f(σ)`** for a `1`-cocycle, when `σ` acts by the scalar `c`.
PROVED. -/
theorem ev1_pow_of_scalar (f : (cx k G M).X 1) (hf : (cx k G M).d 1 2 rfl f = 0) (σ : G) (c : k)
    (hc : ∀ m : M, σ • m = c • m) :
    ∀ n : ℕ, ev1 f (σ ^ n) = (∑ i ∈ Finset.range n, c ^ i) • ev1 f σ
  | 0 => by rw [pow_zero, ev1_one f hf, Finset.sum_range_zero, zero_smul]
  | n + 1 => by
    rw [pow_succ', ev1_mul f hf, ev1_pow_of_scalar f hf σ c hc n, hc, smul_smul,
      Finset.sum_range_succ', pow_zero, add_smul, one_smul, Finset.mul_sum, add_comm]
    simp only [pow_succ']

variable [DiscreteTopology M]

/-- **The Frobenius contraction at a moving place** (tex 3763–3766): with `φ, σ, I, P, q` as in
`frobContraction`, `σ` acting by the scalar `c` and Cayley–Hamilton `φ² − t φ + n = 0`,
`h¹ f = β'' • (adj₁ (f φ))` with `β = 1 − t + n` and `β'' = S² − S t + n`, `S = Σ_{i<q} c^i`, is a
local contraction with constant `β'' β`. Definition. -/
def frobContractionC (φ σ : G) (I P : Subgroup G) (q : ℕ)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hI : I ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure) (hrel : φ * σ * φ⁻¹ = σ ^ q)
    (hP : ∀ f : (cx k G M).X 1, (cx k G M).d 1 2 rfl f = 0 → ∀ g ∈ P, ev1 f g = 0)
    (c : k) (hc : ∀ m : M, σ • m = c • m) (t n : k)
    (hF : ∀ m : M, φ • φ • m - t • φ • m + n • m = 0) :
    LocalContraction G M
      (((∑ i ∈ Finset.range q, c ^ i) ^ 2 - (∑ i ∈ Finset.range q, c ^ i) * t + n) *
        (1 - t + n)) where
  h1 := ((∑ i ∈ Finset.range q, c ^ i) ^ 2 - (∑ i ∈ Finset.range q, c ^ i) * t + n) •
    (c0 ∘ₗ adjS φ t 1 ∘ₗ evL φ)
  hd0 m := by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change _ • c0 (adjS φ t 1 (ev1 ((cx k G M).d 0 1 rfl m) φ)) = _
    have h1 := adjS_left φ t n 1 hF (ev0 m)
    rw [one_smul, one_pow, one_mul] at h1
    rw [ev1_d0, h1, map_smul, smul_smul, c0_ev0]
  hd1 f hf := by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, d_one_sub]
    set S := ∑ i ∈ Finset.range q, c ^ i with hS
    set b := adjS φ t 1 (ev1 f φ) with hb
    change ((S ^ 2 - S * t + n) * (1 - t + n)) • f =
      (cx k G M).d 0 1 rfl ((S ^ 2 - S * t + n) • c0 b)
    set f' := (1 - t + n) • f - (cx k G M).d 0 1 rfl (c0 b) with hf'def
    have hf' : (cx k G M).d 1 2 rfl f' = 0 := by rw [d1_smul_sub_d0, hf, smul_zero]
    have ev' : ∀ g, ev1 f' g = (1 - t + n) • ev1 f g - (g • b - b) := fun g => by
      rw [hf'def, ev1_sub, ev1_smul, ev1_d0, ev0_c0]
    have hφ' : ev1 f' φ = 0 := by
      have h2 := adjS_right φ t n 1 hF (ev1 f φ)
      rw [one_smul, one_pow, one_mul] at h2
      rw [ev', hb, h2, sub_self]
    have hσq : ev1 f' (φ * σ * φ⁻¹) = φ • ev1 f' σ := by
      rw [ev1_mul f' hf', ev1_mul f' hf', ev1_inv f' hf', hφ', smul_zero, neg_zero, smul_zero,
        add_zero, zero_add]
    rw [hrel, ev1_pow_of_scalar f' hf' σ c hc q, ← hS] at hσq
    have hβσ : (S ^ 2 - S * t + n) • ev1 f' σ = 0 := by
      rw [← adjS_left φ t n S hF, ← hσq, sub_self, map_zero]
    have hf'' : (S ^ 2 - S * t + n) • f' = 0 := by
      refine eq_zero_of_gen ((S ^ 2 - S * t + n) • f') (by rw [map_smul, hf', smul_zero])
        hgen hI ?_ ?_ ?_
      · rw [ev1_smul, hφ', smul_zero]
      · rw [ev1_smul, hβσ]
      · intro g hg
        rw [ev1_smul, hP f' hf' g hg, smul_zero]
    rw [hf'def, smul_sub, sub_eq_zero, smul_smul] at hf''
    rw [hf'', map_smul]

end Datt

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
