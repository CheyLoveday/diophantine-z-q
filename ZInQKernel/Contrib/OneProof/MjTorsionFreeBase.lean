import ZInQKernel.Contrib.OneProof.IwasawaLimitK16Glue
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Basic

/-! # Torsion-freeness of `R ⊗ H` over a discrete valuation ring

Let `O → R` be a flat algebra with `R` a discrete valuation ring in which `2` is a unit, and `H`
an `O`-module. If some `a ∈ O` maps to a uniformizer of `R` and the `a`-torsion of `H` is
killed by a power of `2`, then `R ⊗[O] H` is torsion-free.

* `pow_smul_eq_zero_imp` and `noZeroSMulDivisors_of_uniformizer`: over a DVR, no
  `ϖ`-torsion for a uniformizer `ϖ` gives `NoZeroSMulDivisors`.
* `baseChange_smul_eq_zero_imp`: for `R` flat over `O`, the `a`-torsion of `R ⊗ H` is the
  image of `R ⊗ H[a]` (exactness of `0 → H[a] → H →a H` after `R ⊗ −`).
* `tensor_eq_zero_of_smul`: `R ⊗ N = 0` if `N` is killed by `b` and `b` is a unit in `R`.
* **`noZeroSMulDivisors_baseChange`**: the combination.
* **`mj_noZeroSMulDivisors`**: the instance for `R ⊗[O] T.limHj1`, the `Mj` field of the (K16)
  cone `K16ConeData.ofLimitsR` (whose `Mj` is `R ⊗[O] T.limHj1` by definition), given that
  every `a`-torsion compatible family of `H¹(Y, j_*F_k)` is killed by `2^k`.
-/

universe u v

open TensorProduct

noncomputable section

namespace ZInQ.Contrib.MjTorsionFree

section DVR

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- No `ϖ`-torsion implies no `ϖⁿ`-torsion. -/
lemma pow_smul_eq_zero_imp {ϖ : R} (h : ∀ m : M, ϖ • m = 0 → m = 0) :
    ∀ (n : ℕ) (m : M), ϖ ^ n • m = 0 → m = 0 := by
  intro n
  induction n with
  | zero => intro m hm; rwa [pow_zero, one_smul] at hm
  | succ n ih =>
    intro m hm
    rw [pow_succ, mul_smul] at hm
    exact h m (ih _ hm)

/-- **Over a DVR, no torsion for a uniformizer gives `NoZeroSMulDivisors`.** -/
theorem noZeroSMulDivisors_of_uniformizer [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) (h : ∀ m : M, ϖ • m = 0 → m = 0) : NoZeroSMulDivisors R M := by
  refine ⟨fun {r m} hrm => ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  obtain ⟨n, ⟨w, hw⟩⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hϖ
  apply pow_smul_eq_zero_imp h n m
  rw [← hw, mul_comm, mul_smul, hrm, smul_zero]

end DVR

section Flat

variable {O : Type*} [CommRing O] {R : Type*} [CommRing R] [Algebra O R]
  {H : Type*} [AddCommGroup H] [Module O H]

/-- Multiplication by `a` on `H`. -/
def smulMap (a : O) : H →ₗ[O] H := a • LinearMap.id

omit [Algebra O R] in
lemma lTensor_smulMap_apply [Algebra O R] (a : O) (x : R ⊗[O] H) :
    (smulMap a).lTensor R x = algebraMap O R a • x := by
  rw [smulMap, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply,
    LinearMap.id_apply, algebraMap_smul]

variable [Module.Flat O R]

/-- **Flat base change of `a`-torsion**: if `R ⊗ H[a] = 0`, then `R ⊗ H` has no
`a`-torsion. -/
theorem baseChange_smul_eq_zero_imp (a : O)
    (hH : ∀ z : R ⊗[O] LinearMap.ker (smulMap (H := H) a), z = 0) (x : R ⊗[O] H)
    (hx : algebraMap O R a • x = 0) : x = 0 := by
  have hex : Function.Exact (LinearMap.ker (smulMap (H := H) a)).subtype (smulMap a) :=
    LinearMap.exact_subtype_ker_map _
  have hex' := Module.Flat.lTensor_exact R hex
  obtain ⟨z, hz⟩ := (hex' x).1 (by rw [lTensor_smulMap_apply, hx])
  rw [← hz, hH z, map_zero]

omit [Module.Flat O R] in
/-- `R ⊗ N = 0` if `N` is killed by `b ∈ O` and `b` is a unit in `R`. -/
theorem tensor_eq_zero_of_smul {N : Type*} [AddCommGroup N] [Module O N] (b : O)
    (hb : IsUnit (algebraMap O R b)) (hN : ∀ n : N, b • n = 0) (z : R ⊗[O] N) : z = 0 := by
  have hz : algebraMap O R b • z = 0 := by
    rw [algebraMap_smul]
    induction z using TensorProduct.inductionOn with
    | tmul r n => rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hN, TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  obtain ⟨u, hu⟩ := hb
  rw [← one_smul R z, ← u.inv_mul, mul_smul, hu, hz, smul_zero]

/-- **Torsion-freeness of `R ⊗ H`**: `R` a DVR flat over `O` with `2` a unit, `a ∈ O` mapping
to a uniformizer, and the `a`-torsion of `H` killed by `2^k`. -/
theorem noZeroSMulDivisors_baseChange [IsDomain R] [IsDiscreteValuationRing R] (a : O)
    (ha : Irreducible (algebraMap O R a)) (h2 : IsUnit (2 : R)) (k : ℕ)
    (hH : ∀ h : H, a • h = 0 → (2 : O) ^ k • h = 0) : NoZeroSMulDivisors R (R ⊗[O] H) := by
  apply noZeroSMulDivisors_of_uniformizer ha
  intro x hx
  refine baseChange_smul_eq_zero_imp a (fun z => ?_) x hx
  refine tensor_eq_zero_of_smul ((2 : O) ^ k) ?_ (fun n => Subtype.ext (hH n.1 n.2)) z
  rw [map_pow, map_ofNat]
  exact h2.pow k

end Flat

section Tower

open ZInQ.Manuscript.RC.IwasawaLimit

/-- Levelwise torsion statements pass to `seqLim`. -/
lemma seqLim_smul_eq_zero {O : Type*} [CommRing O] {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module O (A n)] (p : ∀ n, A (n + 1) →ₗ[O] A n) (a b : O)
    (hT : ∀ x : ∀ n, A n, (∀ n, p n (x (n + 1)) = x n) → (∀ n, a • x n = 0) →
      ∀ n, b • x n = 0)
    (h : seqLim p) (hh : a • h = 0) : b • h = 0 := by
  have hx : ∀ n, p n ((h : ∀ n, A n) (n + 1)) = (h : ∀ n, A n) n := (mem_seqLim p).1 h.2
  have ha : ∀ n, a • (h : ∀ n, A n) n = 0 := fun n =>
    congrFun (congrArg (fun y : seqLim p => (y : ∀ n, A n)) hh) n
  exact Subtype.ext (funext fun n => hT _ hx ha n)

variable {O : Type u} [CommRing O] (R : Type*) [CommRing R] [Algebra O R] [Module.Flat O R]
  [IsDomain R] [IsDiscreteValuationRing R]

/-- **Torsion-freeness of `Mj = R ⊗[O] lim_k H¹(Y, j_*F_k)`** (the `Mj` field of
`K16ConeData.ofLimitsR R T …`, which is `R ⊗[O] T.limHj1` by definition): if `a ∈ O` maps to
a uniformizer of `R`, `2` is a unit in `R`, and every compatible family `x` with `a • x_k = 0`
for all `k` satisfies `2^N • x_k = 0` for all `k`. -/
theorem mj_noZeroSMulDivisors (T : K16Tower.{u, v} O) (a : O)
    (ha : Irreducible (algebraMap O R a)) (h2 : IsUnit (2 : R)) (N : ℕ)
    (hT : ∀ x : ∀ k, (T.E k).Hj1, (∀ k, (T.pHj1 k) (x (k + 1)) = x k) →
      (∀ k, a • x k = 0) → ∀ k, (2 : O) ^ N • x k = 0) :
    NoZeroSMulDivisors R (R ⊗[O] T.limHj1) :=
  noZeroSMulDivisors_baseChange (H := T.limHj1) a ha h2 N
    (seqLim_smul_eq_zero (A := fun k => (T.E k).Hj1) T.pHj1 a _ hT)

end Tower

end ZInQ.Contrib.MjTorsionFree
