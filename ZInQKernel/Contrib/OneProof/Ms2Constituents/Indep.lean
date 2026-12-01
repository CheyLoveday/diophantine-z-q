import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Linear independence of sequences across coefficient fields

The three constituent models compare expansions with values in one number field `E ⊆ ℂ`: the
printed bases give their linear independence over `ℂ`, while the eigen-constituent system needs
it over the model's coefficient field `K` (a completion above two), reached through one embedding
`ι : E → K`. PROVED here:

* `linearIndependent_of_map` — independence after an embedding `E → L` implies independence
  over `E`;
* `linearIndependent_map_of_linearIndependent` — independence over `E` implies independence
  after any embedding `E → K` (write the coefficients in an `E`-basis of `K`);
* `linearIndependent_transfer` — the composite, from `ℂ` (or any field receiving `E`) to `K`.
-/

namespace ZInQ.Manuscript.RC.Ms2Constituents

variable {E L K : Type*} [Field E] [Field L] [Field K] {I X : Type*}

/-- **Independence descends along an embedding** (PROVED). -/
theorem linearIndependent_of_map (ι : E →+* L) (s : I → X → E)
    (h : LinearIndependent L (fun i x => ι (s i x))) : LinearIndependent E s := by
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro t g hg i hi
  have h0 := h t (fun i => ι (g i)) (by
    funext x
    have hx := congrFun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    rw [← map_zero ι, ← hx, map_sum]
    simp only [map_mul]) i hi
  exact (map_eq_zero ι).1 h0

/-- **Independence ascends along an embedding** (PROVED): write each coefficient in `K` in an
`E`-basis of `K` and apply independence over `E` coordinatewise. -/
theorem linearIndependent_map_of_linearIndependent (ι : E →+* K) (s : I → X → E)
    (h : LinearIndependent E s) : LinearIndependent K (fun i x => ι (s i x)) := by
  classical
  let _ : Algebra E K := ι.toAlgebra
  let b := Module.Basis.ofVectorSpace E K
  rw [linearIndependent_iff'] at h ⊢
  intro t c hc i hi
  have hx : ∀ x, ∑ j ∈ t, s j x • c j = 0 := by
    intro x
    have := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  have hcoord : ∀ k, ∑ j ∈ t, b.repr (c j) k • s j = 0 := by
    intro k
    funext x
    have := congrArg (fun v => b.repr v k) (hx x)
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hrep : b.repr (c i) = 0 := by
    ext k
    exact h t (fun j => b.repr (c j) k) (hcoord k) i hi
  simpa using hrep

/-- **Transfer of independence between two fields receiving `E`** (PROVED). -/
theorem linearIndependent_transfer (ι₁ : E →+* L) (ι₂ : E →+* K) (s : I → X → E)
    (h : LinearIndependent L (fun i x => ι₁ (s i x))) :
    LinearIndependent K (fun i x => ι₂ (s i x)) :=
  linearIndependent_map_of_linearIndependent ι₂ s (linearIndependent_of_map ι₁ s h)

end ZInQ.Manuscript.RC.Ms2Constituents
