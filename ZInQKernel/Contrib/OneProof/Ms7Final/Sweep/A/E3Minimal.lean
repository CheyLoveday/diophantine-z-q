import ZInQKernel.Contrib.OneProof.Ms7E3.Padding.Homotopy

/-!
# Sweep A: the minimal-comparison leaf at concrete nonzero ranks

The minimal-comparison leaf of the clearing construction is an existential
comparison between two specified minimal complexes. It is inhabited here at
concrete rank-two data with a non-identity (coordinate-swap) comparison, so its
satisfiability does not rest on the identity comparison or on zero ranks.
Since the leaf asserts existence of a comparison rather than a property of all
comparisons, precomposing with a coordinate swap only produces another
inhabitant; it cannot flip the conclusion.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepA

open Matrix
open ZInQ.Contrib.OneProof.ClearingLeaf (MatComplex MatChainMap)
open ZInQ.Contrib.OneProof.Ms7E3.Padding (MinimalComparison ManuscriptMinimalComparisonLeaf)

/-- The rank-two complex with zero differentials over `ℤ_[2]`: the two Tate
generators of one new place, in every degree. -/
abbrev rankTwoZero : MatComplex ℤ_[2] where
  rk := fun _ => 2
  d := fun _ => 0
  d_comp := fun _ => by simp

/-- The coordinate swap of the two generators. -/
def swap2 : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![0, 1; 1, 0]

theorem swap2_mul_swap2 : swap2 * swap2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap2, Matrix.mul_apply, Fin.sum_univ_two]

theorem swap2_ne_one : swap2 ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [swap2] at this

/-- The swap as a chain map of the zero-differential complex. -/
def swapMap : MatChainMap rankTwoZero rankTwoZero where
  mat := fun _ => swap2
  comm := fun n => by
    have h : rankTwoZero.d n = 0 := rfl
    rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- A non-identity minimal comparison at rank two. -/
def swapComparison : MinimalComparison rankTwoZero rankTwoZero where
  forward := swapMap
  backward := swapMap
  left := ⟨fun _ => 0, by
      simp only [swapMap, Matrix.zero_mul, add_zero]
      exact swap2_mul_swap2,
    fun _ => by
      simp only [swapMap, Matrix.mul_zero, add_zero]
      exact swap2_mul_swap2⟩
  right := ⟨fun _ => 0, by
      simp only [swapMap, Matrix.zero_mul, add_zero]
      exact swap2_mul_swap2,
    fun _ => by
      simp only [swapMap, Matrix.mul_zero, add_zero]
      exact swap2_mul_swap2⟩

theorem swapComparison_forward_ne_one : swapComparison.forward.mat 0 ≠ 1 := swap2_ne_one

/-- The leaf holds at concrete rank-two data. -/
theorem minimalComparisonLeaf_rankTwo :
    ManuscriptMinimalComparisonLeaf rankTwoZero rankTwoZero :=
  ⟨swapComparison⟩

/-- The concrete complex is minimal (all entries in the maximal ideal). -/
theorem rankTwoZero_isMinimal : rankTwoZero.IsMinimal := by
  intro n i j
  exact Ideal.zero_mem _

end ZInQ.Contrib.OneProof.Ms7Final.SweepA

end
