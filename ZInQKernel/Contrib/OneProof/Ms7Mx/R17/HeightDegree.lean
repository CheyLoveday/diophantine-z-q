import ZInQKernel.Contrib.OneProof.RC.Height.SumDifference
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.TiedModel

/-!
# The height on a number field is the unnormalized one

For a number field `K`, the multiplicative height `mulHeight₁` built from the standard family of
absolute values of `K` (the infinite places with their multiplicities and the finite places,
normalized by the absolute norm) satisfies `H_K(q) = H_ℚ(q) ^ [K : ℚ]` for every rational `q`.
Equivalently `h_K(q) = [K : ℚ] · h_ℚ(q)` for the logarithmic heights: the height is not divided
by the degree. For `K = ℚ(√k)` with `k < 0` the factor is `2`.

The proof writes `q = a / b` in lowest terms; at every infinite place of `K` the pair `(a, b)` has
size `max |a| |b|`, and at every finite place it has size `1`, because `a` and `b` generate the
unit ideal.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.HeightDegree

open NumberField

/-- A finite place takes values at most one on the integers. -/
theorem finitePlace_intCast_le_one {F : Type*} [Field F] [NumberField F] (v : FinitePlace F)
    (n : ℤ) : v (n : F) ≤ 1 := by
  have hnat : ∀ m : ℕ, v (m : F) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : F) + 1) ≤ max (v (m : F)) (v 1) := FinitePlace.add_le v _ _
        _ ≤ 1 := max_le ih (by simp)
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact_mod_cast hnat m
  · push_cast
    rw [map_neg_eq_map]
    exact hnat m

/-- The height of a coprime pair of integers over a number field `F` is `max |a| |b|` to the
power `[F : ℚ]`. -/
theorem mulHeight_intPair_eq {F : Type*} [Field F] [NumberField F] {a b : ℤ} (hb : b ≠ 0)
    (hab : IsCoprime a b) :
    Height.mulHeight (fun i : Fin 2 => (((![a, b] : Fin 2 → ℤ) i : ℤ) : F)) =
      (⨆ i : Fin 2, |(((![a, b] : Fin 2 → ℤ) i : ℤ) : ℝ)|) ^ Module.finrank ℚ F := by
  set y : Fin 2 → ℤ := ![a, b] with hy
  have hne : (fun i : Fin 2 => ((y i : ℤ) : F)) ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    simp [hy] at h1
    exact hb h1
  rw [NumberField.mulHeight_eq hne]
  -- infinite places
  have hinf : ∀ w : InfinitePlace F,
      (⨆ i : Fin 2, w ((y i : ℤ) : F)) = ⨆ i : Fin 2, |((y i : ℤ) : ℝ)| := by
    intro w
    congr 1
    funext i
    rw [InfinitePlace.map_intCast, Int.norm_eq_abs]
  -- finite places
  have hfin : ∀ v : FinitePlace F, (⨆ i : Fin 2, v ((y i : ℤ) : F)) = 1 := by
    intro v
    have hbdd : BddAbove (Set.range fun i : Fin 2 => v ((y i : ℤ) : F)) :=
      (Set.finite_range _).bddAbove
    apply le_antisymm
    · exact ciSup_le fun i => finitePlace_intCast_le_one v (y i)
    · obtain ⟨u, w, huw⟩ := hab
      have h0 : v ((y 0 : ℤ) : F) ≤ ⨆ i : Fin 2, v ((y i : ℤ) : F) := le_ciSup hbdd 0
      have h1 : v ((y 1 : ℤ) : F) ≤ ⨆ i : Fin 2, v ((y i : ℤ) : F) := le_ciSup hbdd 1
      have hy0 : y 0 = a := rfl
      have hy1 : y 1 = b := rfl
      rw [hy0] at h0
      rw [hy1] at h1
      have key : (1 : ℝ) = v ((u : F) * (a : F) + (w : F) * (b : F)) := by
        have : ((u : F) * (a : F) + (w : F) * (b : F)) = 1 := by exact_mod_cast huw
        rw [this, map_one]
      rw [key]
      calc v ((u : F) * (a : F) + (w : F) * (b : F))
          ≤ max (v ((u : F) * (a : F))) (v ((w : F) * (b : F))) := FinitePlace.add_le v _ _
        _ ≤ max (v (a : F)) (v (b : F)) := by
            rw [map_mul, map_mul]
            apply max_le_max
            · exact mul_le_of_le_one_left (by positivity) (finitePlace_intCast_le_one v u)
            · exact mul_le_of_le_one_left (by positivity) (finitePlace_intCast_le_one v w)
        _ ≤ ⨆ i : Fin 2, v ((y i : ℤ) : F) := max_le h0 h1
  simp only [hinf, hfin, finprod_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

/-- The height of a rational number viewed in a number field `F`, in terms of its numerator and
denominator. -/
theorem mulHeight₁_ratCast_eq {F : Type*} [Field F] [NumberField F] (q : ℚ) :
    Height.mulHeight₁ ((q : ℚ) : F) =
      (⨆ i : Fin 2, |(((![q.num, (q.den : ℤ)] : Fin 2 → ℤ) i : ℤ) : ℝ)|) ^
        Module.finrank ℚ F := by
  have hb : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  have hab : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using q.reduced
  rw [← mulHeight_intPair_eq hb hab, Rat.cast_def, Height.mulHeight₁_div_eq_mulHeight]
  congr 1
  funext i
  fin_cases i <;> simp

/-- **The height on a number field is unnormalized:** `H_K(q) = H_ℚ(q) ^ [K : ℚ]` for `q ∈ ℚ`. -/
theorem mulHeight₁_algebraMap_rat (K : Type*) [Field K] [NumberField K] (q : ℚ) :
    Height.mulHeight₁ (algebraMap ℚ K q) = Height.mulHeight₁ q ^ Module.finrank ℚ K := by
  have hQ := mulHeight₁_ratCast_eq (F := ℚ) q
  rw [Rat.cast_id, Module.finrank_self, pow_one] at hQ
  rw [eq_ratCast, mulHeight₁_ratCast_eq, hQ]

/-- The logarithmic form: `h_K(q) = [K : ℚ] · h_ℚ(q)`. -/
theorem logHeight₁_algebraMap_rat (K : Type*) [Field K] [NumberField K] (q : ℚ) :
    Height.logHeight₁ (algebraMap ℚ K q) = Module.finrank ℚ K * Height.logHeight₁ q := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
    mulHeight₁_algebraMap_rat, Real.log_pow]

/-- For `K = ℚ(√k)`, `k < 0`: `h_K(q) = 2 · h_ℚ(q)`. -/
theorem logHeight₁_quadraticField_rat {k : ℤ} (hk : k < 0) (q : ℚ) :
    Height.logHeight₁
        (algebraMap ℚ (ZInQ.Manuscript.RC53Assist.CentralUniversal.QuadraticField k) q) =
      2 * Height.logHeight₁ q := by
  have := ZInQ.Manuscript.RC.CalibrationLeaf.isQuadraticExtension_quadraticField hk
  rw [logHeight₁_algebraMap_rat, Algebra.IsQuadraticExtension.finrank_eq_two]
  norm_num

end ZInQ.Contrib.OneProof.Ms7Mx.R17.HeightDegree
