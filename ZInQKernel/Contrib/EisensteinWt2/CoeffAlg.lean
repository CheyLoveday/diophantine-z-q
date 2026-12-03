import ZInQKernel.Contrib.EisensteinWt2.Projection

/-!
# The coefficients of a character combination of the `℘_w`

For a weight `W` on `(ℤ/N)²`, `wHat N W x y = Σ_b W(x, b) e(by/N)`. The `r`-th `q_N`-coefficient of
`Σ_w W(w) ℘_w` is `-4π² Σ_{d ∣ r} (r/d) (Ŵ(d, r/d) + Ŵ(-d, -r/d) - 2·[N ∣ d]·Σ_w W(w))`
(`sum_mul_wpCoeff`). For a weight changing by `χ` (`IsCharWeight`), `Ŵ(δx, δy) = χ(δ) Ŵ(x, y)` for
units `δ`, and `Ŵ(x, y) = 0` unless `xy = 0` in `ℤ/N`.
-/

noncomputable section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix Filter
open scoped MatrixGroups Topology

namespace ZInQ.Contrib.EisensteinWt2

variable {N : ℕ}

/-- `Ŵ(x, y) = Σ_b W(x, b) e(by/N)`. -/
def wHat (N : ℕ) [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (x y : ZMod N) : ℂ :=
  ∑ b : ZMod N, W ![x, b] * ZMod.stdAddChar (b * y)

theorem stdAddChar_mul_natCast [NeZero N] (b : ZMod N) (k : ℕ) :
    ZMod.stdAddChar (b * (k : ZMod N)) =
      Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) * (k : ℂ)) / N) := by
  rw [ZMod.stdAddChar_apply]
  have h : b * (k : ZMod N) = ((b.val * k : ℕ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.toCircle_natCast]
  push_cast
  ring_nf

/-- Sums over `(ℤ/N)²` as double sums. -/
theorem sum_fin_two [NeZero N] (f : (Fin 2 → ZMod N) → ℂ) :
    ∑ w, f w = ∑ x : ZMod N, ∑ b : ZMod N, f ![x, b] := by
  rw [← (finTwoArrowEquiv (ZMod N)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The coefficients of a combination.** -/
theorem sum_mul_wpCoeff [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (r : ℕ) :
    ∑ w, W w * wpCoeff N (liftVec w) r = -4 * (Real.pi : ℂ) ^ 2 * ∑ d ∈ r.divisors,
      ((r / d : ℕ) : ℂ) * (wHat N W (d : ZMod N) ((r / d : ℕ) : ZMod N) +
        wHat N W (-(d : ZMod N)) (-((r / d : ℕ) : ZMod N)) -
          (if (N : ℤ) ∣ (d : ℤ) then 2 else 0) * ∑ w, W w) := by
  have hA : ∀ d k : ℕ, ∑ w, W w * (if ((d : ℤ) : ZMod N) = ((liftVec w 0 : ℤ) : ZMod N) then
      Complex.exp (2 * Real.pi * Complex.I * ((liftVec w 1 : ℂ) * (k : ℂ)) / N) else 0) =
      wHat N W (d : ZMod N) (k : ZMod N) := by
    intro d k
    have hterm : ∀ x b : ZMod N, W ![x, b] * (if ((d : ℤ) : ZMod N) =
        ((liftVec ![x, b] 0 : ℤ) : ZMod N) then Complex.exp (2 * Real.pi * Complex.I *
          ((liftVec ![x, b] 1 : ℂ) * (k : ℂ)) / N) else 0) =
        if x = (d : ZMod N) then W ![(d : ZMod N), b] * ZMod.stdAddChar (b * (k : ZMod N))
          else 0 := by
      intro x b
      rw [cast_liftVec]
      simp only [Matrix.cons_val_zero, Int.cast_natCast]
      by_cases hx : x = (d : ZMod N)
      · subst hx
        simp only [↓reduceIte]
        rw [stdAddChar_mul_natCast]
        simp [liftVec]
      · have hx' : ¬ ((d : ZMod N) = x) := fun h => hx h.symm
        simp [hx, hx']
    rw [sum_fin_two]
    simp only [hterm]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hB : ∀ d k : ℕ, ∑ w, W w * (if ((d : ℤ) : ZMod N) = -((liftVec w 0 : ℤ) : ZMod N) then
      Complex.exp (-(2 * Real.pi * Complex.I * ((liftVec w 1 : ℂ) * (k : ℂ))) / N) else 0) =
      wHat N W (-(d : ZMod N)) (-(k : ZMod N)) := by
    intro d k
    have hterm : ∀ x b : ZMod N, W ![x, b] * (if ((d : ℤ) : ZMod N) =
        -((liftVec ![x, b] 0 : ℤ) : ZMod N) then Complex.exp (-(2 * Real.pi * Complex.I *
          ((liftVec ![x, b] 1 : ℂ) * (k : ℂ))) / N) else 0) =
        if x = -(d : ZMod N) then W ![-(d : ZMod N), b] * ZMod.stdAddChar (b * -(k : ZMod N))
          else 0 := by
      intro x b
      rw [cast_liftVec]
      simp only [Matrix.cons_val_zero, Int.cast_natCast]
      by_cases hx : x = -(d : ZMod N)
      · subst hx
        simp only [neg_neg, ↓reduceIte]
        rw [mul_neg, AddChar.map_neg_eq_inv, stdAddChar_mul_natCast, ← Complex.exp_neg]
        simp only [liftVec, Int.cast_natCast, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring_nf
      · have hx' : ¬ ((d : ZMod N) = -x) := fun h => hx (by rw [h, neg_neg])
        simp [hx, hx']
    rw [sum_fin_two]
    simp only [hterm]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have key : ∀ w, W w * wpCoeff N (liftVec w) r = -4 * (Real.pi : ℂ) ^ 2 * ∑ d ∈ r.divisors,
      ((r / d : ℕ) : ℂ) * (W w * (if ((d : ℤ) : ZMod N) = ((liftVec w 0 : ℤ) : ZMod N) then
        Complex.exp (2 * Real.pi * Complex.I * ((liftVec w 1 : ℂ) * ((r / d : ℕ) : ℂ)) / N)
          else 0) +
        W w * (if ((d : ℤ) : ZMod N) = -((liftVec w 0 : ℤ) : ZMod N) then
          Complex.exp (-(2 * Real.pi * Complex.I * ((liftVec w 1 : ℂ) * ((r / d : ℕ) : ℂ))) / N)
            else 0) -
        (if (N : ℤ) ∣ (d : ℤ) then 2 else 0) * W w) := by
    intro w
    unfold wpCoeff
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [Finset.sum_congr rfl fun w _ => key w, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB, ← Finset.mul_sum]

/-- **Twisted invariance.** -/
theorem wHat_mul_unit [NeZero N] {χ : DirichletCharacter ℂ N} {W : (Fin 2 → ZMod N) → ℂ}
    (hW : IsCharWeight χ W) (δ : (ZMod N)ˣ) (x y : ZMod N) :
    wHat N W (δ * x) (δ * y) = χ δ * wHat N W x y := by
  set b₁ : SL(2, ZMod N) := ⟨!![((δ⁻¹ : (ZMod N)ˣ) : ZMod N), 0; 0, (δ : ZMod N)], by
    rw [Matrix.det_fin_two_of]
    simp⟩ with hb₁
  have h10 : b₁ 1 0 = 0 := rfl
  have h11 : b₁ 1 1 = δ := rfl
  have hinv : ((b₁⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      !![(δ : ZMod N), 0; 0, ((δ⁻¹ : (ZMod N)ˣ) : ZMod N)] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb₁]
  have hlaw : ∀ a c : ZMod N, W ![a * δ, c * ((δ⁻¹ : (ZMod N)ˣ) : ZMod N)] = χ δ * W ![a, c] := by
    intro a c
    have := hW b₁ h10 ![a, c]
    rw [hinv, h11] at this
    convert this using 2
    funext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  unfold wHat
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Units.mulRight δ) _ _ fun b => ?_
  simp only [Units.mulRight_apply]
  have h1 := hlaw x (b * δ)
  rw [mul_assoc, Units.mul_inv, mul_one] at h1
  rw [mul_comm (δ : ZMod N) x, h1]
  ring_nf

/-- **Support**: `Ŵ(x, y) = 0` unless `xy = 0`. -/
theorem wHat_eq_zero_of_mul_ne_zero [NeZero N] {χ : DirichletCharacter ℂ N}
    {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) {x y : ZMod N} (hxy : x * y ≠ 0) :
    wHat N W x y = 0 := by
  set b₂ : SL(2, ZMod N) := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; simp⟩ with hb₂
  have h10 : b₂ 1 0 = 0 := rfl
  have h11 : b₂ 1 1 = 1 := rfl
  have hinv : ((b₂⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![1, -1; 0, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb₂]
  have hlaw : ∀ a c : ZMod N, W ![a, c - a] = W ![a, c] := by
    intro a c
    have := hW b₂ h10 ![a, c]
    rw [hinv, h11, map_one, one_mul] at this
    convert this using 2
    funext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  have hshift : wHat N W x y = ZMod.stdAddChar (x * y) * wHat N W x y := by
    unfold wHat
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun b => ?_
    simp only [Equiv.subRight_apply]
    rw [hlaw]
    rw [show (b - x) * y = b * y + -(x * y) by ring, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    have hne : ZMod.stdAddChar (x * y) ≠ 0 := by
      rw [ZMod.stdAddChar_apply]
      exact Circle.coe_ne_zero _
    field_simp
  have hne1 : ZMod.stdAddChar (x * y) ≠ 1 := by
    intro h
    apply hxy
    exact ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
  have h0 : (1 - ZMod.stdAddChar (x * y)) * wHat N W x y = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hne1))

/-- The total weight vanishes for a nontrivial character. -/
theorem sum_eq_zero_of_ne_one [NeZero N] {χ : DirichletCharacter ℂ N}
    {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) (hχ : χ ≠ 1) : ∑ w, W w = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : (ZMod N)ˣ, χ δ ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (MulChar.ext fun δ => by rw [h δ, MulChar.one_apply_coe])
  have hS : ∑ w, W w = χ δ * ∑ w, W w := by
    have h := fun x : ZMod N => wHat_mul_unit hW δ x 0
    have hsum : ∑ w, W w = ∑ x : ZMod N, wHat N W x 0 := by
      rw [sum_fin_two]
      simp [wHat]
    rw [hsum, Finset.mul_sum]
    refine Fintype.sum_equiv (Units.mulLeft δ⁻¹) _ _ fun x => ?_
    simp only [Units.mulLeft_apply]
    have hx := h (((δ⁻¹ : (ZMod N)ˣ) : ZMod N) * x)
    rw [← mul_assoc, Units.mul_inv, one_mul, mul_zero] at hx
    exact hx
  have h0 : (1 - χ δ) * ∑ w, W w = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hδ))

end ZInQ.Contrib.EisensteinWt2
