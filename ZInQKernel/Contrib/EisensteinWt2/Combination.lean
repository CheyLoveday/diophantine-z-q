import ZInQKernel.Contrib.EisensteinWt2.Weights

/-!
# Combinations `Σ_w W(w) ℘_w`

For `N ≠ 0` and a weight `W : (ℤ/N)² → ℂ` with `W 0 = 0`, the combination
`wpComb N W = Σ_w W(w) ℘_w` is a modular form of weight two for `Γ(N)`. Under `γ ∈ SL₂(ℤ)` the weight
is transported by `w ↦ w γ⁻¹` (`wpComb_smul`); a weight that changes by a Dirichlet character on
`Γ₀(N)` therefore gives a form with that nebentypus (`wpComb_smul_of_law`). Its `q`-expansion is the
weighted sum of the expansions of the `℘_w`.

## Main results

* `wpCombMF`: the combination as an element of `ModularForm Γ(N) 2`.
* `wpComb_smul`, `wpComb_smul_of_law`: transformation laws.
* `hasSum_wpComb_qExpansion`: the expansion in `q_N = exp(2πiτ/N)`.
* `hasSum_period_one`: an expansion in `q_N` supported on multiples of `N` is an expansion in
  `q = exp(2πiτ)`.
-/

noncomputable section

open UpperHalfPlane Matrix ModularForm CongruenceSubgroup
open scoped MatrixGroups

namespace ZInQ.Contrib.EisensteinWt2

/-- Reduction of `γ ∈ SL₂(ℤ)` modulo `N`. -/
def redSL (N : ℕ) (γ : SL(2, ℤ)) : SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ

@[simp] theorem redSL_apply (N : ℕ) (γ : SL(2, ℤ)) (i j : Fin 2) :
    (redSL N γ : Matrix (Fin 2) (Fin 2) (ZMod N)) i j = ((γ i j : ℤ) : ZMod N) := rfl

/-- Right multiplication by an element of `SL₂(R)`, as a permutation of `R²`. -/
def vecMulEquivR {R : Type*} [CommRing R] (g : SL(2, R)) : (Fin 2 → R) ≃ (Fin 2 → R) where
  toFun x := x ᵥ* (g : Matrix (Fin 2) (Fin 2) R)
  invFun x := x ᵥ* ((g⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)
  left_inv x := by
    simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
  right_inv x := by
    simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]

theorem vecMulEquivR_apply {R : Type*} [CommRing R] (g : SL(2, R)) (x : Fin 2 → R) :
    vecMulEquivR g x = x ᵥ* (g : Matrix (Fin 2) (Fin 2) R) := rfl

theorem vecMul_vecMul_inv {R : Type*} [CommRing R] (g : SL(2, R)) (x : Fin 2 → R) :
    (x ᵥ* (g : Matrix (Fin 2) (Fin 2) R)) ᵥ* ((g⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = x :=
  (vecMulEquivR g).left_inv x

/-- `wpTorsion N v` depends only on `v` modulo `N`. -/
theorem wpTorsion_congr {N : ℕ} {v v' : Fin 2 → ℤ}
    (h : ∀ i, ((v i : ℤ) : ZMod N) = ((v' i : ℤ) : ZMod N)) : wpTorsion N v = wpTorsion N v' := by
  have hd : ∀ i, (N : ℤ) ∣ v' i - v i := fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h i)
  choose u hu using hd
  have hv : v' = v + (N : ℤ) • u := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hu i]
  funext τ
  rw [hv, wpTorsion_add_smul]

/-- The lift of `w γ̄` is congruent to `(lift w) γ` modulo `N`. -/
theorem cast_liftVec_vecMul {N : ℕ} [NeZero N] (w : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (i : Fin 2) :
    ((liftVec (w ᵥ* (redSL N γ : Matrix (Fin 2) (Fin 2) (ZMod N))) i : ℤ) : ZMod N) =
      (((liftVec w ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) i : ℤ) : ZMod N) := by
  rw [cast_liftVec]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, redSL_apply]
  push_cast
  rw [cast_liftVec, cast_liftVec]

/-- **Transformation of a combination**: the weight is transported by `w ↦ w γ̄⁻¹`. -/
theorem wpComb_smul {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    wpComb N W (γ • τ) = ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 *
      wpComb N (fun w => W (w ᵥ* (((redSL N γ)⁻¹ : SL(2, ZMod N)) :
        Matrix (Fin 2) (Fin 2) (ZMod N)))) τ := by
  simp only [wpComb, wpTorsion_smul, Finset.mul_sum]
  refine Fintype.sum_equiv (vecMulEquivR (redSL N γ)) _ _ fun w => ?_
  rw [vecMulEquivR_apply, vecMul_vecMul_inv, wpTorsion_congr (cast_liftVec_vecMul w γ)]
  ring

/-- **Nebentypus**: a weight changing by `χ` under `Γ₀(N)` gives a form with character `χ`. -/
theorem wpComb_smul_of_law {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ)
    (χ : DirichletCharacter ℂ N)
    (hW : ∀ γ ∈ Gamma0 N, ∀ w, W (w ᵥ* (((redSL N γ)⁻¹ : SL(2, ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N))) = χ ((γ 1 1 : ℤ) : ZMod N) * W w)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    wpComb N W (γ • τ) = χ ((γ 1 1 : ℤ) : ZMod N) * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 * wpComb N W τ := by
  rw [wpComb_smul]
  simp only [wpComb, hW γ hγ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- The combination as a modular form of weight two for `Γ(N)`. -/
def wpCombMF {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) : ModularForm (Gamma N) 2 :=
  ∑ w : {w : Fin 2 → ZMod N // w ≠ 0}, W w • wpTorsionMF (liftVec w.1) (liftVec_not_dvd w.2)

theorem coe_wpCombMF {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (hW0 : W 0 = 0) :
    ⇑(wpCombMF W) = wpComb N W := by
  funext τ
  have h1 : (wpCombMF W) τ = ∑ w : {w : Fin 2 → ZMod N // w ≠ 0},
      W w * wpTorsion N (liftVec w.1) τ := by
    let ev : ModularForm (Gamma N) 2 →+ ℂ :=
      { toFun := fun f => f τ
        map_zero' := rfl
        map_add' := fun f g => rfl }
    have := map_sum ev (fun w : {w : Fin 2 → ZMod N // w ≠ 0} =>
      W w • wpTorsionMF (liftVec w.1) (liftVec_not_dvd w.2)) Finset.univ
    exact this.trans (Finset.sum_congr rfl fun w _ => rfl)
  rw [h1, wpComb]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : Fin 2 → ZMod N => w ≠ 0))
    (fun w => by simp) (fun w => W w * wpTorsion N (liftVec w) τ)]
  refine Finset.sum_filter_of_ne fun w _ hw => ?_
  rintro rfl
  simp [hW0] at hw

/-- **The expansion of a combination in `q_N = exp(2πiτ/N)`.** -/
theorem hasSum_wpComb_qExpansion {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (hW0 : W 0 = 0)
    (τ : ℍ) :
    HasSum (fun r : ℕ => (∑ w, W w * (if r = 0 then wpConst N (liftVec w) else
        wpCoeff N (liftVec w) r)) * Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r)
      (wpComb N W τ) := by
  have h : ∀ w : Fin 2 → ZMod N, HasSum (fun r : ℕ => W w * ((if r = 0 then wpConst N (liftVec w)
      else wpCoeff N (liftVec w) r) * Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r))
      (W w * wpTorsion N (liftVec w) τ) := by
    intro w
    by_cases hw : w = 0
    · subst hw
      simp only [hW0, zero_mul]
      exact hasSum_zero
    · exact (hasSum_wpTorsion_qExpansion (NeZero.ne N) (liftVec w) (liftVec_not_dvd hw) τ).mul_left _
  have := hasSum_sum (s := Finset.univ) fun w _ => h w
  simpa [wpComb, Finset.sum_mul, mul_assoc] using this

/-- An expansion in `q_N` supported on multiples of `N` is an expansion in `q = exp(2πiτ)`. -/
theorem hasSum_period_one {N : ℕ} [NeZero N] {a : ℕ → ℂ} {S : ℂ} (τ : ℍ)
    (ha : ∀ r, ¬ N ∣ r → a r = 0)
    (h : HasSum (fun r => a r * Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r) S) :
    HasSum (fun n => a (N * n) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) S := by
  have hinj : Function.Injective (fun n : ℕ => N * n) :=
    fun x y hxy => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne N)) hxy
  have hzero : ∀ r ∉ Set.range (fun n : ℕ => N * n),
      a r * Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r = 0 := by
    intro r hr
    have : ¬ N ∣ r := by
      rintro ⟨n, rfl⟩
      exact hr ⟨n, rfl⟩
    rw [ha r this, zero_mul]
  have h2 := (hinj.hasSum_iff hzero).mpr h
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hQ : Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ N =
      Complex.exp (2 * Real.pi * Complex.I * τ) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp
  refine h2.congr_fun fun n => ?_
  simp only [Function.comp_apply]
  rw [pow_mul, hQ]

end ZInQ.Contrib.EisensteinWt2
