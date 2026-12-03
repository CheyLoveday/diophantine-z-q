import ZInQKernel.Contrib.EisensteinWt2.Defs

/-!
# Transformation of `wpTorsion` under `SL₂(ℤ)`

For `γ = !![a, b; c, d] ∈ SL₂(ℤ)` the lattice `ℤ(γτ) + ℤ` is `(cτ + d)⁻¹ (ℤτ + ℤ)` and the torsion
point attached to `v` at `γτ` is `(cτ + d)⁻¹` times the torsion point attached to the row vector
`v γ` at `τ`. Homogeneity of `℘` gives

  `wpTorsion N v (γτ) = (cτ + d)² wpTorsion N (v γ) τ`,

that is, `wpTorsion N v ∣[2] γ = wpTorsion N (v γ)`. Since `wpTorsion N v` depends only on `v`
modulo `N`, it is invariant under `Γ(N)`.

## Main results

* `wpTorsion_add_smul`: `wpTorsion N (v + N • w) = wpTorsion N v`.
* `wpTorsion_smul`, `wpTorsion_slash`: the transformation law under `SL₂(ℤ)`.
* `wpTorsion_vecMul_of_mem_Gamma`: `v γ` gives the same function for `γ ∈ Γ(N)`.
* `wpTorsionSIF`: `wpTorsion N v` as a slash-invariant form of weight two for `Γ(N)`.
-/

noncomputable section

open UpperHalfPlane Matrix ModularForm CongruenceSubgroup
open scoped MatrixGroups

namespace ZInQ.Contrib.EisensteinWt2

/-- `wpTorsion N v` depends only on `v` modulo `N`. -/
theorem wpTorsion_add_smul (N : ℕ) (v w : Fin 2 → ℤ) (τ : ℍ) :
    wpTorsion N (v + (N : ℤ) • w) τ = wpTorsion N v τ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have h : torsionPoint N (v + (N : ℤ) • w) τ = torsionPoint N v τ + latticePt w τ := by
      simp only [torsionPoint, latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_mul, Int.cast_natCast]
      field_simp
      ring
    rw [wpTorsion, wpTorsion, h]
    exact PeriodPair.weierstrassP_add_coe _ _ (latticeEquiv τ w)

/-- The automorphy factor `cτ + d` of `γ ∈ SL₂(ℤ)` does not vanish on the upper half-plane. -/
theorem denomSL_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : ((γ 1 0 : ℂ) * τ + γ 1 1) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hc : γ 1 0 = 0 := by
    have : (γ 1 0 : ℝ) * τ.im = 0 := by simpa using him
    rcases mul_eq_zero.mp this with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 τ.im_pos.ne'
  have hd : γ 1 1 = 0 := by
    have hre := congrArg Complex.re h
    simp only [hc, Int.cast_zero, zero_mul, zero_add, Complex.intCast_re, Complex.zero_re] at hre
    exact_mod_cast hre
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hc, hd] at hdet
  simp at hdet

theorem vecMul_apply_zero (x : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = x 0 * γ 0 0 + x 1 * γ 1 0 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem vecMul_apply_one (x : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 = x 0 * γ 0 1 + x 1 * γ 1 1 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `x₀ (γτ) + x₁ = ((xγ)₀ τ + (xγ)₁) / (cτ + d)`. -/
theorem latticePt_smul (γ : SL(2, ℤ)) (x : Fin 2 → ℤ) (τ : ℍ) :
    latticePt x (γ • τ) =
      latticePt (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ / ((γ 1 0 : ℂ) * τ + γ 1 1) := by
  have hD := denomSL_ne_zero γ τ
  have hsmul : ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1) := by
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [eq_div_iff hD, latticePt, latticePt, hsmul, vecMul_apply_zero, vecMul_apply_one, add_mul,
    mul_assoc, div_mul_cancel₀ _ hD]
  push_cast
  ring

/-- Right multiplication by `γ ∈ SL₂(ℤ)` as a permutation of `ℤ²`. -/
def vecMulEquiv (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun x := x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)
  invFun x := x ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  left_inv x := by
    simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
  right_inv x := by
    simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]

/-- **The transformation law**: `wpTorsion N v (γτ) = (cτ + d)² wpTorsion N (vγ) τ`. -/
theorem wpTorsion_smul (N : ℕ) (v : Fin 2 → ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    wpTorsion N v (γ • τ) = ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 *
      wpTorsion N (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  set D : ℂ := (γ 1 0 : ℂ) * τ + γ 1 1 with hDdef
  have h1 := hasSum_wpTorsion N v (γ • τ)
  have h2 := hasSum_wpTorsion N (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ
  have h3 := ((Equiv.hasSum_iff (vecMulEquiv γ)).mpr h2).mul_left (D ^ 2)
  refine h1.unique (h3.congr_fun fun x => ?_)
  have hz : torsionPoint N v (γ • τ) - latticePt x (γ • τ) =
      (torsionPoint N (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ -
        latticePt (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ) / D := by
    rw [torsionPoint, torsionPoint, latticePt_smul, latticePt_smul, sub_div]
    rw [div_div, div_div, mul_comm (N : ℂ) D]
  simp only [Function.comp_apply, vecMulEquiv, Equiv.coe_fn_mk]
  rw [hz, latticePt_smul, div_pow, div_pow, one_div_div, one_div_div, mul_sub, mul_one_div,
    mul_one_div]

/-- **The slash form of the transformation law**: `wpTorsion N v ∣[2] γ = wpTorsion N (vγ)`. -/
theorem wpTorsion_slash (N : ℕ) (v : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    wpTorsion N v ∣[(2 : ℤ)] γ = wpTorsion N (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) := by
  funext τ
  have hD := denomSL_ne_zero γ τ
  rw [SL_slash_apply, wpTorsion_smul]
  have hden : denom (γ : GL (Fin 2) ℝ) τ = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    simp [denom]
  rw [hden, _root_.zpow_neg, zpow_two, ← sq, mul_comm (((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hD), mul_one]

/-- For `γ ∈ Γ(N)` the row vector `vγ` is congruent to `v` modulo `N`. -/
theorem exists_vecMul_eq_add_smul_of_mem_Gamma {N : ℕ} (v : Fin 2 → ℤ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma N) : ∃ w : Fin 2 → ℤ, v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = v + (N : ℤ) • w := by
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hγ
  have hdvd : ∀ i : Fin 2, (N : ℤ) ∣ (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) i - v i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases i
    · simp [vecMul_apply_zero, h00, h10]
    · simp [vecMul_apply_one, h01, h11]
  refine ⟨fun i => ((v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) i - v i) / N, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' (hdvd i)]
  ring

/-- For `γ ∈ Γ(N)`, `wpTorsion N (vγ) = wpTorsion N v`. -/
theorem wpTorsion_vecMul_of_mem_Gamma (N : ℕ) (v : Fin 2 → ℤ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma N) : wpTorsion N (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) = wpTorsion N v := by
  obtain ⟨w, hw⟩ := exists_vecMul_eq_add_smul_of_mem_Gamma v hγ
  funext τ
  rw [hw, wpTorsion_add_smul]

/-- `wpTorsion N v` as a slash-invariant form of weight two for `Γ(N)`. -/
def wpTorsionSIF (N : ℕ) (v : Fin 2 → ℤ) : SlashInvariantForm (Gamma N) 2 where
  toFun := wpTorsion N v
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Gamma N), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, wpTorsion_slash, wpTorsion_vecMul_of_mem_Gamma N v hA]

@[simp] theorem wpTorsionSIF_apply (N : ℕ) (v : Fin 2 → ℤ) (τ : ℍ) :
    wpTorsionSIF N v τ = wpTorsion N v τ := rfl

/-- If `v ∉ Nℤ²` then `vγ ∉ Nℤ²` for `γ ∈ SL₂(ℤ)`. -/
theorem not_dvd_vecMul {N : ℕ} {v : Fin 2 → ℤ} (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1))
    (γ : SL(2, ℤ)) :
    ¬ ((N : ℤ) ∣ (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ∧
      (N : ℤ) ∣ (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1) := by
  rintro ⟨h0, h1⟩
  apply hv
  have hinv : v = (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ*
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ((vecMulEquiv γ).left_inv v).symm
  set u := v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)
  constructor
  · rw [hinv, vecMul_apply_zero]
    exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)
  · rw [hinv, vecMul_apply_one]
    exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)

end ZInQ.Contrib.EisensteinWt2
