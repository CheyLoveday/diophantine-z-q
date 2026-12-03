import ZInQKernel.Contrib.EisensteinWt2.CuspCT
import ZInQKernel.Contrib.EisensteinWt2.Combination

/-!
# Constant terms of combinations of the functions `wpTorsion`

`cperp N γ = (-c, a)` for the first column `(a, c)` of `γ`, modulo `N`. The constant term of a
modular form for `Γ(N)` at `γ ∞` is a function of `cperp N γ` (`ctVec`), even and supported on
primitive vectors. For a combination `Σ_w W(w) ℘_w`, the constant term at `γ ∞` is
`-(π²/3) Σ_w W(w) + Σ_μ W(μ · cperp N γ) Z(μ)`, `Z(μ) = Σₙ 1/(μ/N + n)²`; this file provides the
transport of the weight and the reindexing.
-/

noncomputable section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix Filter
open scoped MatrixGroups Topology

namespace ZInQ.Contrib.EisensteinWt2

variable {N : ℕ}

/-- `(-c, a)` for the first column `(a, c)` of `γ`, modulo `N`. -/
def cperp (N : ℕ) (γ : SL(2, ℤ)) : Fin 2 → ZMod N :=
  ![-((γ 1 0 : ℤ) : ZMod N), ((γ 0 0 : ℤ) : ZMod N)]

/-- Primitive vectors of `(ℤ/N)²`. -/
def IsPrim (p : Fin 2 → ZMod N) : Prop := ∃ s : Fin 2 → ZMod N, p 0 * s 0 + p 1 * s 1 = 1

theorem isPrim_cperp (γ : SL(2, ℤ)) : IsPrim (cperp N γ) := by
  refine ⟨![((γ 0 1 : ℤ) : ZMod N), ((γ 1 1 : ℤ) : ZMod N)], ?_⟩
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  have h := congrArg (fun z : ℤ => (z : ZMod N)) hdet
  push_cast at h
  simp only [cperp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination h

theorem isUnit_of_isPrim_smul {μ : ZMod N} {p : Fin 2 → ZMod N} (h : IsPrim (μ • p)) : IsUnit μ := by
  obtain ⟨s, hs⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  exact isUnit_iff_exists_inv.mpr ⟨p 0 * s 0 + p 1 * s 1, by linear_combination hs⟩

theorem not_isPrim_zero (hN : 2 ≤ N) : ¬ IsPrim (0 : Fin 2 → ZMod N) := by
  rintro ⟨s, hs⟩
  have : Fact (1 < N) := ⟨hN⟩
  simp at hs

theorem cperp_neg (γ : SL(2, ℤ)) : cperp N (-γ) = -cperp N γ := by
  funext i
  fin_cases i <;> simp [cperp, Matrix.SpecialLinearGroup.coe_neg]

open Classical in
/-- The constant terms of `F`, as a function of `cperp`. -/
def ctVec (F : ModularForm (Gamma N) 2) (p : Fin 2 → ZMod N) : ℂ :=
  if h : ∃ γ : SL(2, ℤ), cperp N γ = p then ct F h.choose else 0

theorem ct_eq_ctVec [NeZero N] (F : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) :
    ct F γ = ctVec F (cperp N γ) := by
  have h : ∃ γ' : SL(2, ℤ), cperp N γ' = cperp N γ := ⟨γ, rfl⟩
  have hc := h.choose_spec
  have h0 : ((h.choose 0 0 : ℤ) : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) := by
    simpa [cperp] using congrFun hc 1
  have h1 : ((h.choose 1 0 : ℤ) : ZMod N) = ((γ 1 0 : ℤ) : ZMod N) := by
    simpa [cperp] using congrFun hc 0
  simp only [ctVec, h, ↓reduceDIte]
  exact (ct_eq_of_col F h0 h1).symm

theorem ctVec_neg [NeZero N] (F : ModularForm (Gamma N) 2) (p : Fin 2 → ZMod N) :
    ctVec F (-p) = ctVec F p := by
  by_cases h : ∃ γ : SL(2, ℤ), cperp N γ = p
  · obtain ⟨γ, rfl⟩ := h
    rw [← cperp_neg, ← ct_eq_ctVec, ← ct_eq_ctVec, ct_neg]
  · have h' : ¬ ∃ γ : SL(2, ℤ), cperp N γ = -p := by
      rintro ⟨γ, hγ⟩
      exact h ⟨-γ, by rw [cperp_neg, hγ, neg_neg]⟩
    simp only [ctVec, h, h', ↓reduceDIte]

theorem ctVec_of_not_isPrim (F : ModularForm (Gamma N) 2) {p : Fin 2 → ZMod N}
    (hp : ¬ IsPrim p) : ctVec F p = 0 := by
  have h : ¬ ∃ γ : SL(2, ℤ), cperp N γ = p := by
    rintro ⟨γ, rfl⟩
    exact hp (isPrim_cperp γ)
  simp only [ctVec, h, ↓reduceDIte]

theorem ct_sub [NeZero N] (F G : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) :
    ct (F - G) γ = ct F γ - ct G γ := by
  apply ct_eq_of_tendsto
  have h : ⇑(F - G) ∣[(2 : ℤ)] γ = ⇑F ∣[(2 : ℤ)] γ - ⇑G ∣[(2 : ℤ)] γ := by
    rw [show ⇑(F - G) = ⇑F - ⇑G from rfl, sub_eq_add_neg, SlashAction.add_slash,
      SlashAction.neg_slash, ← sub_eq_add_neg]
  rw [h]
  exact (tendsto_ct F γ).sub (tendsto_ct G γ)

/-- The slash of a combination is the combination of the transported weight. -/
theorem slash_wpComb [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (γ : SL(2, ℤ)) :
    wpComb N W ∣[(2 : ℤ)] γ = wpComb N (fun w => W (w ᵥ* (((redSL N γ)⁻¹ : SL(2, ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  funext τ
  rw [ModularForm.SL_slash_apply, wpComb_smul]
  have hd := UpperHalfPlane.denom_ne_zero
    (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ
  rw [ModularGroup.denom_apply] at hd ⊢
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
  field_simp

/-- The constant term of `wpTorsion N (lift x)`. -/
theorem wpConst_liftVec [NeZero N] (x : Fin 2 → ZMod N) :
    wpConst N (liftVec x) = -(Real.pi : ℂ) ^ 2 / 3 +
      if x 0 = 0 then ∑' n : ℤ, 1 / ((((x 1).val : ℕ) : ℂ) / N + n) ^ 2 else 0 := by
  have key : (N : ℤ) ∣ liftVec x 0 ↔ x 0 = 0 := by
    constructor
    · intro h
      have h' : N ∣ (x 0).val := Int.natCast_dvd_natCast.mp h
      rw [← ZMod.natCast_zmod_val (x 0), ZMod.natCast_eq_zero_iff]
      exact h'
    · intro h
      simp [liftVec, h]
  unfold wpConst
  simp only [key]
  split_ifs
  · simp [liftVec]
  · rfl

/-- **Reindexing**: the vectors `u` with `(u γ̄)₀ = 0` are the multiples of `cperp N γ`. -/
theorem sum_vecMul_eq_sum_smul_cperp [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (Z : ZMod N → ℂ)
    (γ : SL(2, ℤ)) :
    ∑ u, W u * (if (u ᵥ* (redSL N γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 0 = 0 then
      Z ((u ᵥ* (redSL N γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 1) else 0) =
      ∑ μ : ZMod N, W (μ • cperp N γ) * Z μ := by
  classical
  -- substitute `x = u γ̄`
  have h1 : ∑ u, W u * (if (u ᵥ* (redSL N γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 0 = 0 then
      Z ((u ᵥ* (redSL N γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 1) else 0) =
      ∑ x, W (x ᵥ* (((redSL N γ)⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) *
        (if x 0 = 0 then Z (x 1) else 0) := by
    refine Fintype.sum_equiv (vecMulEquivR (redSL N γ)) _ _ fun u => ?_
    rw [vecMulEquivR_apply, vecMul_vecMul_inv]
  rw [h1]
  -- split `x = (x₀, x₁)`
  rw [← (finTwoArrowEquiv (ZMod N)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 2
  funext i
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, cperp]

/-- A sum over `ℤ/N` of a function vanishing off the units is a sum over the units. -/
theorem sum_eq_sum_units [NeZero N] (f : ZMod N → ℂ) (hf : ∀ μ, ¬ IsUnit μ → f μ = 0) :
    ∑ μ : ZMod N, f μ = ∑ u : (ZMod N)ˣ, f u := by
  classical
  rw [show (∑ u : (ZMod N)ˣ, f u) = ∑ μ ∈ (Finset.univ : Finset (ZMod N)ˣ).map
      ⟨Units.val, Units.val_injective⟩, f μ from
      (Finset.sum_map Finset.univ ⟨Units.val, Units.val_injective⟩ f).symm]
  exact (Finset.sum_subset (Finset.subset_univ _) fun μ _ hμ => hf μ fun hu =>
    hμ (Finset.mem_map.mpr ⟨hu.unit, Finset.mem_univ _, rfl⟩)).symm

end ZInQ.Contrib.EisensteinWt2
