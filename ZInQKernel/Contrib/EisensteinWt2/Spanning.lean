import ZInQKernel.Contrib.EisensteinWt2.CTWp
import ZInQKernel.Contrib.EisensteinWt2.WpLimit
import ZInQKernel.Contrib.EisensteinWt2.CharSum

/-!
# Weight-two forms for `Γ(N)` are cusp forms plus combinations of the `℘_w`

The constant term of `Σ_w W(w) ℘_w` at `γ ∞` is `-(π²/3) Σ_w W(w) + Σ_μ W(μ · cperp N γ) Z(μ)`
(`ct_wpCombMF`). Convolution with `Z` on the units of `ℤ/N` is invertible on even functions, since
`Σ_μ χ(μ) Z(μ) = 2N² L(2, χ) ≠ 0` for even `χ`; the weight `ctWeight F` built from the inverse
kernel reproduces the constant terms of any `F` up to a constant, which vanishes by the weight-two
relation.

* `exists_eq_cuspForm_add_wpComb`: every modular form of weight two for `Γ(N)` is a cusp form plus a
  combination `Σ_w W(w) ℘_w`.
-/

noncomputable section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix Filter
open scoped MatrixGroups Topology

namespace ZInQ.Contrib.EisensteinWt2

variable {N : ℕ}

/-- **The constant term of a combination.** -/
theorem ct_wpCombMF [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (hW0 : W 0 = 0) (γ : SL(2, ℤ)) :
    ct (wpCombMF W) γ = -(Real.pi : ℂ) ^ 2 / 3 * ∑ w, W w +
      ∑ μ : ZMod N, W (μ • cperp N γ) * rowZ N μ := by
  have h1 : ct (wpCombMF W) γ = ∑ w, W (w ᵥ* (((redSL N γ)⁻¹ : SL(2, ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N))) * wpConst N (liftVec w) := by
    apply ct_eq_of_tendsto
    rw [coe_wpCombMF W hW0, slash_wpComb]
    exact tendsto_wpComb_atImInfty _ (by simp [hW0])
  have h2 : ∑ w, W (w ᵥ* (((redSL N γ)⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) *
      wpConst N (liftVec w) = ∑ u, W u *
        wpConst N (liftVec (u ᵥ* (redSL N γ : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
    refine Fintype.sum_equiv (vecMulEquivR (redSL N γ)⁻¹) _ _ fun w => ?_
    have h := vecMul_vecMul_inv ((redSL N γ)⁻¹) w
    rw [inv_inv] at h
    rw [vecMulEquivR_apply, h]
  rw [h1, h2]
  simp only [wpConst_liftVec, mul_add, Finset.sum_add_distrib]
  have h3 : ∑ u, W u * (-(Real.pi : ℂ) ^ 2 / 3) = -(Real.pi : ℂ) ^ 2 / 3 * ∑ w, W w := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h3]
  congr 1
  exact sum_vecMul_eq_sum_smul_cperp W (rowZ N) γ

/-- `Ẑ(χ) = Σ_μ χ(μ) Z(μ)`. -/
def rowZHat [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ := ∑ μ : ZMod N, χ μ * rowZ N μ

/-- The convolution inverse of `Z` on even functions of the units of `ℤ/N`. -/
def kerK (N : ℕ) [NeZero N] (ν : ZMod N) : ℂ :=
  ((N.totient : ℂ))⁻¹ * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = 1),
    χ ν / rowZHat χ⁻¹

theorem inv_apply_neg_one_eq_one {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = 1) :
    χ⁻¹ (-1) = 1 := by
  rw [MulChar.inv_apply_eq_inv', hχ, inv_one]

theorem apply_units_inv (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = χ⁻¹ (u : ZMod N) := by
  rw [MulChar.inv_apply_eq_inv']
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

/-- **The kernel identity**: `Σ_u Z(u) K(a u⁻¹) = ([a = 1] + [a = -1]) / 2`. -/
theorem sum_units_rowZ_mul_kerK [NeZero N] (a : ZMod N) :
    ∑ u : (ZMod N)ˣ, rowZ N u * kerK N (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) =
      (1 / 2 : ℂ) * ((if a = 1 then 1 else 0) + (if a = -1 then 1 else 0)) := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
  have hterm : ∀ χ : DirichletCharacter ℂ N, χ (-1) = 1 →
      ∑ u : (ZMod N)ˣ, rowZ N u * (χ (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) / rowZHat χ⁻¹) = χ a := by
    intro χ hχ
    have hne : rowZHat χ⁻¹ ≠ 0 :=
      sum_char_mul_rowZ_ne_zero χ⁻¹ (inv_apply_neg_one_eq_one hχ)
    have hsum : ∑ u : (ZMod N)ˣ, χ⁻¹ (u : ZMod N) * rowZ N u = rowZHat χ⁻¹ := by
      rw [rowZHat, sum_eq_sum_units]
      intro μ hμ
      rw [MulChar.map_nonunit _ hμ, zero_mul]
    have h : ∑ u : (ZMod N)ˣ, rowZ N u * (χ (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) / rowZHat χ⁻¹) =
        χ a * (∑ u : (ZMod N)ˣ, χ⁻¹ (u : ZMod N) * rowZ N u) / rowZHat χ⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul, apply_units_inv]
      ring
    rw [h, hsum]
    field_simp
  have hswap : ∑ u : (ZMod N)ˣ, rowZ N u * kerK N (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) =
      ((N.totient : ℂ))⁻¹ * ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ N => χ (-1) = 1),
        ∑ u : (ZMod N)ˣ, rowZ N u * (χ (a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) / rowZHat χ⁻¹) := by
    simp only [kerK, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [hswap, Finset.sum_congr rfl fun χ hχ => hterm χ (Finset.mem_filter.mp hχ).2,
    sum_even_char_apply]
  field_simp

/-- The weight matching the constant terms of `F`. -/
def ctWeight [NeZero N] (F : ModularForm (Gamma N) 2) (p : Fin 2 → ZMod N) : ℂ :=
  if p = 0 then 0 else ∑ ν : ZMod N, kerK N ν * ctVec F (ν • p)

/-- **The constant terms of `F` are reproduced by `ctWeight F`.** -/
theorem sum_ctWeight_smul_cperp [NeZero N] (hN : 2 ≤ N) (F : ModularForm (Gamma N) 2)
    (γ : SL(2, ℤ)) : ∑ μ : ZMod N, ctWeight F (μ • cperp N γ) * rowZ N μ = ct F γ := by
  set p := cperp N γ with hp
  have hx0 : ctVec F 0 = 0 := ctVec_of_not_isPrim F (not_isPrim_zero hN)
  have h1 : ∀ μ : ZMod N, ctWeight F (μ • p) = ∑ ν, kerK N ν * ctVec F ((ν * μ) • p) := by
    intro μ
    by_cases hμ : μ • p = 0
    · simp only [ctWeight, hμ, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun ν _ => ?_
      rw [mul_smul, hμ, smul_zero, hx0, mul_zero]
    · simp only [ctWeight, hμ, ↓reduceIte, mul_smul]
  have h2 : ∀ μ : ZMod N, ¬ IsUnit μ →
      (∑ ν, kerK N ν * ctVec F ((ν * μ) • p)) * rowZ N μ = 0 := by
    intro μ hμ
    rw [Finset.sum_eq_zero fun ν _ => ?_, zero_mul]
    rw [ctVec_of_not_isPrim F, mul_zero]
    intro hpr
    exact hμ (isUnit_of_mul_isUnit_right (isUnit_of_isPrim_smul hpr))
  have h4 : ∀ u : (ZMod N)ˣ, ∑ ν, kerK N ν * ctVec F ((ν * (u : ZMod N)) • p) =
      ∑ b, kerK N (b * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) * ctVec F (b • p) := by
    intro u
    refine Fintype.sum_equiv (Units.mulRight u) _ _ fun ν => ?_
    simp only [Units.mulRight_apply, mul_assoc, Units.mul_inv, mul_one]
  have hstep : ∑ μ : ZMod N, ctWeight F (μ • p) * rowZ N μ =
      ∑ b : ZMod N, ctVec F (b • p) *
        ∑ u : (ZMod N)ˣ, rowZ N u * kerK N (b * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
    simp only [h1]
    rw [sum_eq_sum_units _ h2]
    simp only [h4, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [hstep]
  simp only [sum_units_rowZ_mul_kerK, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [one_smul, _root_.neg_smul, one_smul, ctVec_neg, ct_eq_ctVec F γ, ← hp]
  ring

/-- **Every modular form of weight two for `Γ(N)` is a cusp form plus a combination of the
`℘_w`.** -/
theorem exists_eq_cuspForm_add_wpComb [NeZero N] (F : ModularForm (Gamma N) 2) :
    ∃ W : (Fin 2 → ZMod N) → ℂ, W 0 = 0 ∧
      ∃ g : CuspForm (Gamma N) 2, ⇑F = ⇑g + wpComb N W := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have hN1 : N = 1 := by
      have := NeZero.ne N
      omega
    subst hN1
    refine ⟨0, rfl, ?_⟩
    have hconst : ∀ γ, ct F γ = ct F 1 := fun γ =>
      ct_eq_of_col F (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have h0 := eq_zero_of_forall_ct_eq F (ct F 1) hconst
    obtain ⟨g, hg⟩ := exists_cuspForm_of_ct_eq_zero F fun γ => (hconst γ).trans h0
    refine ⟨g, ?_⟩
    rw [hg]
    funext τ
    simp [wpComb]
  · have hW0 : ctWeight F 0 = 0 := by simp [ctWeight]
    have hct : ∀ γ, ct (F - wpCombMF (ctWeight F)) γ =
        (Real.pi : ℂ) ^ 2 / 3 * ∑ w, ctWeight F w := by
      intro γ
      rw [ct_sub, ct_wpCombMF _ hW0, sum_ctWeight_smul_cperp hN F γ]
      ring
    have h0 := eq_zero_of_forall_ct_eq _ _ hct
    obtain ⟨g, hg⟩ := exists_cuspForm_of_ct_eq_zero _ fun γ => (hct γ).trans h0
    refine ⟨ctWeight F, hW0, g, ?_⟩
    rw [hg, show ⇑(F - wpCombMF (ctWeight F)) = ⇑F - ⇑(wpCombMF (ctWeight F)) from rfl,
      coe_wpCombMF _ hW0]
    ring

end ZInQ.Contrib.EisensteinWt2
