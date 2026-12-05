import ZInQKernel.Contrib.EisensteinWt2.Spanning

/-!
# Weight-two forms with a character: cusp form plus a character combination of the `℘_w`

Let `F` be a modular form of weight two for `Γ₁(N)` with character `χ` on `Γ₀(N)`. As a form for `Γ(N)`
it is a cusp form plus `Σ_w W(w) ℘_w`. Averaging `W` against `χ⁻¹` over the upper triangular
matrices modulo `N` gives a weight `W'` that changes by `χ` (`IsCharWeight`); the constant terms of
`Σ_w W'(w) ℘_w` are those of `F`, so `F − Σ_w W'(w) ℘_w` is a cusp form for `Γ₁(N)` with
character `χ` (`exists_char_decomposition`).
-/

noncomputable section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix Filter
open scoped MatrixGroups Topology

namespace ZInQ.Contrib.EisensteinWt2

variable {N : ℕ}

theorem Gamma_le_Gamma1' (N : ℕ) : Gamma N ≤ Gamma1 N := by
  intro γ hγ
  rw [Gamma_mem] at hγ
  rw [Gamma1_mem]
  exact ⟨hγ.1, hγ.2.2.2, hγ.2.2.1⟩

/-- A modular form for `Γ₁(N)` as a modular form for `Γ(N)`. -/
def toGammaMF [NeZero N] (F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    ModularForm (Gamma N) 2 where
  toFun := F
  slash_action_eq' γ hγ := by
    obtain ⟨δ, hδ, rfl⟩ := hγ
    exact F.slash_action_eq' _ ⟨δ, Gamma_le_Gamma1' N hδ, rfl⟩
  holo' := F.holo'
  bdd_at_cusps' {c} hc := by
    apply F.bdd_at_cusps'
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

@[simp] theorem coe_toGammaMF [NeZero N] (F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    ⇑(toGammaMF F) = ⇑F := rfl

/-- The weight-two law with character `χ` on `Γ₀(N)`. -/
def CharLaw (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) =
    χ ((γ 1 1 : ℤ) : ZMod N) * (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2 * f z

theorem slash_of_charLaw {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ} (hf : CharLaw χ f) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) : f ∣[(2 : ℤ)] γ = χ ((γ 1 1 : ℤ) : ZMod N) • f := by
  funext z
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply, hf γ hγ z]
  have hd := UpperHalfPlane.denom_ne_zero
    (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) z
  rw [ModularGroup.denom_apply] at hd
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast, Pi.smul_apply,
    smul_eq_mul]
  field_simp

/-- Weights changing by `χ` under the upper triangular matrices modulo `N`. -/
def IsCharWeight (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ) : Prop :=
  ∀ b : SL(2, ZMod N), b 1 0 = 0 → ∀ w,
    W (w ᵥ* ((b⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) = χ (b 1 1) * W w

/-- **Lifting upper triangular matrices**: every `b ∈ SL₂(ℤ/N)` with `b₁₀ = 0` is the reduction of an
element of `Γ₀(N)`. -/
theorem exists_lift_of_lower_eq_zero [NeZero N] (b : SL(2, ZMod N)) (hb : b 1 0 = 0) :
    ∃ β : SL(2, ℤ), β ∈ Gamma0 N ∧ redSL N β = b := by
  have hdet : b 0 0 * b 1 1 = 1 := by
    have := b.2
    rw [Matrix.det_fin_two, hb, mul_zero, sub_zero] at this
    exact this
  have hunit : IsUnit (((b 0 0).val : ℕ) : ZMod N) := by
    rw [ZMod.natCast_zmod_val]
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  have hcop : Nat.Coprime (b 0 0).val N := (ZMod.isUnit_iff_coprime _ _).mp hunit
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  set a₀ : ℤ := ((b 0 0).val : ℤ) with ha₀
  set m : ℤ := (((b 0 1 + (v : ZMod N)) * b 1 1).val : ℤ) with hm
  have hdetβ : Matrix.det !![a₀, a₀ * m - v; (N : ℤ), N * m + u] = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination huv
  let β : SL(2, ℤ) := ⟨!![a₀, a₀ * m - v; (N : ℤ), N * m + u], hdetβ⟩
  have h00 : (β : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a₀ := rfl
  have h01 : (β : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = a₀ * m - v := rfl
  have h10 : (β : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = N := rfl
  have h11 : (β : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = N * m + u := rfl
  have ha : ((a₀ : ℤ) : ZMod N) = b 0 0 := by simp [ha₀]
  have hmc : ((m : ℤ) : ZMod N) = (b 0 1 + (v : ZMod N)) * b 1 1 := by simp [hm]
  have h1 : ((u : ℤ) : ZMod N) * ((a₀ : ℤ) : ZMod N) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod N) huv
    push_cast at this
    simpa using this
  have hu : ((u : ℤ) : ZMod N) = b 1 1 := by
    rw [ha] at h1
    calc ((u : ℤ) : ZMod N) = ((u : ℤ) : ZMod N) * (b 0 0 * b 1 1) := by rw [hdet, mul_one]
      _ = (((u : ℤ) : ZMod N) * b 0 0) * b 1 1 := by ring
      _ = b 1 1 := by rw [h1, one_mul]
  refine ⟨β, ?_, ?_⟩
  · rw [Gamma0_mem, h10]
    simp
  · ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, redSL_apply, h00, ha]
    · simp only [Fin.zero_eta, Fin.mk_one, redSL_apply, h01]
      push_cast
      rw [ha, hmc]
      linear_combination (b 0 1 + (v : ZMod N)) * hdet
    · simp only [Fin.zero_eta, Fin.mk_one, redSL_apply, h10, hb]
      simp
    · simp only [Fin.mk_one, redSL_apply, h11]
      push_cast
      rw [hu]
      simp

/-- The upper triangular matrices modulo `N`. -/
abbrev BSub (N : ℕ) [NeZero N] : Type := {b : SL(2, ZMod N) // b 1 0 = 0}

theorem isUnit_lower_right [NeZero N] (b : BSub N) : IsUnit ((b.1 : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 1) := by
  have := b.1.2
  rw [Matrix.det_fin_two, b.2, mul_zero, sub_zero] at this
  exact isUnit_iff_exists_inv'.mpr ⟨_, this⟩

theorem mul_mem_BSub [NeZero N] (b b₀ : BSub N) : (b.1 * b₀.1) 1 0 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, b.2, b₀.2]
  ring

theorem mul_lower_right_BSub [NeZero N] (b b₀ : BSub N) :
    (b.1 * b₀.1) 1 1 = b.1 1 1 * b₀.1 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, b.2]
  ring

theorem inv_mem_BSub [NeZero N] (b : BSub N) : (b.1⁻¹ : SL(2, ZMod N)) 1 0 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [b.2]

/-- Right multiplication by an upper triangular matrix, as a permutation of `BSub N`. -/
def mulRightB [NeZero N] (b₀ : BSub N) : BSub N ≃ BSub N where
  toFun b := ⟨b.1 * b₀.1, mul_mem_BSub b b₀⟩
  invFun b := ⟨b.1 * b₀.1⁻¹, mul_mem_BSub b ⟨b₀.1⁻¹, inv_mem_BSub b₀⟩⟩
  left_inv b := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)

/-- The average of `W` against `χ⁻¹` over the upper triangular matrices. -/
def avgW [NeZero N] (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ)
    (w : Fin 2 → ZMod N) : ℂ :=
  (Fintype.card (BSub N) : ℂ)⁻¹ * ∑ b : BSub N,
    (χ (b.1 1 1))⁻¹ * W (w ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))

theorem avgW_zero [NeZero N] (χ : DirichletCharacter ℂ N) {W : (Fin 2 → ZMod N) → ℂ} (hW0 : W 0 = 0) :
    avgW χ W 0 = 0 := by
  simp [avgW, hW0]

theorem isCharWeight_avgW [NeZero N] (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ) :
    IsCharWeight χ (avgW χ W) := by
  intro b₀ hb₀ w
  set B₀ : BSub N := ⟨b₀, hb₀⟩
  have hχ0 : χ (b₀ 1 1) ≠ 0 := (isUnit_lower_right B₀).map χ |>.ne_zero
  unfold avgW
  rw [← mul_assoc, mul_comm (χ (b₀ 1 1)) _, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (mulRightB B₀) _ _ fun b => ?_
  have hb : χ (b.1 1 1) ≠ 0 := (isUnit_lower_right b).map χ |>.ne_zero
  simp only [mulRightB, Equiv.coe_fn_mk]
  rw [mul_lower_right_BSub b B₀, map_mul, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul,
    ← _root_.mul_inv_rev]
  have hB : (B₀ : SL(2, ZMod N)) = b₀ := rfl
  simp only [hB]
  field_simp

/-- The explicit constant term `-(π²/3) Σ_w W(w) + Σ_μ W(μ p) Z(μ)` at `p`. -/
def ctExpr [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (p : Fin 2 → ZMod N) : ℂ :=
  -(Real.pi : ℂ) ^ 2 / 3 * ∑ w, W w + ∑ μ : ZMod N, W (μ • p) * rowZ N μ

theorem ct_wpCombMF_eq_ctExpr [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (hW0 : W 0 = 0)
    (γ : SL(2, ℤ)) : ct (wpCombMF W) γ = ctExpr W (cperp N γ) :=
  ct_wpCombMF W hW0 γ

theorem ctExpr_avgW [NeZero N] (χ : DirichletCharacter ℂ N) (W : (Fin 2 → ZMod N) → ℂ)
    (p : Fin 2 → ZMod N) :
    ctExpr (avgW χ W) p = (Fintype.card (BSub N) : ℂ)⁻¹ * ∑ b : BSub N, (χ (b.1 1 1))⁻¹ *
      ctExpr W (p ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) := by
  have hS : ∀ b : BSub N, ∑ w, W (w ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) =
      ∑ w, W w := fun b =>
    Fintype.sum_equiv (vecMulEquivR b.1⁻¹) _ _ fun w => rfl
  have h1 : ∑ w, avgW χ W w = (Fintype.card (BSub N) : ℂ)⁻¹ *
      ∑ b : BSub N, (χ (b.1 1 1))⁻¹ * ∑ w, W w := by
    simp only [avgW]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, hS b]
  have h2 : ∑ μ : ZMod N, avgW χ W (μ • p) * rowZ N μ = (Fintype.card (BSub N) : ℂ)⁻¹ *
      ∑ b : BSub N, (χ (b.1 1 1))⁻¹ * ∑ μ : ZMod N,
        W (μ • (p ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) * rowZ N μ := by
    simp only [avgW, Finset.sum_mul, mul_assoc]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.smul_vecMul]
  have hC : ∑ b : BSub N, (χ (b.1 1 1))⁻¹ *
      ctExpr W (p ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) =
      -(Real.pi : ℂ) ^ 2 / 3 * (∑ b : BSub N, (χ (b.1 1 1))⁻¹ * ∑ w, W w) +
        ∑ b : BSub N, (χ (b.1 1 1))⁻¹ * ∑ μ : ZMod N,
          W (μ • (p ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) * rowZ N μ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ctExpr]
    ring
  rw [ctExpr, h1, h2, hC]
  ring

theorem cperp_mul [NeZero N] (β γ : SL(2, ℤ)) :
    cperp N (β * γ) = cperp N γ ᵥ* (((redSL N β)⁻¹ : SL(2, ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N)) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  funext j
  fin_cases j <;>
  · simp [cperp, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, redSL_apply]
    ring

theorem coe_eqRec_cusp {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : 𝒢 = ℋ) (f : CuspForm 𝒢 k) :
    ⇑(h ▸ f : CuspForm ℋ k) = ⇑f := by
  subst h
  rfl

/-- A cusp form for `Γ(N)` slashed by `γ ∈ SL₂(ℤ)` vanishes at `i∞`. -/
theorem tendsto_slash_cuspForm [NeZero N] (g : CuspForm (Gamma N) 2) (γ : SL(2, ℤ)) :
    Tendsto (⇑g ∣[(2 : ℤ)] γ) atImInfty (𝓝 0) := by
  have h := CuspFormClass.zero_at_infty ((conjAct_smul_Gamma γ) ▸
    CuspForm.translate g (SpecialLinearGroup.mapGL ℝ γ) : CuspForm (Gamma N) 2)
  rw [coe_eqRec_cusp, CuspForm.coe_translate] at h
  rw [ModularForm.SL_slash]
  exact h

theorem ct_eq_zero_of_coe_eq_cuspForm [NeZero N] (F : ModularForm (Gamma N) 2)
    (g : CuspForm (Gamma N) 2) (h : ⇑F = ⇑g) (γ : SL(2, ℤ)) : ct F γ = 0 := by
  apply ct_eq_of_tendsto
  rw [h]
  exact tendsto_slash_cuspForm g γ

theorem Gamma1_le_Gamma0' (N : ℕ) : Gamma1 N ≤ Gamma0 N := by
  intro γ hγ
  rw [Gamma1_mem] at hγ
  rw [Gamma0_mem]
  exact hγ.2.2

theorem smul_slash_SL (c : ℂ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (c • f) ∣[(2 : ℤ)] γ = c • (f ∣[(2 : ℤ)] γ) := by
  funext z
  simp only [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `ct F (β γ) = χ(β₁₁) ct F γ` for `β ∈ Γ₀(N)`. -/
theorem ct_mul_of_charLaw [NeZero N] {χ : DirichletCharacter ℂ N} (F : ModularForm (Gamma N) 2)
    (hF : CharLaw χ F) {β : SL(2, ℤ)} (hβ : β ∈ Gamma0 N) (γ : SL(2, ℤ)) :
    ct F (β * γ) = χ ((β 1 1 : ℤ) : ZMod N) * ct F γ := by
  apply ct_eq_of_tendsto
  rw [SlashAction.slash_mul, slash_of_charLaw hF hβ, smul_slash_SL]
  exact (tendsto_ct F γ).const_smul (χ ((β 1 1 : ℤ) : ZMod N))

/-- **The character decomposition**: a modular form of weight two for `Γ₁(N)` with character `χ` is a
cusp form with character `χ` plus `Σ_w W(w) ℘_w` for a weight `W` changing by `χ`. -/
theorem exists_char_decomposition [NeZero N] (χ : DirichletCharacter ℂ N)
    (F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) (hF : CharLaw χ F) :
    ∃ W : (Fin 2 → ZMod N) → ℂ, W 0 = 0 ∧ IsCharWeight χ W ∧
      ∃ g : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2, CharLaw χ g ∧
        ⇑F = ⇑g + wpComb N W := by
  obtain ⟨W, hW0, g0, hg0⟩ := exists_eq_cuspForm_add_wpComb (toGammaMF F)
  set W' := avgW χ W with hW'def
  have hW'0 : W' 0 = 0 := avgW_zero χ hW0
  have hW' : IsCharWeight χ W' := isCharWeight_avgW χ W
  have hFW : ∀ γ, ct (toGammaMF F) γ = ct (wpCombMF W) γ := by
    intro γ
    have h := ct_eq_zero_of_coe_eq_cuspForm (toGammaMF F - wpCombMF W) g0 (by
      rw [show ⇑(toGammaMF F - wpCombMF W) = ⇑(toGammaMF F) - ⇑(wpCombMF W) from rfl,
        coe_wpCombMF W hW0, hg0]
      ring) γ
    rw [ct_sub] at h
    exact sub_eq_zero.mp h
  have hlaw : CharLaw χ (toGammaMF F) := hF
  have hct : ∀ γ, ct (toGammaMF F - wpCombMF W') γ = 0 := by
    intro γ
    have hterm : ∀ b : BSub N, (χ (b.1 1 1))⁻¹ * ctExpr W (cperp N γ ᵥ*
        ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) = ct (toGammaMF F) γ := by
      intro b
      obtain ⟨β, hβ, hβb⟩ := exists_lift_of_lower_eq_zero b.1 b.2
      have h1 : cperp N γ ᵥ* ((b.1⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
          cperp N (β * γ) := by
        rw [cperp_mul, hβb]
      have hd : ((β 1 1 : ℤ) : ZMod N) = b.1 1 1 := by
        rw [← hβb]
        rfl
      have hne : χ (b.1 1 1) ≠ 0 := (isUnit_lower_right b).map χ |>.ne_zero
      rw [h1, ← ct_wpCombMF_eq_ctExpr W hW0, ← hFW, ct_mul_of_charLaw _ hlaw hβ, hd]
      field_simp
    rw [ct_sub, ct_wpCombMF_eq_ctExpr W' hW'0, hW'def, ctExpr_avgW,
      Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : Nonempty (BSub N) := ⟨⟨1, by simp⟩⟩
    have hcard : (Fintype.card (BSub N) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
    ring
  obtain ⟨g1, hg1⟩ := exists_cuspForm_of_ct_eq_zero _ hct
  have hg1' : ⇑g1 = ⇑F - wpComb N W' := by
    rw [hg1, show ⇑(toGammaMF F - wpCombMF W') = ⇑(toGammaMF F) - ⇑(wpCombMF W') from rfl,
      coe_wpCombMF W' hW'0, coe_toGammaMF]
  have hlawW : ∀ γ ∈ Gamma0 N, ∀ w, W' (w ᵥ* (((redSL N γ)⁻¹ : SL(2, ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N))) = χ ((γ 1 1 : ℤ) : ZMod N) * W' w := by
    intro γ hγ w
    rw [Gamma0_mem] at hγ
    exact hW' (redSL N γ) (by rw [redSL_apply]; exact hγ) w
  have hlawg : CharLaw χ (⇑F - wpComb N W') := by
    intro γ hγ z
    simp only [Pi.sub_apply]
    rw [hF γ hγ z, wpComb_smul_of_law W' χ hlawW hγ z]
    ring
  have hinv : ∀ γ ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)),
      (⇑F - wpComb N W') ∣[(2 : ℤ)] γ = ⇑F - wpComb N W' := by
    rintro _ ⟨δ, hδ, rfl⟩
    have hδ' : δ ∈ Gamma1 N := hδ
    have h := slash_of_charLaw hlawg (Gamma1_le_Gamma0' N hδ')
    change (⇑F - wpComb N W') ∣[(2 : ℤ)] δ = _
    rw [Gamma1_mem] at hδ'
    rw [h, hδ'.2.1, map_one, one_smul]
  refine ⟨W', hW'0, hW', ⟨⟨⇑F - wpComb N W', hinv⟩, ?_, ?_⟩, hlawg, ?_⟩
  · have := g1.holo'
    rw [show ⇑g1.toSlashInvariantForm = ⇑g1 from rfl, hg1'] at this
    exact this
  · intro c hc
    have hc' : IsCusp c (Gamma N : Subgroup (GL (Fin 2) ℝ)) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
      exact hc
    have := g1.zero_at_cusps' hc'
    rw [show g1.toFun = ⇑g1 from rfl, hg1'] at this
    exact this
  · funext z
    show F z = (F z - wpComb N W' z) + wpComb N W' z
    ring

end ZInQ.Contrib.EisensteinWt2
