import Mathlib

/-!
# Constant terms at the cusps of `Γ(N)` in weight two

For a modular form `F` of weight two for `Γ(N)` and `γ ∈ SL₂(ℤ)`, `ct F γ` is the value at `i∞` of
`F ∣[2] γ`. It depends only on the first column of `γ` modulo `N` (`ct_eq_of_col`) and is even in `γ`.

* `exists_cuspForm_of_ct_eq_zero`: if all constant terms vanish, `F` is a cusp form.
* `eq_zero_of_forall_ct_eq`: if all constant terms are equal, they vanish (the trace of `F` to
  `SL₂(ℤ)` is a modular form of weight two and level one, hence zero).
-/

noncomputable section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix Filter
open scoped MatrixGroups Topology Pointwise

namespace ZInQ.Contrib.EisensteinWt2

variable {N : ℕ}

theorem natCast_mem_strictPeriods_Gamma :
    (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [show (Gamma N : Subgroup (GL (Fin 2) ℝ)) = (Gamma N).map (SpecialLinearGroup.mapGL ℝ) from rfl,
    strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

/-- A modular form for `Γ(N)` tends to its value at `i∞`. -/
theorem tendsto_valueAtInfty_Gamma [NeZero N] (F : ModularForm (Gamma N) 2) :
    Tendsto F atImInfty (𝓝 (valueAtInfty F)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := ModularFormClass.tendsto_atImInfty F hN natCast_mem_strictPeriods_Gamma
  have h2 : valueAtInfty F = _ := h.limUnder_eq
  rw [h2]
  exact h

/-- `Γ(N)` is normalised by `SL₂(ℤ)`. -/
theorem conjAct_smul_Gamma (γ : SL(2, ℤ)) :
    ConjAct.toConjAct ((SpecialLinearGroup.mapGL ℝ γ)⁻¹) • (Gamma N : Subgroup (GL (Fin 2) ℝ)) =
      Gamma N := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct]
  show _ ∈ (Gamma N).map _ ↔ x ∈ (Gamma N).map _
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨δ, hδ, hδx⟩
    refine ⟨γ⁻¹ * δ * γ, by simpa using (Gamma_normal N).conj_mem δ hδ γ⁻¹, ?_⟩
    rw [map_mul, map_mul, hδx, map_inv]
    group
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨γ * δ * γ⁻¹, (Gamma_normal N).conj_mem δ hδ γ, by rw [map_mul, map_mul, map_inv]⟩

theorem coe_eqRec {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : 𝒢 = ℋ) (f : ModularForm 𝒢 k) :
    ⇑(h ▸ f : ModularForm ℋ k) = ⇑f := by
  subst h
  rfl

/-- `F ∣[2] γ` as a modular form for `Γ(N)`. -/
def slashSL (F : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) : ModularForm (Gamma N) 2 :=
  conjAct_smul_Gamma γ ▸ ModularForm.translate F (SpecialLinearGroup.mapGL ℝ γ)

theorem coe_slashSL (F : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) :
    ⇑(slashSL F γ) = ⇑F ∣[(2 : ℤ)] γ := by
  rw [slashSL, coe_eqRec, ModularForm.coe_translate, ModularForm.SL_slash]
  rfl

/-- The constant term of `F` at the cusp `γ ∞`. -/
def ct (F : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) : ℂ := valueAtInfty (⇑F ∣[(2 : ℤ)] γ)

theorem tendsto_ct [NeZero N] (F : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) :
    Tendsto (⇑F ∣[(2 : ℤ)] γ) atImInfty (𝓝 (ct F γ)) := by
  have h := tendsto_valueAtInfty_Gamma (slashSL F γ)
  rw [coe_slashSL] at h
  exact h

theorem ct_eq_of_tendsto [NeZero N] (F : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) {L : ℂ}
    (h : Tendsto (⇑F ∣[(2 : ℤ)] γ) atImInfty (𝓝 L)) : ct F γ = L :=
  tendsto_nhds_unique (tendsto_ct F γ) h

theorem slash_mem_Gamma (F : ModularForm (Gamma N) 2) {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma N) :
    ⇑F ∣[(2 : ℤ)] δ = ⇑F := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn F _ ⟨δ, hδ, rfl⟩

theorem ct_mul_left (F : ModularForm (Gamma N) 2) {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma N)
    (γ : SL(2, ℤ)) : ct F (δ * γ) = ct F γ := by
  unfold ct
  rw [SlashAction.slash_mul, slash_mem_Gamma F hδ]

theorem ct_mul_right (F : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) {δ : SL(2, ℤ)}
    (hδ : δ ∈ Gamma N) : ct F (γ * δ) = ct F γ := by
  have h : γ * δ = (γ * δ * γ⁻¹) * γ := by group
  rw [h, ct_mul_left F ((Gamma_normal N).conj_mem δ hδ γ)]

theorem slash_T_zpow_apply (f : ℍ → ℂ) (n : ℤ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] (ModularGroup.T ^ n)) τ = f ((n : ℝ) +ᵥ τ) := by
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_zpow_smul, ModularGroup.denom_apply]
  have h10 : ((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    rw [ModularGroup.coe_T_zpow]
    rfl
  have h11 : ((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    rw [ModularGroup.coe_T_zpow]
    rfl
  rw [h10, h11]
  simp

theorem ct_mul_T_zpow [NeZero N] (F : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) (n : ℤ) :
    ct F (γ * ModularGroup.T ^ n) = ct F γ := by
  apply ct_eq_of_tendsto
  rw [SlashAction.slash_mul]
  have hv : Tendsto (fun τ : ℍ => (n : ℝ) +ᵥ τ) atImInfty atImInfty := by
    unfold atImInfty
    rw [tendsto_comap_iff]
    have : (UpperHalfPlane.im ∘ fun τ : ℍ => (n : ℝ) +ᵥ τ) = UpperHalfPlane.im := by
      funext τ
      simp [UpperHalfPlane.vadd_im]
    rw [this]
    exact tendsto_comap
  refine ((tendsto_ct F γ).comp hv).congr fun τ => ?_
  simp only [Function.comp_apply]
  rw [slash_T_zpow_apply]

theorem slash_neg (f : ℍ → ℂ) (γ : SL(2, ℤ)) : f ∣[(2 : ℤ)] (-γ) = f ∣[(2 : ℤ)] γ := by
  funext τ
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, ModularGroup.SL_neg_smul,
    ModularGroup.denom_apply, ModularGroup.denom_apply, Matrix.SpecialLinearGroup.coe_neg]
  have h : ((((-(γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℤ) : ℂ) * (τ : ℂ) +
      (((-(γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) : ℂ)) =
      -((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℂ) * (τ : ℂ) +
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℂ)) := by
    simp only [Matrix.neg_apply, Int.cast_neg]
    ring
  rw [h, Even.neg_zpow ⟨-1, by norm_num⟩]

theorem ct_neg (F : ModularForm (Gamma N) 2) (γ : SL(2, ℤ)) : ct F (-γ) = ct F γ := by
  unfold ct
  rw [slash_neg]

/-- **The constant term depends only on the first column modulo `N`.** -/
theorem ct_eq_of_col [NeZero N] (F : ModularForm (Gamma N) 2) {γ γ' : SL(2, ℤ)}
    (h0 : ((γ 0 0 : ℤ) : ZMod N) = ((γ' 0 0 : ℤ) : ZMod N))
    (h1 : ((γ 1 0 : ℤ) : ZMod N) = ((γ' 1 0 : ℤ) : ZMod N)) : ct F γ = ct F γ' := by
  set u := γ⁻¹ * γ' with hu
  set b : ℤ := u 0 1 with hb
  set δ := u * ModularGroup.T ^ (-b) with hδ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hudet : u 0 0 * u 1 1 - u 0 1 * u 1 0 = 1 := by
    have := u.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hu00 : u 0 0 = γ 1 1 * γ' 0 0 - γ 0 1 * γ' 1 0 := by
    rw [hu, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hu10 : u 1 0 = -γ 1 0 * γ' 0 0 + γ 0 0 * γ' 1 0 := by
    rw [hu, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hu00' : ((u 0 0 : ℤ) : ZMod N) = 1 := by
    rw [hu00]
    push_cast
    rw [← h0, ← h1]
    have := congrArg (fun z : ℤ => (z : ZMod N)) hdet
    push_cast at this
    linear_combination this
  have hu10' : ((u 1 0 : ℤ) : ZMod N) = 0 := by
    rw [hu10]
    push_cast
    rw [← h0, ← h1]
    ring
  have hu11' : ((u 1 1 : ℤ) : ZMod N) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod N)) hudet
    push_cast at this
    rw [hu00', hu10'] at this
    linear_combination this
  have hδmem : δ ∈ Gamma N := by
    rw [Gamma_mem]
    have hT : ((ModularGroup.T ^ (-b) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -b; 0, 1] :=
      ModularGroup.coe_T_zpow (-b)
    simp only [hδ, Matrix.SpecialLinearGroup.coe_mul, hT, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    rw [hu00', hu10', hu11', ← hb]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hγ' : γ' = γ * δ * ModularGroup.T ^ b := by
    rw [hδ, hu]
    group
  rw [hγ', ct_mul_T_zpow, ct_mul_right F γ hδmem]

/-- **Vanishing constant terms**: a modular form for `Γ(N)` all of whose constant terms vanish is a
cusp form. -/
theorem exists_cuspForm_of_ct_eq_zero [NeZero N] (F : ModularForm (Gamma N) 2)
    (h : ∀ γ, ct F γ = 0) :
    ∃ g : CuspForm (Gamma N) 2, ⇑g = ⇑F := by
  refine ⟨⟨F.toSlashInvariantForm, F.holo', fun {c} hc => ?_⟩, rfl⟩
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
  intro γ _
  have hz := ModularForm.isZeroAtImInfty_of_valueAtInfty_eq_zero (slashSL F γ)
    (by rw [coe_slashSL]; exact h γ)
  rw [coe_slashSL] at hz
  exact hz

section trace

attribute [local instance] Fintype.ofFinite

/-- **The weight-two relation**: constant terms that are all equal vanish. -/
theorem eq_zero_of_forall_ct_eq [NeZero N] (F : ModularForm (Gamma N) 2) (c : ℂ)
    (hc : ∀ γ, ct F γ = c) : c = 0 := by
  classical
  set ℋ : Subgroup (GL (Fin 2) ℝ) := (SpecialLinearGroup.mapGL (R := ℤ) ℝ).range with hℋ
  have hT : ModularForm.trace ℋ F = 0 :=
    (rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero) _
  have hlim : Tendsto (⇑(ModularForm.trace ℋ F)) atImInfty
      (𝓝 (∑ _q : ↥ℋ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf ℋ, c)) := by
    rw [ModularForm.coe_trace, Finset.sum_fn]
    apply tendsto_finsetSum
    intro q _
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨γ, hγ⟩ := g.2
      have hq : SlashInvariantForm.quotientFunc F (QuotientGroup.mk g : ↥ℋ ⧸ _) =
          ⇑F ∣[(2 : ℤ)] γ⁻¹ := by
        funext τ
        show (⇑F ∣[(2 : ℤ)] ((g : GL (Fin 2) ℝ))⁻¹) τ = _
        rw [← hγ, ← map_inv, ModularForm.SL_slash]
        rfl
      rw [hq, ← hc γ⁻¹]
      exact tendsto_ct F γ⁻¹
  rw [hT] at hlim
  have h0 : Tendsto (⇑(0 : ModularForm ℋ 2)) atImInfty (𝓝 0) := by
    have : ⇑(0 : ModularForm ℋ 2) = fun _ => 0 := rfl
    rw [this]
    exact tendsto_const_nhds
  have hsum := tendsto_nhds_unique hlim h0
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (Finset.univ : Finset (↥ℋ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf ℋ)).card
      ≠ 0 := by
    rw [Finset.card_ne_zero]
    exact ⟨QuotientGroup.mk 1, Finset.mem_univ _⟩
  exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hcard)

end trace

end ZInQ.Contrib.EisensteinWt2
