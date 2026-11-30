import Mathlib

/-!
# Minimal models and the local polynomial

Point counts are invariant under a change of variables over a field. A Weierstrass model over a
discrete valuation ring whose discriminant has valuation less than `12` is minimal. Mathlib's local
polynomial of a curve over the fraction field is computed on any isomorphic minimal integral model.
-/

open WeierstrassCurve IsLocalRing Polynomial

namespace ZInQ.Manuscript.RC.Even.KatoLS

section Points

variable {F : Type*} [Field F]

lemma nonsingular_variableChange_iff (W : WeierstrassCurve F)
    (φ : WeierstrassCurve.VariableChange F) (x y : F) :
    (φ • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular (φ.u ^ 2 * x + φ.r) (φ.u ^ 3 * y + φ.u ^ 2 * φ.s * x + φ.t) := by
  have hu : (φ.u : F) ≠ 0 := φ.u.ne_zero
  have hinv : ((φ.u⁻¹ : Fˣ) : F) = (φ.u : F)⁻¹ := Units.val_inv_eq_inv_val _
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', Affine.equation_iff',
    Affine.equation_iff']
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, hinv]
  set u : F := (φ.u : F)
  have he : ∀ X Y : F, (u ^ 3 * Y + u ^ 2 * φ.s * X + φ.t) ^ 2 +
      W.a₁ * (u ^ 2 * X + φ.r) * (u ^ 3 * Y + u ^ 2 * φ.s * X + φ.t) +
      W.a₃ * (u ^ 3 * Y + u ^ 2 * φ.s * X + φ.t) -
      ((u ^ 2 * X + φ.r) ^ 3 + W.a₂ * (u ^ 2 * X + φ.r) ^ 2 + W.a₄ * (u ^ 2 * X + φ.r) +
        W.a₆) =
      u ^ 6 * (Y ^ 2 + u⁻¹ * (W.a₁ + 2 * φ.s) * X * Y + u⁻¹ ^ 3 * (W.a₃ + φ.r * W.a₁ + 2 * φ.t) * Y -
        (X ^ 3 + u⁻¹ ^ 2 * (W.a₂ - φ.s * W.a₁ + 3 * φ.r - φ.s ^ 2) * X ^ 2 +
          u⁻¹ ^ 4 * (W.a₄ - φ.s * W.a₃ + 2 * φ.r * W.a₂ - (φ.t + φ.r * φ.s) * W.a₁ +
            3 * φ.r ^ 2 - 2 * φ.s * φ.t) * X +
          u⁻¹ ^ 6 * (W.a₆ + φ.r * W.a₄ + φ.r ^ 2 * W.a₂ + φ.r ^ 3 - φ.t * W.a₃ - φ.t ^ 2 -
            φ.r * φ.t * W.a₁))) := by
    intro X Y
    field_simp
    ring
  have hy : 2 * (u ^ 3 * y + u ^ 2 * φ.s * x + φ.t) + W.a₁ * (u ^ 2 * x + φ.r) + W.a₃ =
      u ^ 3 * (2 * y + u⁻¹ * (W.a₁ + 2 * φ.s) * x + u⁻¹ ^ 3 * (W.a₃ + φ.r * W.a₁ + 2 * φ.t)) := by
    field_simp
    ring
  have hx : W.a₁ * (u ^ 3 * y + u ^ 2 * φ.s * x + φ.t) -
      (3 * (u ^ 2 * x + φ.r) ^ 2 + 2 * W.a₂ * (u ^ 2 * x + φ.r) + W.a₄) =
      u ^ 4 * ((u⁻¹ * (W.a₁ + 2 * φ.s) * y -
        (3 * x ^ 2 + 2 * (u⁻¹ ^ 2 * (W.a₂ - φ.s * W.a₁ + 3 * φ.r - φ.s ^ 2)) * x +
          u⁻¹ ^ 4 * (W.a₄ - φ.s * W.a₃ + 2 * φ.r * W.a₂ - (φ.t + φ.r * φ.s) * W.a₁ +
            3 * φ.r ^ 2 - 2 * φ.s * φ.t))) -
        φ.s * u⁻¹ * (2 * y + u⁻¹ * (W.a₁ + 2 * φ.s) * x +
          u⁻¹ ^ 3 * (W.a₃ + φ.r * W.a₁ + 2 * φ.t))) := by
    field_simp
    ring
  rw [he, hy, hx]
  have h6 : u ^ 6 ≠ 0 := pow_ne_zero _ hu
  have h4 : u ^ 4 ≠ 0 := pow_ne_zero _ hu
  have h3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
  simp only [mul_eq_zero, h6, h4, h3, false_or, ne_eq]
  refine and_congr_right fun _ => ?_
  by_cases hB : 2 * y + u⁻¹ * (W.a₁ + 2 * φ.s) * x + u⁻¹ ^ 3 * (W.a₃ + φ.r * W.a₁ + 2 * φ.t) = 0
  · simp only [hB, mul_zero, sub_zero, not_true_eq_false, or_false]
  · simp only [hB, not_false_eq_true, or_true]

/-- The bijection of affine points induced by a change of variables over a field. -/
noncomputable def pointEquivVariableChange (W : WeierstrassCurve F)
    (φ : WeierstrassCurve.VariableChange F) :
    (φ • W).toAffine.Point ≃ W.toAffine.Point where
  toFun P := match P with
    | .zero => .zero
    | .some x y h => .some _ _ ((nonsingular_variableChange_iff W φ x y).mp h)
  invFun P := match P with
    | .zero => .zero
    | .some x y h => .some ((φ.u : F)⁻¹ ^ 2 * (x - φ.r))
        ((φ.u : F)⁻¹ ^ 3 * (y - φ.t - φ.s * (x - φ.r))) (by
          rw [nonsingular_variableChange_iff]
          have hu : (φ.u : F) ≠ 0 := φ.u.ne_zero
          convert h using 1
          · field_simp
            ring
          · field_simp
            ring)
  left_inv P := by
    have hu : (φ.u : F) ≠ 0 := φ.u.ne_zero
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp only [Affine.Point.some.injEq]
      constructor
      · field_simp
        ring
      · field_simp
        ring
  right_inv P := by
    have hu : (φ.u : F) ≠ 0 := φ.u.ne_zero
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp only [Affine.Point.some.injEq]
      constructor
      · field_simp
        ring
      · field_simp
        ring

/-- Points are invariant under a change of variables over a field. -/
theorem natCard_point_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (φ : WeierstrassCurve.VariableChange F) :
    Nat.card (φ • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr (pointEquivVariableChange W φ)

end Points

lemma splits_quadratic_iff {k : Type*} [Field k] (hk : ringChar k ≠ 2) (V : WeierstrassCurve k)
    (hc : V.c₄ ≠ 0) :
    (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
      C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)).Splits ↔ IsSquare (-(V.c₄ * V.c₆)) := by
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  have key : (V.a₁ * V.c₄) ^ 2 + 4 * V.c₄ * (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄) =
      -(V.c₄ * V.c₆) := by
    simp only [c₄, c₆, b₂]
    ring
  constructor
  · intro hs
    have hdeg : (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
        C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)).degree ≠ 0 := by
      rw [degree_sub_eq_left_of_degree_lt, degree_add_eq_left_of_degree_lt, degree_C_mul_X_pow 2 hc]
      · decide
      · rw [degree_C_mul_X_pow 2 hc]
        exact (degree_C_mul_X_le _).trans_lt (by decide)
      · rw [degree_add_eq_left_of_degree_lt, degree_C_mul_X_pow 2 hc]
        · exact degree_C_le.trans_lt (by decide)
        · rw [degree_C_mul_X_pow 2 hc]
          exact (degree_C_mul_X_le _).trans_lt (by decide)
    obtain ⟨z, hz⟩ := hs.exists_eval_eq_zero hdeg
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hz
    refine ⟨2 * V.c₄ * z + V.a₁ * V.c₄, ?_⟩
    rw [← key]
    linear_combination (-4 * V.c₄) * hz
  · rintro ⟨w, hw⟩
    set z₁ := (-(V.a₁ * V.c₄) + w) / (2 * V.c₄)
    set z₂ := (-(V.a₁ * V.c₄) - w) / (2 * V.c₄)
    have e1 : V.a₁ * V.c₄ = -(V.c₄ * (z₁ + z₂)) := by
      simp only [z₁, z₂]
      field_simp
      ring
    have e2 : 54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄ = -(V.c₄ * z₁ * z₂) := by
      simp only [z₁, z₂]
      field_simp
      linear_combination key + hw
    have hf : C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
        C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄) = C V.c₄ * (X - C z₁) * (X - C z₂) := by
      rw [e1, e2]
      simp only [C_neg, C_mul, C_add]
      ring
    rw [hf]
    exact ((Splits.C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDedekindDomain HeightOneSpectrum in
/-- A model with `v(Δ) < 12` is minimal. -/
theorem isMinimal_baseChange_of_Δ_notMem (W : WeierstrassCurve R)
    (hΔ : W.Δ ∉ (maximalIdeal R) ^ 12) : (W.baseChange K).IsMinimal R := by
  have h1 : IsIntegral R (W.baseChange K) := ⟨W, rfl⟩
  constructor
  refine ⟨by simpa only [one_smul] using h1, fun C hC _ => ?_⟩
  dsimp only at hC ⊢
  rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral (hW := hC),
    valuation_Δ_aux_eq_of_isIntegral (hW := h1), variableChange_Δ, map_mul, map_pow]
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  by_cases hle : v ((C.u⁻¹ : Kˣ) : K) ≤ 1
  · exact mul_le_of_le_one_left' (pow_le_one' hle 12)
  · exfalso
    rw [not_le] at hle
    have hu : v (C.u : K) < 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀] at hle
      rcases eq_or_ne (v (C.u : K)) 0 with h0 | hx
      · rw [h0]; exact zero_lt_one
      · exact (one_lt_inv₀ (zero_lt_iff.mpr hx)).mp hle
    obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu.le
    obtain ⟨d, hd⟩ := Δ_integral_of_isIntegral R (C • W.baseChange K)
    have ha_mem : a ∈ maximalIdeal R := by
      have := (valuation_lt_one_iff_mem (K := K) (IsDiscreteValuationRing.maximalIdeal R) a).mp
      exact this (show v (algebraMap R K a) < 1 by rw [ha]; exact hu)
    have hW : W.Δ = a ^ 12 * d := by
      apply IsFractionRing.injective R K
      have hΔK : (W.baseChange K).Δ = algebraMap R K W.Δ := by
        simp [baseChange, map_Δ]
      rw [variableChange_Δ, hΔK] at hd
      rw [map_mul, map_pow, ha, hd, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    exact hΔ (hW ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ha_mem 12))

open IsDedekindDomain HeightOneSpectrum

lemma val_Δ_le_of_isMinimal (M : WeierstrassCurve K) [IsMinimal R M] (C : VariableChange K)
    [hC : IsIntegral R (C • M)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • M).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) M.Δ := by
  have hmax := (IsMinimal.val_Δ_maximal (R := R) (W := M))
  have h := hmax.2 (j := C) hC
  have hle : valuation_Δ_aux R (C • M) ≤ valuation_Δ_aux R ((1 : VariableChange K) • M) := by
    rcases le_total (valuation_Δ_aux R ((1 : VariableChange K) • M))
      (valuation_Δ_aux R (C • M)) with h' | h'
    · exact h h'
    · exact h'
  have h1 : IsIntegral R ((1 : VariableChange K) • M) := by rw [one_smul]; infer_instance
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral (hW := hC),
    valuation_Δ_aux_eq_of_isIntegral (hW := h1), one_smul] at hle
  exact hle

lemma exists_unit_of_isMinimal (M N : WeierstrassCurve K) [IsMinimal R M] [IsMinimal R N]
    (ψ : VariableChange K) (hψ : ψ • M = N) (hN : N.Δ ≠ 0) :
    ∃ u : Rˣ, algebraMap R K u = ψ.u := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hI1 : IsIntegral R (ψ • M) := by rw [hψ]; infer_instance
  have hI2 : IsIntegral R (ψ⁻¹ • N) := by rw [inv_smul_eq_iff.mpr hψ.symm]; infer_instance
  have h1 := val_Δ_le_of_isMinimal (R := R) M ψ
  have h2 := val_Δ_le_of_isMinimal (R := R) N ψ⁻¹
  rw [hψ] at h1
  rw [inv_smul_eq_iff.mpr hψ.symm] at h2
  have heq : v N.Δ = v M.Δ := le_antisymm h1 h2
  rw [← hψ, variableChange_Δ, map_mul, map_pow] at heq
  have hM0 : v M.Δ ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    intro h0
    apply hN
    rw [← hψ, variableChange_Δ, h0, mul_zero]
  have hpow : v ((ψ.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hM0 (by rw [one_mul]; exact heq)
  have hu1 : v ((ψ.u⁻¹ : Kˣ) : K) = 1 := by
    rcases lt_trichotomy (v ((ψ.u⁻¹ : Kˣ) : K)) 1 with hl | he | hg
    · exact absurd hpow (pow_lt_one₀ zero_le hl (by norm_num)).ne
    · exact he
    · exact absurd hpow (one_lt_pow₀ hg (by norm_num)).ne'
  have hu : v (ψ.u : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at hu1
    exact hu1
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu.le
  have hunit : IsUnit a := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have := (valuation_lt_one_iff_mem (K := K) (IsDiscreteValuationRing.maximalIdeal R) a).mpr hmem
    have h' : v (algebraMap R K a) < 1 := this
    rw [ha, hu] at h'
    exact lt_irrefl _ h'
  exact ⟨hunit.unit, by rw [IsUnit.unit_spec, ha]⟩

lemma exists_variableChange_integralModel (M : WeierstrassCurve K) [IsMinimal R M]
    (W : WeierstrassCurve R) [IsMinimal R (W.baseChange K)] (ψ : VariableChange K)
    (hψ : ψ • M = W.baseChange K) (hΔ : W.Δ ≠ 0) :
    ∃ CR : VariableChange R, CR • integralModel R M = W := by
  have hN : (W.baseChange K).Δ ≠ 0 := by
    simp only [baseChange, map_Δ]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hΔ
  obtain ⟨u, hu⟩ := exists_unit_of_isMinimal (R := R) M (W.baseChange K) ψ hψ hN
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral hψ hu
  have hIW : integralModel R (W.baseChange K) = W :=
    map_injective (IsFractionRing.injective R K) (baseChange_integralModel_eq R (W.baseChange K))
  refine ⟨CR, map_injective (IsFractionRing.injective R K) ?_⟩
  change (CR • integralModel R M).map (algebraMap R K) = W.map (algebraMap R K)
  rw [← map_variableChange]
  change CR.baseChange K • (integralModel R M).baseChange K = W.baseChange K
  rw [hCR, baseChange_integralModel_eq, hψ]


lemma val_algebraMap_lt_one_iff (r : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) < 1 ↔
      residue R r = 0 := by
  rw [residue_eq_zero_iff]
  exact valuation_lt_one_iff_mem _ r

lemma val_algebraMap_eq_one_iff (r : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) = 1 ↔
      residue R r ≠ 0 := by
  rw [ne_eq, ← val_algebraMap_lt_one_iff (K := K)]
  have := valuation_le_one (K := K) (IsDiscreteValuationRing.maximalIdeal R) r
  exact ⟨fun h h' => absurd h (ne_of_lt h'), fun h => le_antisymm this (not_lt.mp h)⟩

lemma hasGoodReduction_iff_residue (M : WeierstrassCurve K) [IsMinimal R M] :
    M.HasGoodReduction R ↔ residue R (integralModel R M).Δ ≠ 0 := by
  rw [hasGoodReduction_iff, ← integralModel_Δ_eq R M, val_algebraMap_eq_one_iff]
  exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

lemma hasMultiplicativeReduction_iff_residue (M : WeierstrassCurve K) [IsMinimal R M] :
    M.HasMultiplicativeReduction R ↔
      residue R (integralModel R M).Δ = 0 ∧ residue R (integralModel R M).c₄ ≠ 0 := by
  rw [hasMultiplicativeReduction_iff, ← integralModel_Δ_eq R M, ← integralModel_c₄_eq R M,
    val_algebraMap_eq_one_iff, val_algebraMap_lt_one_iff]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨inferInstance, h.1, h.2⟩⟩

lemma hasSplitMultiplicativeReduction_iff_residue (M : WeierstrassCurve K) [IsMinimal R M] :
    M.HasSplitMultiplicativeReduction R ↔ M.HasMultiplicativeReduction R ∧
      letI V := (integralModel R M).map (residue R)
      (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
        C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)).Splits := by
  rw [hasSplitMultiplicativeReduction_iff]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, ResidueField.algebraMap_eq, map_c₄, map_a₁, map_a₂, map_b₂, map_b₄, map_b₆,
    map_sub, map_add, map_mul, map_ofNat, Polynomial.map_ofNat]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩

lemma isSquare_sq_mul_iff {k : Type*} [Field k] {c x : k} (hc : c ≠ 0) :
    IsSquare (c ^ 2 * x) ↔ IsSquare x := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w / c, ?_⟩
    field_simp
    linear_combination hw
  · rintro ⟨w, hw⟩
    exact ⟨c * w, by rw [hw]; ring⟩

open Classical in
/-- Mathlib's local polynomial, computed on an isomorphic minimal integral model `W`. -/
theorem localPolynomial_eq_of_variableChange (E : WeierstrassCurve K) (W : WeierstrassCurve R)
    (hW : (W.baseChange K).IsMinimal R) (φ : WeierstrassCurve.VariableChange K)
    (hφ : φ • E = W.baseChange K)
    (h2 : ringChar (ResidueField R) ≠ 2 ∨ residue R W.c₄ = 0) (hΔ0 : W.Δ ≠ 0) :
    E.localPolynomial R =
      if residue R W.Δ ≠ 0 then
        1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
            (Nat.card (W.map (residue R)).toAffine.Point : ℤ)) * X +
          Polynomial.C (Nat.card (ResidueField R) : ℤ) * X ^ 2
      else if residue R W.c₄ ≠ 0 ∧ IsSquare (-(residue R W.c₄ * residue R W.c₆)) then 1 - X
      else if residue R W.c₄ ≠ 0 then 1 + X
      else 1 := by
  set C₀ := (E.exists_isMinimal R).choose
  have hM : E.minimal R = C₀ • E := rfl
  have hψ : (φ * C₀⁻¹) • E.minimal R = W.baseChange K := by
    rw [hM, mul_smul, inv_smul_smul, hφ]
  obtain ⟨CR, hCR⟩ := exists_variableChange_integralModel (E.minimal R) W _ hψ hΔ0
  set I := integralModel R (E.minimal R) with hI
  set e := residue R ((CR.u⁻¹ : Rˣ) : R) with he_def
  have he : e ≠ 0 := ((Units.isUnit _).map (residue R)).ne_zero
  have hΔ : residue R W.Δ = e ^ 12 * residue R I.Δ := by
    rw [← hCR, variableChange_Δ, map_mul, map_pow]
  have hc4 : residue R W.c₄ = e ^ 4 * residue R I.c₄ := by
    rw [← hCR, variableChange_c₄, map_mul, map_pow]
  have hc6 : residue R W.c₆ = e ^ 6 * residue R I.c₆ := by
    rw [← hCR, variableChange_c₆, map_mul, map_pow]
  have hcard : Nat.card ((E.minimal R).reduction R).toAffine.Point =
      Nat.card (W.map (residue R)).toAffine.Point := by
    rw [← hCR, ← map_variableChange, natCard_point_variableChange]
    rfl
  have hgood : (E.minimal R).HasGoodReduction R ↔ residue R W.Δ ≠ 0 := by
    rw [hasGoodReduction_iff_residue, hΔ]
    exact ⟨fun h => mul_ne_zero (pow_ne_zero _ he) h, fun h h0 => h (by rw [h0, mul_zero])⟩
  have hc4' : residue R W.c₄ ≠ 0 ↔ residue R I.c₄ ≠ 0 := by
    rw [hc4]
    exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ he) h⟩
  have hmult : (E.minimal R).HasMultiplicativeReduction R ↔
      residue R W.Δ = 0 ∧ residue R W.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff_residue, hΔ, hc4', mul_eq_zero,
      or_iff_right (pow_ne_zero _ he)]
  have hsplit : residue R W.Δ = 0 → ((E.minimal R).HasSplitMultiplicativeReduction R ↔
      residue R W.c₄ ≠ 0 ∧ IsSquare (-(residue R W.c₄ * residue R W.c₆))) := by
    intro hg
    rw [hasSplitMultiplicativeReduction_iff_residue, hmult]
    constructor
    · rintro ⟨⟨_, hc⟩, hs⟩
      refine ⟨hc, ?_⟩
      have hk := h2.resolve_right hc
      have hc' : (I.map (residue R)).c₄ ≠ 0 := by rw [map_c₄]; exact hc4'.mp hc
      have := (splits_quadratic_iff hk (I.map (residue R)) hc').mp hs
      rw [map_c₄, map_c₆] at this
      rw [hc4, hc6, show -(e ^ 4 * residue R I.c₄ * (e ^ 6 * residue R I.c₆)) =
        (e ^ 5) ^ 2 * -(residue R I.c₄ * residue R I.c₆) by ring,
        isSquare_sq_mul_iff (pow_ne_zero 5 he)]
      exact this
    · rintro ⟨hc, hs⟩
      refine ⟨⟨hg, hc⟩, ?_⟩
      have hk := h2.resolve_right hc
      have hc' : (I.map (residue R)).c₄ ≠ 0 := by rw [map_c₄]; exact hc4'.mp hc
      refine (splits_quadratic_iff hk (I.map (residue R)) hc').mpr ?_
      rw [map_c₄, map_c₆]
      rw [hc4, hc6, show -(e ^ 4 * residue R I.c₄ * (e ^ 6 * residue R I.c₆)) =
        (e ^ 5) ^ 2 * -(residue R I.c₄ * residue R I.c₆) by ring,
        isSquare_sq_mul_iff (pow_ne_zero 5 he)] at hs
      exact hs
  simp only [localPolynomial]
  by_cases hg : residue R W.Δ = 0
  · have hng : ¬ (E.minimal R).HasGoodReduction R := fun h => hgood.mp h hg
    simp only [hng, hg, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hs : residue R W.c₄ ≠ 0 ∧ IsSquare (-(residue R W.c₄ * residue R W.c₆))
    · have hs' := (hsplit hg).mpr hs
      simp only [hs', ↓reduceIte, ne_eq] at hs ⊢
      simp only [hs, not_false_eq_true, and_self, ↓reduceIte]
    · have hs' : ¬ (E.minimal R).HasSplitMultiplicativeReduction R := mt (hsplit hg).mp hs
      simp only [hs', ↓reduceIte, ne_eq] at hs ⊢
      by_cases hc : residue R W.c₄ = 0
      · have hm : ¬ (E.minimal R).HasMultiplicativeReduction R := fun h => (hmult.mp h).2 hc
        simp only [hm, hc, not_true_eq_false, false_and, ↓reduceIte]
      · have hm : (E.minimal R).HasMultiplicativeReduction R := hmult.mpr ⟨hg, hc⟩
        have hsq : ¬ IsSquare (-(residue R W.c₄ * residue R W.c₆)) := fun h => hs ⟨hc, h⟩
        simp only [hm, hc, hsq, not_false_eq_true, true_and, ↓reduceIte]
  · have hgd : (E.minimal R).HasGoodReduction R := hgood.mpr hg
    simp only [hgd, hg, ne_eq, not_false_eq_true, ↓reduceIte, hcard]

end ZInQ.Manuscript.RC.Even.KatoLS
