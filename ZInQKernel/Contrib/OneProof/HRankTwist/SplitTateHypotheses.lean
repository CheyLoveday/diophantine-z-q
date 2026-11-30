import Mathlib

/-!
# Split multiplicative reduction gives the Tate-curve hypotheses

Let `p` be an odd prime and let `W` be an elliptic curve over `ℚ_[p]` with split multiplicative
reduction in Mathlib's sense (`WeierstrassCurve.HasSplitMultiplicativeReduction ℤ_[p]`). We prove
that `-c₄ / c₆` is a square in `ℚ_[p]` and that `1 < ‖j‖`. These are the hypotheses (iii) (Hasse
invariant `γ ≡ -c₄/c₆` trivial modulo squares) and (ii) (`|j| > 1`) of Roquette's criterion for
an elliptic curve to be isomorphic to a Tate curve.

## Method

Mathlib's `HasSplitMultiplicativeReduction` is stated on the integral model `V` of `W`:
`v(c₄) = 1`, `v(Δ) < 1`, and the reduction of the quadratic
`f = c₄ X² + a₁ c₄ X - (54 b₆ - 3 b₂ b₄ + a₂ c₄)` splits over the residue field.
1. Lift a residue root of `f` to `r ∈ ℤ_[p]`, so that `f(r)` lies in the maximal ideal.
2. The ring identity `(c₄ (2 r + a₁))² = 4 c₄ f(r) - c₄ c₆` holds for every Weierstrass curve.
3. From `1728 Δ = c₄³ - c₆²` and `v(Δ) < 1`, `c₆` is a unit.
4. Hensel's lemma for `X² + c₄ c₆` at `s = c₄ (2 r + a₁)` gives `z` with `z² = -c₄ c₆`, so
   `-c₄ / c₆ = (z / c₆)²`.
5. `‖j‖ = ‖c₄‖³ / ‖Δ‖ = 1 / ‖Δ‖ > 1`.

The statements below assume `p ≠ 2`, matching the odd-`p` scope of the row they serve. The
argument itself does not use this hypothesis.

The last section checks that the hypothesis is met by `E_l : y² = x (x - l) (x + 3 l)` at
`p = 3` for every `l ≡ 2 mod 3`. It proves a converse constructor
(`hasSplit_of_integral`): an integral model with `c₄` a unit, `Δ` in the maximal ideal and
split reduced quadratic has split multiplicative reduction. Minimality comes from `c₄` being a
unit (`isMinimal_of_valuation_c₄_eq_one`).
-/

set_option autoImplicit false

namespace ZInQ.HRankTwist.SplitTate

open Polynomial IsDedekindDomain.HeightOneSpectrum

/-- The discriminant identity for Mathlib's split quadratic, valid over any commutative ring. -/
theorem sq_c₄_two_mul_add_a₁ {R : Type*} [CommRing R] (V : WeierstrassCurve R) (r : R) :
    (V.c₄ * (2 * r + V.a₁)) ^ 2 =
      4 * V.c₄ * (V.c₄ * r ^ 2 + V.a₁ * V.c₄ * r -
        (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)) - V.c₄ * V.c₆ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem mem_maximalIdeal_iff_norm_lt_one (x : ℤ_[p]) :
    x ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ ‖x‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

theorem norm_eq_one_iff_notMem (x : ℤ_[p]) :
    ‖x‖ = 1 ↔ x ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [mem_maximalIdeal_iff_norm_lt_one, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (PadicInt.norm_le_one x) h⟩

theorem norm_lt_one_of_valuation_lt_one (x : ℤ_[p])
    (h : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      (algebraMap ℤ_[p] ℚ_[p] x) < 1) : ‖x‖ < 1 := by
  rw [valuation_of_algebraMap] at h
  rw [← mem_maximalIdeal_iff_norm_lt_one]
  exact (intValuation_lt_one_iff_mem _ x).mp h

theorem norm_eq_one_of_valuation_eq_one (x : ℤ_[p])
    (h : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      (algebraMap ℤ_[p] ℚ_[p] x) = 1) : ‖x‖ = 1 := by
  rw [valuation_of_algebraMap] at h
  rw [norm_eq_one_iff_notMem]
  exact intValuation_eq_one_iff.mp h

/-- The integral core: for a Weierstrass curve over `ℤ_[p]` with `c₄` a unit, `Δ` in the maximal
ideal and split reduced quadratic, `c₆` is a unit and `-c₄ c₆` is a square. -/
theorem norm_c₆_eq_one_and_exists_sq (V : WeierstrassCurve ℤ_[p]) (hc₄ : ‖V.c₄‖ = 1)
    (hΔ : ‖V.Δ‖ < 1)
    (hs : (Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]))
      (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
        C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄))).Splits) :
    ‖V.c₆‖ = 1 ∧ ∃ z : ℤ_[p], z ^ 2 = -V.c₄ * V.c₆ := by
  have hm : (IsLocalRing.maximalIdeal ℤ_[p]).IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hc₄m : V.c₄ ∉ IsLocalRing.maximalIdeal ℤ_[p] := (norm_eq_one_iff_notMem _).mp hc₄
  have hΔm : V.Δ ∈ IsLocalRing.maximalIdeal ℤ_[p] := (mem_maximalIdeal_iff_norm_lt_one _).mpr hΔ
  -- `c₆` is a unit
  have hc₆m : V.c₆ ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro h6
    apply hc₄m
    apply hm.mem_of_pow_mem 3
    have hrel : V.c₄ ^ 3 = V.c₆ ^ 2 + 1728 * V.Δ := by
      rw [V.c_relation]
      ring
    rw [hrel]
    exact Ideal.add_mem _ (Ideal.pow_mem_of_mem _ h6 2 two_pos) (Ideal.mul_mem_left _ _ hΔm)
  refine ⟨(norm_eq_one_iff_notMem _).mpr hc₆m, ?_⟩
  -- a residue root of the split quadratic
  set g := Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]))
      (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
        C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)) with hg
  have hlead : IsLocalRing.residue ℤ_[p] V.c₄ ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff]
    exact hc₄m
  have hdeg : g.degree ≠ 0 := by
    rw [hg, IsLocalRing.ResidueField.algebraMap_eq, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, map_C, map_C, map_C, map_X,
      sub_eq_add_neg, ← C_neg, degree_quadratic hlead]
    decide
  obtain ⟨ρ, hρ⟩ := hs.exists_eval_eq_zero hdeg
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective ρ
  rw [hg, IsLocalRing.ResidueField.algebraMap_eq, Polynomial.eval_map,
    Polynomial.eval₂_at_apply, IsLocalRing.residue_eq_zero_iff] at hρ
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hρ
  set fr := V.c₄ * r ^ 2 + V.a₁ * V.c₄ * r - (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)
    with hfr
  set s := V.c₄ * (2 * r + V.a₁) with hsdef
  have key : s ^ 2 = 4 * V.c₄ * fr - V.c₄ * V.c₆ := sq_c₄_two_mul_add_a₁ V r
  -- `s` is a unit
  have hum : -V.c₄ * V.c₆ ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro h
    rw [neg_mul, Ideal.neg_mem_iff] at h
    rcases hm.mem_or_mem h with h | h
    · exact hc₄m h
    · exact hc₆m h
  have h4m : 4 * V.c₄ * fr ∈ IsLocalRing.maximalIdeal ℤ_[p] := Ideal.mul_mem_left _ _ hρ
  have hsm : s ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro h
    apply hum
    have hs2 : -V.c₄ * V.c₆ = s ^ 2 - 4 * V.c₄ * fr := by
      rw [key]
      ring
    rw [hs2]
    exact Ideal.sub_mem _ (Ideal.pow_mem_of_mem _ h 2 two_pos) h4m
  have hsn : ‖s‖ = 1 := (norm_eq_one_iff_notMem _).mpr hsm
  -- Hensel's lemma
  set F : ℤ_[p][X] := X ^ 2 - C (-V.c₄ * V.c₆) with hF
  have hFs : aeval s F = 4 * V.c₄ * fr := by
    rw [hF, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, key]
    ring
  have hF's : aeval s (derivative F) = 2 * s := by
    rw [hF, derivative_sub, derivative_C, sub_zero, derivative_X_pow, map_mul, map_pow,
      aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
    norm_num
  have h2 : (0 : ℝ) < ‖(2 : ℤ_[p])‖ := norm_pos_iff.mpr two_ne_zero
  have hnorm : ‖aeval s F‖ < ‖aeval s (derivative F)‖ ^ 2 := by
    rw [hFs, hF's, norm_mul (2 : ℤ_[p]) s, norm_mul (4 * V.c₄) fr, norm_mul (4 : ℤ_[p]) V.c₄,
      hsn, hc₄, mul_one, mul_one,
      show (4 : ℤ_[p]) = 2 * 2 by norm_num, norm_mul, ← pow_two]
    exact mul_lt_of_lt_one_right (pow_pos h2 2)
      ((mem_maximalIdeal_iff_norm_lt_one _).mp hρ)
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_⟩
  rw [hF, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at hz
  exact hz

/-- **Bridge B1 (odd `p`).** Split multiplicative reduction over `ℤ_[p]` gives Roquette's
hypotheses (iii) and (ii): `-c₄ / c₆` is a square in `ℚ_[p]`, and `1 < ‖j‖`. -/
theorem isSquare_neg_c₄_div_c₆_and_one_lt_norm_j_of_hasSplitMultiplicativeReduction
    [Fact (p ≠ 2)] (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic]
    (h : W.HasSplitMultiplicativeReduction ℤ_[p]) :
    IsSquare (-W.c₄ / W.c₆) ∧ 1 < ‖W.j‖ := by
  set V := W.integralModel ℤ_[p] with hV
  have ec₄ : W.c₄ = (V.c₄ : ℚ_[p]) := by
    rw [← PadicInt.algebraMap_apply, hV, WeierstrassCurve.integralModel_c₄_eq]
  have ec₆ : W.c₆ = (V.c₆ : ℚ_[p]) := by
    rw [← PadicInt.algebraMap_apply, hV, WeierstrassCurve.integralModel_c₆_eq]
  have eΔ : W.Δ = (V.Δ : ℚ_[p]) := by
    rw [← PadicInt.algebraMap_apply, hV, WeierstrassCurve.integralModel_Δ_eq]
  have hc₄ : ‖V.c₄‖ = 1 := by
    apply norm_eq_one_of_valuation_eq_one
    rw [hV, WeierstrassCurve.integralModel_c₄_eq]
    exact h.multiplicativeReduction
  have hΔ : ‖V.Δ‖ < 1 := by
    apply norm_lt_one_of_valuation_lt_one
    rw [hV, WeierstrassCurve.integralModel_Δ_eq]
    exact h.badReduction
  obtain ⟨hc₆, z, hz⟩ :=
    norm_c₆_eq_one_and_exists_sq V hc₄ hΔ h.splitMultiplicativeReduction
  have hc₆ne : (V.c₆ : ℚ_[p]) ≠ 0 := by
    rw [← norm_ne_zero_iff, PadicInt.norm_coe, hc₆]
    exact one_ne_zero
  have hz' : (z : ℚ_[p]) ^ 2 = -(V.c₄ : ℚ_[p]) * V.c₆ := by
    exact_mod_cast congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz
  refine ⟨⟨(z : ℚ_[p]) / V.c₆, ?_⟩, ?_⟩
  · rw [ec₄, ec₆, div_mul_div_comm, ← pow_two, hz']
    field_simp
  · rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', norm_mul,
      norm_inv, norm_pow, ec₄, PadicInt.norm_coe, hc₄, one_pow, mul_one, eΔ,
      PadicInt.norm_coe]
    have hΔne : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have hpos : 0 < ‖V.Δ‖ := by
      rw [← PadicInt.norm_coe, ← eΔ]
      exact norm_pos_iff.mpr hΔne
    exact (one_lt_inv₀ hpos).mpr hΔ

/-- **Bridge B1 for curves over `ℚ` (odd `p`).** If `E / ℚ` has split multiplicative reduction
at `p` (on its base change to `ℚ_[p]`), then `-c₄ / c₆` is a square in `ℚ_[p]` and
`1 < ‖j‖` in `ℚ_[p]`. -/
theorem isSquare_neg_c₄_div_c₆_and_one_lt_norm_j_of_baseChange
    [Fact (p ≠ 2)] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : (E.baseChange ℚ_[p]).HasSplitMultiplicativeReduction ℤ_[p]) :
    IsSquare (-(E.c₄ : ℚ_[p]) / (E.c₆ : ℚ_[p])) ∧ 1 < ‖(E.j : ℚ_[p])‖ := by
  have hE : (E.baseChange ℚ_[p]).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ_[p])).IsElliptic
  have key := isSquare_neg_c₄_div_c₆_and_one_lt_norm_j_of_hasSplitMultiplicativeReduction
    (E.baseChange ℚ_[p]) h
  have hc₄ : (E.baseChange ℚ_[p]).c₄ = (E.c₄ : ℚ_[p]) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, eq_ratCast]
  have hc₆ : (E.baseChange ℚ_[p]).c₆ = (E.c₆ : ℚ_[p]) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆, eq_ratCast]
  have hj : (E.baseChange ℚ_[p]).j = (E.j : ℚ_[p]) := by
    rw [← eq_ratCast (algebraMap ℚ ℚ_[p]) E.j, ← WeierstrassCurve.map_j]
    rfl
  rw [hc₄, hc₆, hj] at key
  exact key

/-! ## Sanity check: `E_l` at `p = 3` -/

section Minimal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An integral Weierstrass curve whose `c₄` has valuation `1` is minimal. -/
theorem isMinimal_of_valuation_c₄_eq_one (W : WeierstrassCurve K) [hW : W.IsIntegral R]
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ = 1) : W.IsMinimal R := by
  refine ⟨⟨by simpa only [one_smul] using hW, ?_⟩⟩
  intro C hC _
  have hC' : (C • W).IsIntegral R := hC
  dsimp only
  rw [one_smul, ← Subtype.coe_le_coe,
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C • W),
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W, WeierstrassCurve.variableChange_Δ,
    map_mul, map_pow]
  have h4 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).c₄ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_c₄_eq R (C • W)]
    exact valuation_le_one _ _
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, h, mul_one] at h4
  have hu := (pow_le_one_iff (by norm_num : (4 : ℕ) ≠ 0)).mp h4
  exact mul_le_of_le_one_left zero_le (pow_le_one' hu 12)

end Minimal

/-- Converse constructor: an integral model over `ℤ_[p]` with `c₄` a unit, `Δ` in the maximal
ideal and split reduced quadratic has split multiplicative reduction. -/
theorem hasSplit_of_integral (V : WeierstrassCurve ℤ_[p]) (hc₄ : ‖V.c₄‖ = 1) (hΔ : ‖V.Δ‖ < 1)
    (hs : (Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]))
      (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
        C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄))).Splits) :
    (V.baseChange ℚ_[p]).HasSplitMultiplicativeReduction ℤ_[p] := by
  have hI : (V.baseChange ℚ_[p]).IsIntegral ℤ_[p] := ⟨⟨V, rfl⟩⟩
  have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := IsFractionRing.injective _ _
  have hmodel : (V.baseChange ℚ_[p]).integralModel ℤ_[p] = V := by
    have e := WeierstrassCurve.baseChange_integralModel_eq ℤ_[p] (V.baseChange ℚ_[p])
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · exact hinj (by simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁]
        using congrArg WeierstrassCurve.a₁ e)
    · exact hinj (by simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂]
        using congrArg WeierstrassCurve.a₂ e)
    · exact hinj (by simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃]
        using congrArg WeierstrassCurve.a₃ e)
    · exact hinj (by simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄]
        using congrArg WeierstrassCurve.a₄ e)
    · exact hinj (by simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₆]
        using congrArg WeierstrassCurve.a₆ e)
  have hc₄v : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      (V.baseChange ℚ_[p]).c₄ = 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, valuation_of_algebraMap]
    exact intValuation_eq_one_iff.mpr ((norm_eq_one_iff_notMem _).mp hc₄)
  have hΔv : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      (V.baseChange ℚ_[p]).Δ < 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, valuation_of_algebraMap]
    exact (intValuation_lt_one_iff_mem _ _).mpr ((mem_maximalIdeal_iff_norm_lt_one _).mpr hΔ)
  have hmin : (V.baseChange ℚ_[p]).IsMinimal ℤ_[p] := isMinimal_of_valuation_c₄_eq_one _ hc₄v
  have hmult : (V.baseChange ℚ_[p]).HasMultiplicativeReduction ℤ_[p] := ⟨hΔv, hc₄v⟩
  refine ⟨?_⟩
  rw [hmodel]
  exact hs

/-- `E_l : y² = x (x - l) (x + 3 l)` over `ℤ_[3]`. -/
noncomputable def Vl (l : ℤ) : WeierstrassCurve ℤ_[3] := ⟨0, 2 * l, 0, -3 * l ^ 2, 0⟩

/-- `E_l : y² = x (x - l) (x + 3 l)` over `ℚ`. -/
def El (l : ℤ) : WeierstrassCurve ℚ := ⟨0, 2 * l, 0, -3 * l ^ 2, 0⟩

theorem baseChange_El (l : ℤ) : (El l).baseChange ℚ_[3] = (Vl l).baseChange ℚ_[3] := by
  ext <;> simp [El, Vl, WeierstrassCurve.baseChange] <;> exact Or.inl (by norm_cast)

theorem El_Δ (l : ℤ) : (El l).Δ = 2304 * (l : ℚ) ^ 6 := by
  simp only [El, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem Vl_c₄ (l : ℤ) : (Vl l).c₄ = ((208 * l ^ 2 : ℤ) : ℤ_[3]) := by
  simp only [Vl, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  push_cast
  ring

theorem Vl_Δ (l : ℤ) : (Vl l).Δ = ((2304 * l ^ 6 : ℤ) : ℤ_[3]) := by
  simp only [Vl, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

theorem Vl_a₁c₄ (l : ℤ) : (Vl l).a₁ * (Vl l).c₄ = 0 := by
  simp [Vl]

theorem Vl_K (l : ℤ) :
    54 * (Vl l).b₆ - 3 * (Vl l).b₂ * (Vl l).b₄ + (Vl l).a₂ * (Vl l).c₄ =
      ((560 * l ^ 3 : ℤ) : ℤ_[3]) := by
  simp only [Vl, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  push_cast
  ring

theorem zmod_l (l : ℤ) (hl : l % 3 = 2) : (l : ZMod 3) = 2 := by
  rw [← ZMod.intCast_mod, Nat.cast_ofNat, hl]
  decide

/-- `E_l` has split multiplicative reduction at `3` when `l ≡ 2 mod 3`. -/
theorem hasSplit_El (l : ℤ) (hl : l % 3 = 2) :
    ((El l).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3] := by
  have hl3 := zmod_l l hl
  rw [baseChange_El]
  apply hasSplit_of_integral
  · rw [Vl_c₄, norm_eq_one_iff_notMem, mem_maximalIdeal_iff_norm_lt_one,
      PadicInt.norm_int_lt_one_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hl3]
    decide
  · rw [Vl_Δ, PadicInt.norm_int_lt_one_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hl3]
    decide
  · have key1 : algebraMap ℤ_[3] (IsLocalRing.ResidueField ℤ_[3]) (Vl l).c₄ = 1 := by
      rw [Vl_c₄, map_intCast]
      apply PadicInt.residueField.injective
      rw [map_intCast, map_one]
      push_cast
      rw [hl3]
      decide
    have keyK : algebraMap ℤ_[3] (IsLocalRing.ResidueField ℤ_[3])
        (54 * (Vl l).b₆ - 3 * (Vl l).b₂ * (Vl l).b₄ + (Vl l).a₂ * (Vl l).c₄) = 1 := by
      rw [Vl_K, map_intCast]
      apply PadicInt.residueField.injective
      rw [map_intCast, map_one]
      push_cast
      rw [hl3]
      decide
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_pow, map_C, map_C, map_C, map_X, key1, keyK, Vl_a₁c₄, map_zero,
      show (C 1 * X ^ 2 + C 0 * X - C 1 : (IsLocalRing.ResidueField ℤ_[3])[X]) =
        (X - C 1) * (X - C (-1)) by simp only [C_1, C_0, C_neg]; ring]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

/-- `E_l` is elliptic over `ℚ` when `l ≡ 2 mod 3` (then `l ≠ 0` and `Δ = 2304 l⁶`). -/
theorem El_isElliptic (l : ℤ) (hl : l % 3 = 2) : (El l).IsElliptic := by
  refine ⟨?_⟩
  rw [El_Δ]
  have hl0 : (l : ℚ) ≠ 0 := by
    have : l ≠ 0 := by
      rintro rfl
      exact absurd hl (by decide)
    exact_mod_cast this
  exact isUnit_iff_ne_zero.mpr (by positivity)

/-- The bridge applies to `E_l` at `p = 3` for every `l ≡ 2 mod 3`. -/
example (l : ℤ) (hl : l % 3 = 2) :
    letI := El_isElliptic l hl
    IsSquare (-((El l).c₄ : ℚ_[3]) / ((El l).c₆ : ℚ_[3])) ∧ 1 < ‖((El l).j : ℚ_[3])‖ := by
  have hE : (El l).IsElliptic := El_isElliptic l hl
  have : Fact ((3 : ℕ) ≠ 2) := ⟨by decide⟩
  exact isSquare_neg_c₄_div_c₆_and_one_lt_norm_j_of_baseChange (El l) (hasSplit_El l hl)

end ZInQ.HRankTwist.SplitTate
