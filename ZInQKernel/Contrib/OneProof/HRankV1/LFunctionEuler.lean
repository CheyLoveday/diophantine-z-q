import ZInQKernel.Contrib.OneProof.HRankV1.Curve

/-!
# hRank V1, Phase 1: the Euler-product structure of Mathlib's `L(E, s)` over `ℚ`

For `E/ℚ` with a minimal Weierstrass equation over `ℤ_[q]` at every prime `q`, the coefficients
of Mathlib's `E.LFunction` are multiplicative, and at every prime `p` they satisfy

`a_{p^{r+2}} = a_p · a_{p^{r+1}} - (p if E has good reduction at p, else 0) · a_{p^r}`.

This is `lFunctionEulerQ_holds`, whose statement is the text of the package interface
`LFunctionEulerQ`. Mathlib reads the local factor at `p` from a chosen minimal model over the
integers of the completion of `ℚ` at the place over `p`. The file transports minimality and good
reduction between `ℤ_[p]` and that ring, along Mathlib's isomorphism of the two completions
(`Rat.HeightOneSpectrum.adicCompletion.padicEquiv`). It then reads the recursion off the inverse
of a local polynomial of degree at most `2`.

The transport is written for any two discrete valuation rings whose fraction fields are
isomorphic compatibly with the rings (`isMinimal_map_iff`, `hasGoodReduction_map_iff`).
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

/-! ### Places of `ℚ` -/

/-- The place over the prime below `v` is `v`. No hypothesis. -/
theorem placeOf_placePrime (v : HeightOneSpectrum (𝓞 ℚ)) :
    placeOf (placePrime v) (placePrime_prime v) = v :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl)

/-- **The Euler product at a power of the prime below a place.** `E.LFunction (p_v ^ k)` is the
`k`-th coefficient of the local power series at `v`. No hypothesis. -/
theorem LFunction_apply_placePrime_pow (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (k : ℕ) :
    E.LFunction (placePrime v ^ k) = PowerSeries.coeff k
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  have h := LFunction_apply_prime_pow E (placePrime_prime v) k
  rw [placeOf_placePrime] at h
  exact h

/-! ### The inverse of a polynomial of degree at most two -/

/-- The coefficients of `1 / f` for `f = 1 + f₁ T + f₂ T²`: `g_{k+2} = g₁ g_{k+1} - f₂ g_k`.
Hypotheses: `f(0) = 1`, and `f` has no coefficient in degree `≥ 3`. -/
theorem coeff_invOfUnit_add_two (f : Polynomial ℤ) (h0 : f.coeff 0 = 1)
    (hdeg : ∀ n, 3 ≤ n → f.coeff n = 0) (k : ℕ) :
    PowerSeries.coeff (k + 2) (PowerSeries.invOfUnit (f : PowerSeries ℤ) 1) =
      PowerSeries.coeff 1 (PowerSeries.invOfUnit (f : PowerSeries ℤ) 1) *
          PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit (f : PowerSeries ℤ) 1) -
        f.coeff 2 * PowerSeries.coeff k (PowerSeries.invOfUnit (f : PowerSeries ℤ) 1) := by
  set g := PowerSeries.invOfUnit (f : PowerSeries ℤ) 1 with hg
  have hmul : (f : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [Polynomial.constantCoeff_coe, h0]; rfl)
  have h1 : PowerSeries.coeff 1 g = -f.coeff 1 := by
    rw [hg, PowerSeries.coeff_invOfUnit]
    simp [Finset.Nat.antidiagonal_succ, Polynomial.coeff_coe]
  have hk := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hk
  rw [← Finset.sum_subset (s₁ := Finset.range 3) (Finset.range_subset_range.mpr (by omega))
    (fun i _ hi => by
      rw [Finset.mem_range, not_lt] at hi
      rw [Polynomial.coeff_coe, hdeg i hi, zero_mul])] at hk
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_coe, h0,
    zero_add, one_mul, Nat.sub_zero] at hk
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  rw [e1, e2] at hk
  rw [h1]
  linear_combination hk

section LocalPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The local polynomial has constant coefficient `1`. No hypothesis. -/
theorem localPolynomial_coeff_zero (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  rw [localPolynomial]
  split_ifs <;> simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> simp

/-- The local polynomial has degree at most `2`. Hypothesis: `3 ≤ n`. -/
theorem localPolynomial_coeff_eq_zero (W : WeierstrassCurve K) {n : ℕ} (hn : 3 ≤ n) :
    (W.localPolynomial R).coeff n = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : (1 : ℕ) ≠ n := by omega
  have h2 : n ≠ 2 := by omega
  rw [localPolynomial]
  split_ifs <;> simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> simp [h0, h1, h2]

open Classical in
/-- The quadratic coefficient of the local polynomial is `|κ|` at good reduction of the chosen
minimal model, and `0` otherwise. No hypothesis. -/
theorem localPolynomial_coeff_two (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 2 = if (W.minimal R).HasGoodReduction R then
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) else 0 := by
  rw [localPolynomial]
  split_ifs <;> simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> simp

end LocalPolynomial

/-! ### Transport between discrete valuation rings with isomorphic fraction fields -/

section Transport

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An element of the fraction field has valuation at most `1` exactly when it is integral.
No hypothesis. -/
theorem val_le_one_iff_mem_range (z : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) z ≤ 1 ↔
      z ∈ Set.range (algebraMap R K) := by
  constructor
  · intro hz
    rcases ValuationRing.isInteger_or_isInteger R z with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r, hr⟩
    · by_cases hz0 : z = 0
      · exact ⟨0, by rw [hz0, map_zero]⟩
      have hpos : 0 < valuation K (IsDiscreteValuationRing.maximalIdeal R) z :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz0)
      have hle : (valuation K (IsDiscreteValuationRing.maximalIdeal R) z)⁻¹ ≤ 1 := by
        rw [← map_inv₀, ← hr]
        exact valuation_le_one _ r
      have h1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) z = 1 :=
        le_antisymm hz ((inv_le_one₀ hpos).mp hle)
      obtain ⟨u, hu⟩ := exists_unit_of_val_eq_one h1
      exact ⟨u, hu⟩
  · rintro ⟨r, rfl⟩
    exact valuation_le_one _ r

/-- A nonzero element of the fraction field has valuation `1` exactly when it and its inverse are
integral. Hypothesis: `z ≠ 0`. -/
theorem val_eq_one_iff_mem_range {z : K} (hz : z ≠ 0) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) z = 1 ↔
      z ∈ Set.range (algebraMap R K) ∧ z⁻¹ ∈ Set.range (algebraMap R K) := by
  rw [← val_le_one_iff_mem_range, ← val_le_one_iff_mem_range, map_inv₀]
  have hpos : 0 < valuation K (IsDiscreteValuationRing.maximalIdeal R) z :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz)
  constructor
  · intro h
    rw [h, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ hpos).mp h2)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- Integrality is integrality of the five coefficients. No hypothesis. -/
theorem isIntegral_iff_mem_range (W : WeierstrassCurve K) :
    W.IsIntegral R ↔ W.a₁ ∈ Set.range (algebraMap R K) ∧ W.a₂ ∈ Set.range (algebraMap R K) ∧
      W.a₃ ∈ Set.range (algebraMap R K) ∧ W.a₄ ∈ Set.range (algebraMap R K) ∧
        W.a₆ ∈ Set.range (algebraMap R K) := by
  constructor
  · intro h
    exact ⟨⟨_, integralModel_a₁_eq R W⟩, ⟨_, integralModel_a₂_eq R W⟩,
      ⟨_, integralModel_a₃_eq R W⟩, ⟨_, integralModel_a₄_eq R W⟩, ⟨_, integralModel_a₆_eq R W⟩⟩
  · rintro ⟨h1, h2, h3, h4, h6⟩
    exact isIntegral_of_exists_lift R h1 h2 h3 h4 h6

/-- Minimality through ratios of discriminants: `W` is minimal exactly when it is integral and
`Δ(C • W) / Δ(W)` is integral for every integral `C • W`. Hypothesis: `Δ(W) ≠ 0`. -/
theorem isMinimal_iff_ratio (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    W.IsMinimal R ↔ W.IsIntegral R ∧ ∀ C : VariableChange K, (C • W).IsIntegral R →
      (C • W).Δ / W.Δ ∈ Set.range (algebraMap R K) := by
  have hpos : 0 < valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hΔ)
  constructor
  · intro hW
    refine ⟨inferInstance, fun C hC => ?_⟩
    rw [← val_le_one_iff_mem_range, map_div₀, div_le_one₀ hpos]
    exact val_Δ_smul_le W C hC
  · rintro ⟨hW, h⟩
    have h1 : ((1 : VariableChange K) • W).IsIntegral R := by rwa [one_smul]
    refine ⟨⟨h1, fun C hC _ => ?_⟩⟩
    rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral (hW := hC),
      valuation_Δ_aux_eq_of_isIntegral (hW := h1), one_smul, ← div_le_one₀ hpos, ← map_div₀,
      val_le_one_iff_mem_range]
    exact h C hC

variable {R' : Type*} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
  {K' : Type*} [Field K'] [Algebra R' K'] [IsFractionRing R' K']

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [IsDomain R']
  [IsDiscreteValuationRing R'] [IsFractionRing R' K'] in
/-- Integrality transports along an isomorphism of fraction fields that matches the integers.
Hypothesis: `φ` maps the integers of `K` exactly onto those of `K'`. -/
theorem isIntegral_map_iff (φ : K ≃+* K')
    (hφ : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ φ x ∈ Set.range (algebraMap R' K'))
    (W : WeierstrassCurve K) : (W.map (φ : K →+* K')).IsIntegral R' ↔ W.IsIntegral R := by
  rw [isIntegral_iff_mem_range, isIntegral_iff_mem_range]
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, RingEquiv.coe_toRingHom, ← hφ]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [IsDomain R']
  [IsDiscreteValuationRing R'] [IsFractionRing R' K'] in
/-- Every change of variables over `K'` comes from one over `K`. No hypothesis. -/
theorem exists_variableChange_map (φ : K ≃+* K') (C' : VariableChange K') :
    ∃ C : VariableChange K, C.map (φ : K →+* K') = C' :=
  ⟨C'.map (φ.symm : K' →+* K), by
    rw [VariableChange.map_map, RingEquiv.comp_symm, VariableChange.map_id]⟩

/-- Minimality transports along an isomorphism of fraction fields that matches the integers.
Hypotheses: `φ` maps the integers of `K` exactly onto those of `K'`; `Δ(W) ≠ 0`. -/
theorem isMinimal_map_iff (φ : K ≃+* K')
    (hφ : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ φ x ∈ Set.range (algebraMap R' K'))
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    (W.map (φ : K →+* K')).IsMinimal R' ↔ W.IsMinimal R := by
  have hΔ' : (W.map (φ : K →+* K')).Δ ≠ 0 := by
    rw [map_Δ]
    exact (map_ne_zero _).mpr hΔ
  rw [isMinimal_iff_ratio _ hΔ', isMinimal_iff_ratio _ hΔ, isIntegral_map_iff φ hφ]
  refine and_congr_right fun _ => ⟨fun h C hC => ?_, fun h C' hC' => ?_⟩
  · have h' := h (C.map (φ : K →+* K'))
      (by rw [map_variableChange, isIntegral_map_iff φ hφ]; exact hC)
    rwa [map_variableChange, map_Δ, map_Δ, ← map_div₀, RingEquiv.coe_toRingHom, ← hφ] at h'
  · obtain ⟨C, rfl⟩ := exists_variableChange_map φ C'
    rw [map_variableChange, isIntegral_map_iff φ hφ] at hC'
    rw [map_variableChange, map_Δ, map_Δ, ← map_div₀, RingEquiv.coe_toRingHom, ← hφ]
    exact h C hC'

/-- Good reduction transports along an isomorphism of fraction fields that matches the integers.
Hypotheses: `φ` maps the integers of `K` exactly onto those of `K'`; `Δ(W) ≠ 0`. -/
theorem hasGoodReduction_map_iff (φ : K ≃+* K')
    (hφ : ∀ x : K, x ∈ Set.range (algebraMap R K) ↔ φ x ∈ Set.range (algebraMap R' K'))
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    (W.map (φ : K →+* K')).HasGoodReduction R' ↔ W.HasGoodReduction R := by
  have hΔ' : φ W.Δ ≠ 0 := (map_ne_zero _).mpr hΔ
  rw [hasGoodReduction_iff, hasGoodReduction_iff, isMinimal_map_iff φ hφ W hΔ, map_Δ,
    RingEquiv.coe_toRingHom, val_eq_one_iff_mem_range hΔ', val_eq_one_iff_mem_range hΔ,
    ← map_inv₀, ← hφ, ← hφ]

end Transport

/-! ### `ℤ_[p]` and the completion of `ℚ` at the place over `p` -/

/-- Mathlib's isomorphism `ℚ_[p_v] ≃ ℚ_v` maps `ℤ_[p_v]` exactly onto the integers of `ℚ_v`.
Hypothesis: `p_v` is prime (as a `Fact`, automatic). -/
theorem padicEquiv_symm_mem_range_iff (v : HeightOneSpectrum (𝓞 ℚ))
    [Fact (placePrime v).Prime] (x : ℚ_[placePrime v]) :
    x ∈ Set.range (algebraMap ℤ_[placePrime v] ℚ_[placePrime v]) ↔
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm x ∈
        Set.range (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) := by
  have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  have hL : x ∈ Set.range (algebraMap ℤ_[placePrime v] ℚ_[placePrime v]) ↔
      x ∈ PadicInt.subring (placePrime v) := by
    rw [PadicInt.mem_subring_iff]
    constructor
    · rintro ⟨r, rfl⟩
      exact r.norm_le_one
    · intro h
      exact ⟨⟨x, h⟩, rfl⟩
  have hR : ∀ y : v.adicCompletion ℚ,
      y ∈ Set.range (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) ↔
        y ∈ v.adicCompletionIntegers ℚ := by
    intro y
    constructor
    · rintro ⟨r, rfl⟩
      exact r.2
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
  rw [hL, hR]
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hb.surjOn hx
    rw [← hyx, ContinuousAlgEquiv.symm_apply_apply]
    exact hy
  · intro hx
    have := hb.mapsTo hx
    rwa [ContinuousAlgEquiv.apply_symm_apply] at this

/-- The base change of `E` to `ℚ_v` is the transport of its base change to `ℚ_[p_v]`.
Hypothesis: `p_v` prime (as a `Fact`, automatic). -/
theorem map_padicEquiv_baseChange (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    [Fact (placePrime v).Prime] :
    (E.baseChange ℚ_[placePrime v]).map
      ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toAlgEquiv.toRingEquiv :
        ℚ_[placePrime v] →+* v.adicCompletion ℚ) = E.baseChange (v.adicCompletion ℚ) := by
  rw [baseChange, baseChange, map_map]
  congr 1
  exact RingHom.ext_rat _ _

/-- Minimality over `ℤ_[p_v]` and over the integers of `ℚ_v` agree. Hypotheses: `p_v` prime (as
a `Fact`, automatic), `Δ(E) ≠ 0`. -/
theorem isMinimal_adicCompletion_iff (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    [Fact (placePrime v).Prime] (hΔ : E.Δ ≠ 0) :
    (E.baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ) ↔
      (E.baseChange ℚ_[placePrime v]).IsMinimal ℤ_[placePrime v] := by
  have hΔp : (E.baseChange ℚ_[placePrime v]).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero _).mpr hΔ
  rw [← map_padicEquiv_baseChange E v]
  exact isMinimal_map_iff _ (padicEquiv_symm_mem_range_iff v) _ hΔp

/-- Good reduction over `ℤ_[p_v]` and over the integers of `ℚ_v` agree. Hypotheses: `p_v` prime
(as a `Fact`, automatic), `Δ(E) ≠ 0`. -/
theorem hasGoodReduction_adicCompletion_iff (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) [Fact (placePrime v).Prime] (hΔ : E.Δ ≠ 0) :
    (E.baseChange (v.adicCompletion ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) ↔
      (E.baseChange ℚ_[placePrime v]).HasGoodReduction ℤ_[placePrime v] := by
  have hΔp : (E.baseChange ℚ_[placePrime v]).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero _).mpr hΔ
  rw [← map_padicEquiv_baseChange E v]
  exact hasGoodReduction_map_iff _ (padicEquiv_symm_mem_range_iff v) _ hΔp

/-! ### `G2` -/

open Classical in
/-- **G2**, `LFunctionEulerQ` in the package interface (identical statement text): for `E/ℚ`
elliptic with a minimal equation over `ℤ_[q]` at every prime `q`, Mathlib's `E.LFunction` is
multiplicative, and `a_{p^{r+2}} = a_p a_{p^{r+1}} - (p if good at p else 0) a_{p^r}` at every
prime `p`. Hypotheses: as in the statement. -/
theorem lFunctionEulerQ_holds :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
    E.LFunction.IsMultiplicative ∧
    ∀ (p : ℕ) [Fact p.Prime] (r : ℕ),
      E.LFunction (p ^ (r + 2)) = E.LFunction p * E.LFunction (p ^ (r + 1)) -
        (if (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] then (p : ℤ) else 0) *
          E.LFunction (p ^ r) := by
  intro E hE hmin
  have hΔ : E.Δ ≠ 0 := ((isElliptic_iff E).mp hE).ne_zero
  refine ⟨?_, ?_⟩
  · have hL : E.LFunction = ArithmeticFunction.eulerProduct (fun v : HeightOneSpectrum (𝓞 ℚ) =>
        ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField
          (v.adicCompletionIntegers ℚ)))
          ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))) :=
      rfl
    rw [hL]
    exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun v =>
      ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
        (by rw [card_residueField_adicCompletionIntegers]; exact (placePrime_prime v).isPrimePow)
        _ (constantCoeff_localPowerSeries _)
  · intro p hp r
    obtain ⟨v, rfl⟩ : ∃ v, placePrime v = p := ⟨placeOf p hp.out, placePrime_placeOf p hp.out⟩
    have hminv : (E.baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ) :=
      (isMinimal_adicCompletion_iff E v hΔ).mpr (hmin _ hp)
    have hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) ↔
        (E.baseChange ℚ_[placePrime v]).HasGoodReduction ℤ_[placePrime v] :=
      (hasGoodReduction_minimal_iff _).trans (hasGoodReduction_adicCompletion_iff E v hΔ)
    rw [show E.LFunction (placePrime v) = E.LFunction (placePrime v ^ 1) by rw [pow_one],
      LFunction_apply_placePrime_pow, LFunction_apply_placePrime_pow,
      LFunction_apply_placePrime_pow, LFunction_apply_placePrime_pow, localPowerSeries,
      coeff_invOfUnit_add_two _ (localPolynomial_coeff_zero _)
        (fun n hn => localPolynomial_coeff_eq_zero _ hn), localPolynomial_coeff_two,
      card_residueField_adicCompletionIntegers]
    by_cases hg : (E.baseChange ℚ_[placePrime v]).HasGoodReduction ℤ_[placePrime v]
    · rw [ite_eq_left (hgood.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (fun h => hg (hgood.mp h)), ite_eq_right hg]

end ZInQ.Manuscript.PoleS12.HRankV1
