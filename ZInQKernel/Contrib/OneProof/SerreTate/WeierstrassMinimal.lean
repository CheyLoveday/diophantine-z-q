import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-!
# A Weierstrass equation with unit discriminant over a DVR is minimal

Let `R` be a discrete valuation ring with fraction field `K`. Mathlib's notion of good reduction,
`WeierstrassCurve.HasGoodReduction`, asks that the given model be minimal
(`WeierstrassCurve.IsMinimal`) and that its discriminant have valuation `1`. The classical notion
(as in Serre's 1972 paper on Galois properties of points of finite order, §1.11) only asks for
*some* integral Weierstrass equation whose discriminant is a unit.

This file bridges the two. An integral model whose discriminant has valuation `1` is minimal,
because the valuation of a discriminant of an integral model is at most `1`. Consequences:

* an integral equation with unit discriminant is minimal and has good reduction in Mathlib's sense;
* for an integral model, good reduction in Mathlib's sense is equivalent to the integral model
  having a unit discriminant;
* the minimal model of a curve has good reduction if and only if some change of variables gives an
  integral equation with unit discriminant (the classical criterion).
-/

set_option autoImplicit false

namespace ZInQ.SerreTate

open WeierstrassCurve IsDedekindDomain

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An element of a discrete valuation ring is a unit if and only if its image in the fraction
field has valuation `1`. Used to pass between the unit-discriminant condition of the classical
good reduction criterion and the valuation condition in `WeierstrassCurve.HasGoodReduction`. -/
theorem weierstrass_valuation_algebraMap_eq_one_iff (r : R) :
    HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) = 1 ↔
      IsUnit r := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact IsLocalRing.notMem_maximalIdeal

/-- An integral Weierstrass model over the fraction field of a DVR whose discriminant has
valuation `1` is minimal in Mathlib's sense: no integral model obtained by a change of
variables over the fraction field has a discriminant of strictly larger (multiplicative)
valuation. This identifies the classical good reduction condition (some integral equation with
unit discriminant) with the minimality required by `WeierstrassCurve.HasGoodReduction`. -/
theorem weierstrass_isMinimal_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [IsIntegral R W]
    (h : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    IsMinimal R W := by
  have hW1 : IsIntegral R ((1 : VariableChange K) • W) := by rw [one_smul]; infer_instance
  have hf1 : ((valuation_Δ_aux R ((1 : VariableChange K) • W) : _) : WithZero (Multiplicative ℤ))
      = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, one_smul, h]
  refine ⟨⟨hW1, fun C _ _ => ?_⟩⟩
  rw [← Subtype.coe_le_coe, hf1]
  exact (valuation_Δ_aux R (C • W)).2

/-- An integral Weierstrass equation over a DVR whose discriminant is a unit is minimal in
Mathlib's sense, once viewed over the fraction field. This is the classical fact that a unit
discriminant forces minimality, used to identify good reduction of a Weierstrass model with a
unit discriminant. -/
theorem weierstrass_isMinimal_of_isUnit_Δ (W : WeierstrassCurve R) (h : IsUnit W.Δ) :
    IsMinimal R (W.baseChange K) := by
  have : IsIntegral R (W.baseChange K) := ⟨⟨W, rfl⟩⟩
  apply weierstrass_isMinimal_of_valuation_Δ_eq_one
  rw [baseChange, map_Δ]
  exact (weierstrass_valuation_algebraMap_eq_one_iff R _).2 h

/-- Same as `weierstrass_isMinimal_of_isUnit_Δ`, for a curve over the fraction field given
together with an integral equation for it. -/
theorem weierstrass_isMinimal_of_eq_baseChange_of_isUnit_Δ {W : WeierstrassCurve K}
    (W_int : WeierstrassCurve R) (hW : W = W_int.baseChange K) (h : IsUnit W_int.Δ) :
    IsMinimal R W := by
  subst hW
  exact weierstrass_isMinimal_of_isUnit_Δ R W_int h

/-- An integral Weierstrass equation over a DVR whose discriminant is a unit has good reduction in
Mathlib's sense (`WeierstrassCurve.HasGoodReduction`), once viewed over the fraction field. This
is the classical good reduction criterion stated through Mathlib's notion. -/
theorem weierstrass_hasGoodReduction_of_isUnit_Δ (W : WeierstrassCurve R) (h : IsUnit W.Δ) :
    HasGoodReduction R (W.baseChange K) := by
  have := weierstrass_isMinimal_of_isUnit_Δ R (K := K) W h
  refine (hasGoodReduction_iff R _).2 ⟨this, ?_⟩
  rw [baseChange, map_Δ]
  exact (weierstrass_valuation_algebraMap_eq_one_iff R _).2 h

/-- For an integral Weierstrass model over the fraction field of a DVR, good reduction in
Mathlib's sense is equivalent to the integral model having a unit discriminant. This identifies
good reduction of a Weierstrass model with a unit discriminant. -/
theorem weierstrass_hasGoodReduction_iff_isUnit_Δ (W : WeierstrassCurve K) [IsIntegral R W] :
    HasGoodReduction R W ↔ IsUnit (integralModel R W).Δ := by
  constructor
  · intro hW
    rw [← weierstrass_valuation_algebraMap_eq_one_iff R (K := K), integralModel_Δ_eq]
    exact ((hasGoodReduction_iff R W).1 hW).2
  · intro h
    rw [← baseChange_integralModel_eq R W]
    exact weierstrass_hasGoodReduction_of_isUnit_Δ R _ h

/-- The classical good reduction criterion in Mathlib's language: the minimal model of a
Weierstrass curve over the fraction field of a DVR has good reduction if and only if some change
of variables turns the curve into an integral Weierstrass equation with unit discriminant. -/
theorem weierstrass_hasGoodReduction_minimal_iff (W : WeierstrassCurve K) :
    HasGoodReduction R (minimal R W) ↔
      ∃ (C : VariableChange K) (W_int : WeierstrassCurve R),
        C • W = W_int.baseChange K ∧ IsUnit W_int.Δ := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : VariableChange K, minimal R W = C₀ • W := ⟨_, rfl⟩
  constructor
  · intro hW
    refine ⟨C₀, integralModel R (minimal R W), ?_, ?_⟩
    · rw [baseChange_integralModel_eq, hC₀]
    · exact (weierstrass_hasGoodReduction_iff_isUnit_Δ R (minimal R W)).1 hW
  · rintro ⟨C, W_int, hC, hu⟩
    have hmin := (inferInstance : IsMinimal R (minimal R W)).val_Δ_maximal
    have h1 : IsIntegral R ((1 : VariableChange K) • minimal R W) := hmin.1
    have hj : (C * C₀⁻¹) • minimal R W = C • W := by rw [hC₀, mul_smul, inv_smul_smul]
    have hPj : IsIntegral R ((C * C₀⁻¹) • minimal R W) := by
      rw [hj, hC]
      exact ⟨⟨W_int, rfl⟩⟩
    have hfj : ((valuation_Δ_aux R ((C * C₀⁻¹) • minimal R W) : _) :
        WithZero (Multiplicative ℤ)) = 1 := by
      rw [valuation_Δ_aux_eq_of_isIntegral, hj, hC, baseChange, map_Δ]
      exact (weierstrass_valuation_algebraMap_eq_one_iff R _).2 hu
    have hle := hmin.2 hPj (by
      rw [← Subtype.coe_le_coe, hfj]
      exact (valuation_Δ_aux R _).2)
    rw [← Subtype.coe_le_coe, hfj, valuation_Δ_aux_eq_of_isIntegral, one_smul] at hle
    have hle' := (valuation_Δ_aux R (minimal R W)).2
    rw [valuation_Δ_aux_eq_of_isIntegral] at hle'
    exact (hasGoodReduction_iff R _).2 ⟨inferInstance, le_antisymm hle' hle⟩

end ZInQ.SerreTate
