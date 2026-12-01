import Mathlib

/-!
# Finite extensions of `ℚ_p` are nonarchimedean local fields; their rings of integers (E20)

Let `F` be a finite extension of `ℚ_p`. Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006),
Ch. I, §2 (p. 26) works with a nonarchimedean local field `K`, "complete for a discrete valuation
with finite residue field", and with its ring of integers `R`, the valuation ring. The book prints
only the converse direction (p. vii: such a field "is a finite extension of `ℚ_p`, `𝔽_p((T))`, or
`ℝ`"). This file proves the direction used.

* The absolute value of `F`. Every absolute value `v` of `F` extending `|·|_p` equals the
  spectral norm (`absoluteValue_eq_spectralNorm`): `v` is a power-multiplicative algebra norm,
  and over the complete field `ℚ_p` such a norm is unique (`spectralNorm_unique`).
* **R** (`isIntegral_iff_spectralNorm_le_one`, `milneValuationRing_eq_integralClosure`): the
  valuation ring `{x | |x| ≤ 1}` of this absolute value is the integral closure of `ℤ_p` in `F`.
  An integral element has a minimal polynomial over `ℤ_p` (Gauss), so its spectral value is at
  most `1`; conversely, spectral value at most `1` puts the coefficients of the minimal
  polynomial in `ℤ_p`.
* **L0** (`milneLocalField`): `F` is complete for the absolute value, its valuation ring is a
  discrete valuation ring with fraction field `F`, and the residue field is finite.

Kind: definitions and PROVED statements (Mathlib only). Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E20

open Polynomial

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

/-! ### The absolute value of `F` -/

/-- **Uniqueness of the extended absolute value**: an absolute value of `F` extending `|·|_p`
is the spectral norm. -/
theorem absoluteValue_eq_spectralNorm (v : AbsoluteValue F ℝ)
    (hv : ∀ c : ℚ_[p], v (algebraMap ℚ_[p] F c) = ‖c‖) (x : F) :
    v x = spectralNorm ℚ_[p] F x := by
  let f : AlgebraNorm ℚ_[p] F :=
    { toFun := v
      map_zero' := v.map_zero
      add_le' := v.add_le
      neg' := v.map_neg
      mul_le' := fun a b => (v.map_mul a b).le
      eq_zero_of_map_eq_zero' := fun a h => v.eq_zero.mp h
      smul' := fun c a => by
        change v (c • a) = ‖c‖ * v a
        rw [Algebra.smul_def, v.map_mul, hv] }
  have hf : IsPowMul f := fun a n _ => v.map_pow a n
  have e := spectralNorm_unique hf
  have := congrArg (fun g : AlgebraNorm ℚ_[p] F => g x) e
  rw [spectralAlgNorm_def] at this
  exact this

theorem spectralNorm_mul' (x y : F) :
    spectralNorm ℚ_[p] F (x * y) = spectralNorm ℚ_[p] F x * spectralNorm ℚ_[p] F y := by
  rw [← spectralMulAlgNorm_def, ← spectralMulAlgNorm_def, ← spectralMulAlgNorm_def, map_mul]

omit [FiniteDimensional ℚ_[p] F] in
theorem spectralNorm_one' : spectralNorm ℚ_[p] F 1 = 1 := by
  rw [← map_one (algebraMap ℚ_[p] F), spectralNorm_extends, norm_one]

theorem spectralNorm_ne_zero' {x : F} (hx : x ≠ 0) : spectralNorm ℚ_[p] F x ≠ 0 := by
  rw [← spectralMulAlgNorm_def]
  exact fun h => hx (map_eq_zero_iff_eq_zero (spectralMulAlgNorm ℚ_[p] F) |>.mp h)

/-- **The valuation ring of `F`**: `{x | |x| ≤ 1}` for the absolute value of `F` extending
`|·|_p` (the spectral norm, unique by `absoluteValue_eq_spectralNorm`). -/
def milneValuationRing : ValuationSubring F where
  carrier := {x | spectralNorm ℚ_[p] F x ≤ 1}
  mul_mem' := by
    intro a b ha hb
    change spectralNorm ℚ_[p] F (a * b) ≤ 1
    rw [spectralNorm_mul']
    calc spectralNorm ℚ_[p] F a * spectralNorm ℚ_[p] F b ≤ 1 * 1 :=
          mul_le_mul ha hb (spectralNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by
    change spectralNorm ℚ_[p] F 1 ≤ 1
    rw [spectralNorm_one']
  add_mem' := by
    intro a b ha hb
    change spectralNorm ℚ_[p] F (a + b) ≤ 1
    exact (isNonarchimedean_spectralNorm a b).trans (max_le ha hb)
  zero_mem' := by
    change spectralNorm ℚ_[p] F 0 ≤ 1
    rw [spectralNorm_zero]
    exact zero_le_one
  neg_mem' := by
    intro a ha
    change spectralNorm ℚ_[p] F (-a) ≤ 1
    rw [spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic a)]
    exact ha
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x = 0
    · left
      rw [hx]
      change spectralNorm ℚ_[p] F 0 ≤ 1
      rw [spectralNorm_zero]
      exact zero_le_one
    · change spectralNorm ℚ_[p] F x ≤ 1 ∨ spectralNorm ℚ_[p] F x⁻¹ ≤ 1
      have h1 : spectralNorm ℚ_[p] F x * spectralNorm ℚ_[p] F x⁻¹ = 1 := by
        rw [← spectralNorm_mul', mul_inv_cancel₀ hx, spectralNorm_one']
      by_contra hcon
      push Not at hcon
      have := mul_lt_mul'' hcon.1 hcon.2 zero_le_one zero_le_one
      rw [h1, one_mul] at this
      exact lt_irrefl _ this

theorem mem_milneValuationRing (x : F) :
    x ∈ milneValuationRing p F ↔ spectralNorm ℚ_[p] F x ≤ 1 := Iff.rfl

/-! ### R: the valuation ring is the integral closure of `ℤ_p` -/

/-- `F` as a `ℤ_p`-algebra, through `ℚ_p`. -/
abbrev zpAlgebra : Algebra ℤ_[p] F := Algebra.compHom F (algebraMap ℤ_[p] ℚ_[p])

attribute [local instance] zpAlgebra

instance zpScalarTower : IsScalarTower ℤ_[p] ℚ_[p] F :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- **R, elementwise**: `x` is integral over `ℤ_p` iff `|x| ≤ 1`. -/
theorem isIntegral_iff_spectralNorm_le_one (x : F) :
    IsIntegral ℤ_[p] x ↔ spectralNorm ℚ_[p] F x ≤ 1 := by
  have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hmon := minpoly.monic hx
  change _ ↔ spectralValue (minpoly ℚ_[p] x) ≤ 1
  rw [spectralValue_le_one_iff hmon]
  constructor
  · intro hi n
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hi, coeff_map]
    exact PadicInt.norm_le_one _
  · intro h
    have hl : minpoly ℚ_[p] x ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, h n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hmon
    refine ⟨q, hqm, ?_⟩
    have e : Polynomial.eval₂ (algebraMap ℤ_[p] F) x q =
        Polynomial.aeval x (q.map (algebraMap ℤ_[p] ℚ_[p])) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
    rw [e, hq]
    exact minpoly.aeval ℚ_[p] x

/-- **R**: Milne's ring of integers (the valuation ring of the absolute value of `F`) is the
integral closure of `ℤ_p` in `F`. -/
theorem milneValuationRing_eq_integralClosure :
    (milneValuationRing p F).toSubring = (integralClosure ℤ_[p] F).toSubring := by
  ext x
  change spectralNorm ℚ_[p] F x ≤ 1 ↔ IsIntegral ℤ_[p] x
  exact (isIntegral_iff_spectralNorm_le_one p F x).symm

/-- R, for any absolute value of `F` extending `|·|_p`. -/
theorem le_one_iff_isIntegral (v : AbsoluteValue F ℝ)
    (hv : ∀ c : ℚ_[p], v (algebraMap ℚ_[p] F c) = ‖c‖) (x : F) :
    v x ≤ 1 ↔ IsIntegral ℤ_[p] x := by
  rw [absoluteValue_eq_spectralNorm p F v hv, isIntegral_iff_spectralNorm_le_one]

/-! ### L0: `F` is complete for a discrete valuation with finite residue field -/

theorem algebraMap_mem_milneValuationRing (c : ℤ_[p]) :
    algebraMap ℤ_[p] F c ∈ milneValuationRing p F := by
  change spectralNorm ℚ_[p] F (algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] c)) ≤ 1
  rw [spectralNorm_extends]
  exact PadicInt.norm_le_one c

/-- The valuation ring as a `ℤ_p`-algebra. -/
instance algebraZpMilne : Algebra ℤ_[p] (milneValuationRing p F) :=
  ((algebraMap ℤ_[p] F).codRestrict (milneValuationRing p F)
    (algebraMap_mem_milneValuationRing p F)).toAlgebra

instance scalarTowerZpMilne : IsScalarTower ℤ_[p] (milneValuationRing p F) F :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The valuation ring is an integral closure of `ℤ_p` in `F` (by **R**). -/
instance isIntegralClosure_milne : IsIntegralClosure (milneValuationRing p F) ℤ_[p] F :=
  ⟨Subtype.val_injective, fun {x} => by
    rw [isIntegral_iff_spectralNorm_le_one]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩⟩

theorem isNoetherianRing_milne : IsNoetherianRing (milneValuationRing p F) :=
  IsIntegralClosure.isNoetherianRing ℤ_[p] ℚ_[p] F _

theorem moduleFinite_milne : Module.Finite ℤ_[p] (milneValuationRing p F) :=
  IsIntegralClosure.finite ℤ_[p] ℚ_[p] F _

theorem not_isField_milne : ¬ IsField (milneValuationRing p F) := by
  intro h
  have hp0 : (algebraMap ℤ_[p] (milneValuationRing p F) (p : ℤ_[p])) ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    change algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) = 0 at this
    rw [map_natCast, map_natCast] at this
    have hpne : ((p : ℕ) : F) ≠ 0 := by
      have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
      exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact hpne this
  obtain ⟨z, hz⟩ := h.mul_inv_cancel hp0
  have h1 := congrArg (fun y : milneValuationRing p F => spectralNorm ℚ_[p] F y) hz
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
  rw [spectralNorm_mul', spectralNorm_one'] at h1
  change spectralNorm ℚ_[p] F (algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]))) *
    spectralNorm ℚ_[p] F z = 1 at h1
  rw [spectralNorm_extends, map_natCast] at h1
  have hz1 : spectralNorm ℚ_[p] F z ≤ 1 := z.2
  have hlt : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have : ‖(p : ℚ_[p])‖ * spectralNorm ℚ_[p] F z < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hz1).trans_lt hlt
  rw [h1] at this
  exact lt_irrefl _ this

/-- **The valuation ring is a discrete valuation ring.** -/
theorem isDiscreteValuationRing_milne : IsDiscreteValuationRing (milneValuationRing p F) := by
  have := isNoetherianRing_milne p F
  have hv : ValuationRing (milneValuationRing p F) := inferInstance
  exact ((IsDiscreteValuationRing.TFAE (milneValuationRing p F)
    (not_isField_milne p F)).out 1 2).mpr hv

instance isLocalHom_milne : IsLocalHom (algebraMap ℤ_[p] (milneValuationRing p F)) := by
  refine ⟨fun c hc => ?_⟩
  obtain ⟨u, hu⟩ := hc
  rw [PadicInt.isUnit_iff]
  have h1 := congrArg (fun y : milneValuationRing p F => spectralNorm ℚ_[p] F y) u.mul_inv
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
  rw [spectralNorm_mul', spectralNorm_one', hu] at h1
  change spectralNorm ℚ_[p] F (algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] c)) *
    spectralNorm ℚ_[p] F ((u⁻¹ : (milneValuationRing p F)ˣ) : milneValuationRing p F) = 1 at h1
  rw [spectralNorm_extends] at h1
  have hc1 : ‖c‖ ≤ 1 := PadicInt.norm_le_one c
  have hu1 : spectralNorm ℚ_[p] F
      ((u⁻¹ : (milneValuationRing p F)ˣ) : milneValuationRing p F) ≤ 1 := (u⁻¹ : _).1.2
  refine le_antisymm hc1 (not_lt.mp fun hlt => ?_)
  have e : ‖algebraMap ℤ_[p] ℚ_[p] c‖ = ‖c‖ := rfl
  have : ‖algebraMap ℤ_[p] ℚ_[p] c‖ * spectralNorm ℚ_[p] F
      ((u⁻¹ : (milneValuationRing p F)ˣ) : milneValuationRing p F) < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hu1).trans_lt (e ▸ hlt)
  rw [h1] at this
  exact lt_irrefl _ this

/-- **The residue field is finite.** -/
theorem finite_residueField_milne :
    Finite (IsLocalRing.ResidueField (milneValuationRing p F)) := by
  have := moduleFinite_milne p F
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv _ PadicInt.residueField.symm.toEquiv
  have := IsLocalRing.ResidueField.finite_of_module_finite (R := ℤ_[p])
    (S := milneValuationRing p F)
  exact Module.finite_of_finite (IsLocalRing.ResidueField ℤ_[p])

/-- The norm of `F` for which it is complete: the spectral norm. -/
theorem norm_spectralNormedField (x : F) :
    (letI := spectralNorm.normedField ℚ_[p] F; ‖x‖) = spectralNorm ℚ_[p] F x := rfl

/-- **L0** (Milne ADT, p. 26, conventions): a finite extension `F` of `ℚ_p` is a nonarchimedean
local field: it is complete for its absolute value (the extension of `|·|_p`), whose valuation
ring is a discrete valuation ring with fraction field `F` and finite residue field. -/
theorem milneLocalField :
    (letI := spectralNorm.normedField ℚ_[p] F; CompleteSpace F) ∧
      IsDiscreteValuationRing (milneValuationRing p F) ∧
      IsFractionRing (milneValuationRing p F) F ∧
      Finite (IsLocalRing.ResidueField (milneValuationRing p F)) :=
  ⟨spectralNorm.completeSpace ℚ_[p] F, isDiscreteValuationRing_milne p F, inferInstance,
    finite_residueField_milne p F⟩

end ZInQ.Contrib.OneProof.Ms7E20
