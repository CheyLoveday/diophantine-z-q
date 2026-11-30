import ZInQKernel.Contrib.OneProof.RC.Even.KatoLambdaRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-!
# Appendix E, Lane RC-even: Kato's evaluation maps on `ℤ₂[Δ][[T]]`, algebraically

Mathlib only beyond `KatoLambdaRing`; no topology on `ℤ₂[[T]]` is used. Write
`F̄ = AlgebraicClosure ℚ_[2]`. An odd finite-order character `χ` of `G_∞ = ℤ₂^×` is fixed by
`χ(5) = ζ`, a `2`-power root of unity, and `χ(−1) = −1` (`katoOddChar`). Kato's evaluation
(13.7) sends `σ ↦ κ(σ)⁻¹ χ(σ)⁻¹`, so on `ℤ₂[[T]]`, with `1 + T = [5]`, it is evaluation at
`t_ζ = 5⁻¹ ζ⁻¹ − 1` (`katoEvPoint`).

Construction. If `ζ ^ (2 ^ n) = 1` then `t = t_ζ` is a root of the polynomial
`g_n = (X + 1) ^ (2 ^ n) − 5 ^ (−2 ^ n) = 5 ^ (−2 ^ n) · ((5 (1 + X)) ^ (2 ^ n) − 1)` (`katoDist`).
It is distinguished at the maximal ideal `2ℤ₂`: monic of degree `2 ^ n`, with lower coefficients
`binom(2 ^ n, k)` (`0 < k`) and `1 − 5 ^ (−2 ^ n)`, all even. Weierstrass division by `g_n`
(Mathlib's `Polynomial.IsDistinguishedAt.algEquivQuotient`, `ℤ₂` being adic complete) gives
`ℤ₂[[T]]/(g_n) ≃ ℤ₂[T]/(g_n)`; evaluation at `t` factors through the right side because
`g_n(t) = 0`. All PROVED:

* `infinite_katoOddChar`: there are infinitely many odd finite-order characters;
* `katoEvPS`: the ring hom `ℤ₂[[T]] → F̄`, with `katoEvPS_C`, `katoEvPS_X`, `katoEvPS_coe`
  (evaluation of polynomials at `t_ζ`) and `katoEvPS_one_add_X` (`[5] ↦ 5⁻¹ ζ⁻¹`);
* `katoEvPoint_injective`: distinct characters give distinct points;
* `katoEv`: the evaluation `ℤ₂[Δ][[T]] → F̄` through the augmentation `δ ↦ 1`, with
  `katoEv_ker`, `katoEv_katoIncl` and `katoEv_katoSum` (`1 + δ ↦ 2`).
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open PowerSeries

attribute [local instance] Nat.fact_prime_two

/-! ## Odd finite-order characters -/

/-- The `2`-power roots of unity of `F̄ = AlgebraicClosure ℚ_[2]`: the odd finite-order characters
χ of G_∞ = ℤ₂^×, via χ(5) = ζ and χ(−1) = −1. -/
def katoOddChar : Type := {ζ : AlgebraicClosure ℚ_[2] // ∃ n : ℕ, ζ ^ (2 ^ n) = 1}

/-- A chosen exponent `n` with `ζ ^ (2 ^ n) = 1`. -/
def katoExp (ζ : katoOddChar) : ℕ := Classical.choose ζ.2

theorem katoExp_spec (ζ : katoOddChar) : ζ.1 ^ (2 ^ katoExp ζ) = 1 :=
  Classical.choose_spec ζ.2

/-- Nonzero natural numbers stay nonzero in `F̄` (characteristic zero). -/
theorem katoNat_ne_zero (m : ℕ) (hm : m ≠ 0) : (m : AlgebraicClosure ℚ_[2]) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]))]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)

theorem katoFive_ne_zero : (5 : AlgebraicClosure ℚ_[2]) ≠ 0 := by
  exact_mod_cast katoNat_ne_zero 5 (by norm_num)

/-- `F̄` has a primitive `2 ^ n`-th root of unity for every `n`: a root of the cyclotomic
polynomial. -/
theorem exists_isPrimitiveRoot_two_pow (n : ℕ) :
    ∃ μ : AlgebraicClosure ℚ_[2], IsPrimitiveRoot μ (2 ^ n) := by
  have : NeZero ((2 ^ n : ℕ) : AlgebraicClosure ℚ_[2]) :=
    ⟨katoNat_ne_zero _ (pow_ne_zero n two_ne_zero)⟩
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (2 ^ n) (AlgebraicClosure ℚ_[2]))
    (Polynomial.degree_cyclotomic_pos (2 ^ n) _ (pow_pos two_pos n)).ne'
  exact ⟨μ, Polynomial.isRoot_cyclotomic_iff.mp hμ⟩

/-- **There are infinitely many odd finite-order characters** (PROVED): primitive roots of
unity of orders `2 ^ n` are pairwise distinct. -/
theorem infinite_katoOddChar : Infinite katoOddChar := by
  choose μ hμ using exists_isPrimitiveRoot_two_pow
  refine Infinite.of_injective (fun n => (⟨μ n, n, (hμ n).pow_eq_one⟩ : katoOddChar)) ?_
  intro m n h
  have h' : μ m = μ n := congrArg Subtype.val h
  exact Nat.pow_right_injective le_rfl ((hμ m).unique (h' ▸ hμ n))

/-! ## The evaluation point -/

/-- `t_ζ = 5⁻¹ ζ⁻¹ − 1`. -/
def katoEvPoint (ζ : katoOddChar) : AlgebraicClosure ℚ_[2] := (5 : _)⁻¹ * (ζ.1)⁻¹ - 1

/-- **Distinct characters give distinct evaluation points** (PROVED). -/
theorem katoEvPoint_injective : Function.Injective katoEvPoint := by
  intro ζ ζ' h
  have h0 : (5 : AlgebraicClosure ℚ_[2])⁻¹ * ζ.1⁻¹ - 1 =
      (5 : AlgebraicClosure ℚ_[2])⁻¹ * ζ'.1⁻¹ - 1 := h
  have h1 := sub_left_injective h0
  exact Subtype.ext (inv_injective (mul_left_cancel₀ (inv_ne_zero katoFive_ne_zero) h1))

/-- The coefficient map `ℤ₂ → ℚ₂ → F̄`. -/
def katoCoeff : ℤ_[2] →+* AlgebraicClosure ℚ_[2] :=
  (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp PadicInt.Coe.ringHom

theorem katoCoeff_apply (a : ℤ_[2]) :
    katoCoeff a = algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) (a : ℚ_[2]) := rfl

/-! ## The distinguished polynomial `g_n` -/

theorem katoIsUnit_five : IsUnit (5 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => ?_)
  have h2 := (PadicInt.norm_int_lt_one_iff_dvd (p := 2) 5).mp (by exact_mod_cast h)
  norm_num at h2

/-- `5 ^ (2 ^ n)` as a unit of `ℤ₂`. -/
def katoFivePow (n : ℕ) : ℤ_[2]ˣ := katoIsUnit_five.unit ^ (2 ^ n)

theorem katoFivePow_val (n : ℕ) : ((katoFivePow n : ℤ_[2]ˣ) : ℤ_[2]) = 5 ^ (2 ^ n) := by
  rw [katoFivePow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]

/-- `g_n = (X + 1) ^ (2 ^ n) − 5 ^ (−2 ^ n)`, that is `5 ^ (−2 ^ n) ω_n` with
`ω_n = (5 (1 + X)) ^ (2 ^ n) − 1`. -/
def katoDist (n : ℕ) : Polynomial ℤ_[2] :=
  (Polynomial.X + 1) ^ (2 ^ n) - Polynomial.C (((katoFivePow n)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])

theorem katoMonic_X_add_one : (Polynomial.X + 1 : Polynomial ℤ_[2]).Monic := by
  have h := Polynomial.monic_X_add_C (1 : ℤ_[2])
  rwa [map_one] at h

theorem katoNatDegree_X_add_one : (Polynomial.X + 1 : Polynomial ℤ_[2]).natDegree = 1 := by
  have h := Polynomial.natDegree_X_add_C (1 : ℤ_[2])
  rwa [map_one] at h

theorem katoDist_natDegree (n : ℕ) : (katoDist n).natDegree = 2 ^ n := by
  rw [katoDist, Polynomial.natDegree_sub_C, katoMonic_X_add_one.natDegree_pow,
    katoNatDegree_X_add_one, mul_one]

theorem katoDist_monic (n : ℕ) : (katoDist n).Monic := by
  refine (katoMonic_X_add_one.pow _).sub_of_left (Polynomial.degree_C_le.trans_lt ?_)
  rw [← Polynomial.natDegree_pos_iff_degree_pos, katoMonic_X_add_one.natDegree_pow,
    katoNatDegree_X_add_one, mul_one]
  exact pow_pos two_pos n

/-- The constant term `1 − 5 ^ (−2 ^ n) = 5 ^ (−2 ^ n) (5 ^ (2 ^ n) − 1)` is even. -/
theorem one_sub_katoFivePow_inv_mem (n : ℕ) :
    (1 : ℤ_[2]) - (((katoFivePow n)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
  have h1 : (1 : ℤ_[2]) - (((katoFivePow n)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) =
      (((katoFivePow n)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * ((katoFivePow n : ℤ_[2]) - 1) := by
    rw [mul_sub, Units.inv_mul, mul_one]
  rw [h1]
  refine Ideal.mul_mem_left _ _ ?_
  rw [katoFivePow_val, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have h4 : ((2 : ℕ) : ℤ_[2]) ∣ (5 : ℤ_[2]) - 1 := ⟨2, by norm_num⟩
  have h5 := sub_dvd_pow_sub_pow (5 : ℤ_[2]) 1 (2 ^ n)
  rw [one_pow] at h5
  exact h4.trans h5

/-- **`g_n` is distinguished at `2ℤ₂`** (PROVED). -/
theorem katoDist_isDistinguishedAt (n : ℕ) :
    (katoDist n).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2]) := by
  refine ⟨⟨fun {k} hk => ?_⟩, katoDist_monic n⟩
  rw [katoDist_natDegree] at hk
  rw [katoDist, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X_add_one_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using one_sub_katoFivePow_inv_mem n
  · simp only [hk0.ne', ↓reduceIte, sub_zero]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact Nat.cast_dvd_cast (Nat.Prime.dvd_choose_pow Nat.prime_two hk0.ne' hk.ne)

/-- **`g_n(t_ζ) = 0`** for the chosen exponent `n` of `ζ` (PROVED). -/
theorem katoDist_eval₂ (ζ : katoOddChar) :
    (katoDist (katoExp ζ)).eval₂ katoCoeff (katoEvPoint ζ) = 0 := by
  have hc : katoCoeff (((katoFivePow (katoExp ζ))⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) =
      ((5 : AlgebraicClosure ℚ_[2]) ^ (2 ^ katoExp ζ))⁻¹ := by
    rw [map_units_inv, katoFivePow_val, map_pow, map_ofNat]
  rw [katoDist, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C, hc, katoEvPoint, sub_add_cancel,
    mul_pow, inv_pow, inv_pow, katoExp_spec, inv_one, mul_one, sub_self]

/-! ## The evaluation maps -/

/-- Evaluation `ℤ₂[T]/(g_n) → F̄` at `t_ζ`. -/
def katoEvPoly (ζ : katoOddChar) :
    Polynomial ℤ_[2] ⧸ Ideal.span {katoDist (katoExp ζ)} →+* AlgebraicClosure ℚ_[2] :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom katoCoeff (katoEvPoint ζ)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, Polynomial.coe_eval₂RingHom, katoDist_eval₂, mul_zero]

theorem katoEvPoly_mk (ζ : katoOddChar) (p : Polynomial ℤ_[2]) :
    katoEvPoly ζ (Ideal.Quotient.mk _ p) = p.eval₂ katoCoeff (katoEvPoint ζ) := by
  rw [katoEvPoly, Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom]

/-- Evaluation `ℤ₂[[T]] → F̄` at `t_ζ` (Kato 13.7: σ ↦ κ(σ)⁻¹χ(σ)⁻¹ on 1+T = [5]), through
`ℤ₂[[T]] → ℤ₂[[T]]/(g_n) ≃ ℤ₂[T]/(g_n)` (Weierstrass division) and `katoEvPoly`. -/
def katoEvPS (ζ : katoOddChar) : PowerSeries ℤ_[2] →+* AlgebraicClosure ℚ_[2] :=
  ((katoEvPoly ζ).comp
    (katoDist_isDistinguishedAt (katoExp ζ)).algEquivQuotient.symm.toRingEquiv.toRingHom).comp
    (Ideal.Quotient.mk _)

theorem katoEvPS_apply (ζ : katoOddChar) (f : PowerSeries ℤ_[2]) :
    katoEvPS ζ f = katoEvPoly ζ ((katoDist_isDistinguishedAt (katoExp ζ)).algEquivQuotient.symm
      (Ideal.Quotient.mk _ f)) := rfl

/-- **Constants** (PROVED). -/
theorem katoEvPS_C (ζ : katoOddChar) (a : ℤ_[2]) :
    katoEvPS ζ (C a) = algebraMap ℚ_[2] _ (a : ℚ_[2]) := by
  have hC : (C a : PowerSeries ℤ_[2]) = algebraMap ℤ_[2] (PowerSeries ℤ_[2]) a := by
    simp
  have hP : (Polynomial.C a : Polynomial ℤ_[2]) = algebraMap ℤ_[2] (Polynomial ℤ_[2]) a := by
    simp
  rw [katoEvPS_apply, hC, Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes,
    ← Ideal.Quotient.mk_algebraMap, ← hP, katoEvPoly_mk, Polynomial.eval₂_C, katoCoeff_apply]

/-- **`T ↦ t_ζ`** (PROVED). -/
theorem katoEvPS_X (ζ : katoOddChar) : katoEvPS ζ X = katoEvPoint ζ := by
  have H := katoDist_isDistinguishedAt (katoExp ζ)
  have h1 : (Ideal.Quotient.mk (Ideal.span {(katoDist (katoExp ζ) : PowerSeries ℤ_[2])}) X) =
      H.algEquivQuotient (Ideal.Quotient.mk _ Polynomial.X) := by
    rw [Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
    simp
  rw [katoEvPS_apply, h1, AlgEquiv.symm_apply_apply, katoEvPoly_mk, Polynomial.eval₂_X]

/-- **On polynomials, `katoEvPS ζ` is evaluation at `t_ζ`** (PROVED). -/
theorem katoEvPS_coe (ζ : katoOddChar) (p : Polynomial ℤ_[2]) :
    katoEvPS ζ (p : PowerSeries ℤ_[2]) = p.eval₂ katoCoeff (katoEvPoint ζ) := by
  have h : (katoEvPS ζ).comp Polynomial.coeToPowerSeries.ringHom =
      Polynomial.eval₂RingHom katoCoeff (katoEvPoint ζ) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [katoEvPS_C, katoCoeff_apply]
    · simp [katoEvPS_X]
  exact RingHom.congr_fun h p

/-- **`[5] = 1 + T ↦ 5⁻¹ ζ⁻¹ = κ(5)⁻¹ χ(5)⁻¹`** (PROVED). -/
theorem katoEvPS_one_add_X (ζ : katoOddChar) :
    katoEvPS ζ (1 + X) = (5 : AlgebraicClosure ℚ_[2])⁻¹ * ζ.1⁻¹ := by
  rw [map_add, map_one, katoEvPS_X, katoEvPoint, add_sub_cancel]

/-- Kato's evaluation on `KatoLam = ℤ₂[Δ][[T]]` for odd χ: through the augmentation `δ ↦ 1`. -/
def katoEv (ζ : katoOddChar) : KatoLam →+* AlgebraicClosure ℚ_[2] := (katoEvPS ζ).comp katoAug

/-- **`katoEv` kills the augmentation kernel** (PROVED). -/
theorem katoEv_ker (ζ : katoOddChar) (x : KatoLam) (hx : katoAug x = 0) : katoEv ζ x = 0 := by
  rw [katoEv, RingHom.comp_apply, hx, map_zero]

/-- **`katoEv` restricts to `katoEvPS` on `ℤ₂[[T]]`** (PROVED). -/
theorem katoEv_katoIncl (ζ : katoOddChar) (f : PowerSeries ℤ_[2]) :
    katoEv ζ (katoIncl f) = katoEvPS ζ f := by
  rw [katoEv, RingHom.comp_apply, katoAug_katoIncl]

/-- **`1 + δ ↦ 2`** (PROVED). -/
theorem katoEv_katoSum (ζ : katoOddChar) : katoEv ζ katoSum = 2 := by
  rw [katoEv, RingHom.comp_apply, katoAug_katoSum, map_ofNat]

end ZInQ.Manuscript.RC.Even.AppE
