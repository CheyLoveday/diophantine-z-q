import ZInQKernel.Hypotheses.PoleManuscript

/-!
# hRank V1, Phase 1: arithmetic of the curve `y² = x(x - l)(x + 3l)`

For `l : ℕ`, `ZInQ.Manuscript.curve (l : ℚ)` is the Weierstrass curve `[0, 2l, 0, -3l², 0]`,
that is `E_l : y² = x³ + 2l·x² - 3l²·x = x(x - l)(x + 3l)`. The standing hypotheses on `l` are
`0 < l`, `Squarefree l` and `l % 12 = 11`; they make `l` odd and prime to `3`. Each result states
exactly the hypotheses it uses.

* (a) `curve_Δ_eq`, `curve_c₄_eq`: `Δ = 2⁸·3²·l⁶` and `c₄ = 2⁴·13·l²`.
* (b) `curve_isUnit_Δ`, `curve_isElliptic`: `IsUnit Δ`, and `IsElliptic` as a theorem (there is
  no instance; install it locally with `haveI`).
* (c) `curve_j_eq`: `j = 2⁴·13³/3²`.
* (d) `curve_integral`: integral coefficients, as `∃ a₁ a₂ a₃ a₄ a₆ : ℤ, E.a₁ = a₁ ∧ …`.
* (e) `curve_isMinimal`: the model is minimal over `ℤ_[q]` at every prime `q`.
* (f) `curve_hasGoodReduction`: good reduction at every prime `q ∤ 6l`.
* (g) `curve_hasMultiplicativeReduction_three`: multiplicative reduction at `3`.
* (h) `curve_not_semistable`: neither good nor multiplicative reduction at `2` and at every prime
  dividing `l`.
* (i) `curve_padicValRat_j_nonneg`: `0 ≤ v_q(j)` for every prime `q ≠ 3`.
* (j) `curve_hasSplitMultiplicativeReduction_three`: the multiplicative reduction at `3` is split.
* (k) `eleven_hyps`, `curve_eleven`: `l = 11` satisfies the hypotheses, and the facts above hold
  there.

The local predicates are Mathlib's `IsMinimal`, `HasGoodReduction`, `HasMultiplicativeReduction`
and `HasSplitMultiplicativeReduction` over `ℤ_[q]`, for the base change of the curve to `ℚ_[q]`.
The local arguments are written for any discrete valuation ring `R` whose maximal ideal meets `ℤ`
like that of `ℤ_[q]` (`IntLiesOver R q`), and are then specialized to `ℤ_[q]`.

The file imports only `ZInQKernel.Hypotheses.PoleManuscript`, which defines the curve; that module
and its one project import, `ZInQKernel.Hypotheses.Pole`, import Mathlib and nothing else.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

/-! ### Coefficients and invariants -/

/-- `a₁(E_l) = 0`. No hypothesis on `l`. -/
theorem curve_a₁_eq (l : ℕ) : (curve (l : ℚ)).a₁ = 0 := rfl

/-- `a₂(E_l) = 2l`. No hypothesis on `l`. -/
theorem curve_a₂_eq (l : ℕ) : (curve (l : ℚ)).a₂ = 2 * (l : ℚ) := rfl

/-- `a₃(E_l) = 0`. No hypothesis on `l`. -/
theorem curve_a₃_eq (l : ℕ) : (curve (l : ℚ)).a₃ = 0 := rfl

/-- `a₄(E_l) = -3l²`. No hypothesis on `l`. -/
theorem curve_a₄_eq (l : ℕ) : (curve (l : ℚ)).a₄ = -3 * (l : ℚ) ^ 2 := rfl

/-- `a₆(E_l) = 0`. No hypothesis on `l`. -/
theorem curve_a₆_eq (l : ℕ) : (curve (l : ℚ)).a₆ = 0 := rfl

/-- `b₂(E_l) = 8l`. No hypothesis on `l`. -/
theorem curve_b₂_eq (l : ℕ) : (curve (l : ℚ)).b₂ = 8 * (l : ℚ) := by
  simp only [curve, WeierstrassCurve.b₂]; ring

/-- `b₄(E_l) = -6l²`. No hypothesis on `l`. -/
theorem curve_b₄_eq (l : ℕ) : (curve (l : ℚ)).b₄ = -6 * (l : ℚ) ^ 2 := by
  simp only [curve, WeierstrassCurve.b₄]; ring

/-- `b₆(E_l) = 0`. No hypothesis on `l`. -/
theorem curve_b₆_eq (l : ℕ) : (curve (l : ℚ)).b₆ = 0 := by
  simp only [curve, WeierstrassCurve.b₆]; ring

/-- `b₈(E_l) = -9l⁴`. No hypothesis on `l`. -/
theorem curve_b₈_eq (l : ℕ) : (curve (l : ℚ)).b₈ = -9 * (l : ℚ) ^ 4 := by
  simp only [curve, WeierstrassCurve.b₈]; ring

/-- (a) `Δ(E_l) = 2⁸·3²·l⁶` (`= 2304 l⁶`). No hypothesis on `l`. -/
theorem curve_Δ_eq (l : ℕ) : (curve (l : ℚ)).Δ = 2 ^ 8 * 3 ^ 2 * (l : ℚ) ^ 6 := by
  rw [curve_Δ]; norm_num

/-- (a) `c₄(E_l) = 2⁴·13·l²` (`= 208 l²`). No hypothesis on `l`. -/
theorem curve_c₄_eq (l : ℕ) : (curve (l : ℚ)).c₄ = 2 ^ 4 * 13 * (l : ℚ) ^ 2 := by
  rw [curve_c₄]; norm_num

/-- (b) `Δ(E_l)` is a unit of `ℚ`. Hypothesis: `0 < l`. -/
theorem curve_isUnit_Δ {l : ℕ} (hl : 0 < l) : IsUnit (curve (l : ℚ)).Δ := by
  have hl' : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [curve_Δ, isUnit_iff_ne_zero]
  positivity

/-- (b) `E_l` is elliptic. Hypothesis: `0 < l`. This is a theorem, not an instance: install it
locally with `haveI := curve_isElliptic hl`. -/
theorem curve_isElliptic {l : ℕ} (hl : 0 < l) : (curve (l : ℚ)).IsElliptic :=
  (isElliptic_iff _).mpr (curve_isUnit_Δ hl)

/-- (c) `j(E_l) = 2⁴·13³/3²`, for any instance of `(curve (l : ℚ)).IsElliptic` (for example the
one given by `curve_isElliptic`, which needs `0 < l`). No other hypothesis on `l`. -/
theorem curve_j_eq (l : ℕ) [(curve (l : ℚ)).IsElliptic] :
    (curve (l : ℚ)).j = 2 ^ 4 * 13 ^ 3 / 3 ^ 2 := by
  have hΔ : (curve (l : ℚ)).Δ ≠ 0 := ((isElliptic_iff _).mp inferInstance).ne_zero
  have hl : (l : ℚ) ≠ 0 := by
    intro h
    apply hΔ
    rw [curve_Δ, h]
    ring
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', curve_Δ, curve_c₄]
  field_simp
  ring

/-- (d) `E_l` has integral coefficients, in the form `∃ a₁ a₂ a₃ a₄ a₆ : ℤ, E.a₁ = a₁ ∧ …`.
No hypothesis on `l`. -/
theorem curve_integral (l : ℕ) :
    ∃ a₁ a₂ a₃ a₄ a₆ : ℤ, (curve (l : ℚ)).a₁ = a₁ ∧ (curve (l : ℚ)).a₂ = a₂ ∧
      (curve (l : ℚ)).a₃ = a₃ ∧ (curve (l : ℚ)).a₄ = a₄ ∧ (curve (l : ℚ)).a₆ = a₆ :=
  ⟨0, 2 * l, 0, -3 * l ^ 2, 0, by simp [curve], by simp [curve], by simp [curve],
    by simp [curve], by simp [curve]⟩

/-! ### The integral model -/

/-- The integral model `[0, 2l, 0, -3l², 0]` of `E_l`, over `ℤ`. -/
def curveZ (l : ℕ) : WeierstrassCurve ℤ := ⟨0, 2 * (l : ℤ), 0, -3 * (l : ℤ) ^ 2, 0⟩

/-- `Δ` of the integral model is `2304 l⁶`. No hypothesis on `l`. -/
theorem curveZ_Δ (l : ℕ) : (curveZ l).Δ = 2304 * (l : ℤ) ^ 6 := by
  simp only [curveZ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `c₄` of the integral model is `208 l²`. No hypothesis on `l`. -/
theorem curveZ_c₄ (l : ℕ) : (curveZ l).c₄ = 208 * (l : ℤ) ^ 2 := by
  simp only [curveZ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- The constant of Mathlib's split polynomial for the integral model:
`54 b₆ - 3 b₂ b₄ + a₂ c₄ = 560 l³`. No hypothesis on `l`. -/
theorem curveZ_splitConst (l : ℕ) :
    54 * (curveZ l).b₆ - 3 * (curveZ l).b₂ * (curveZ l).b₄ + (curveZ l).a₂ * (curveZ l).c₄ =
      560 * (l : ℤ) ^ 3 := by
  simp only [curveZ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

/-- `E_l` is the base change of its integral model. No hypothesis on `l`. -/
theorem curve_eq_map (l : ℕ) : curve (l : ℚ) = (curveZ l).map (Int.castRingHom ℚ) := by
  ext <;> simp [curve, curveZ]

/-! ### Local fields: a discrete valuation ring lying over a rational prime -/

/-- A local ring `R` lies over the rational prime `q` if an integer lies in the `n`-th power of
the maximal ideal of `R` exactly when `q ^ n` divides it. `ℤ_[q]` is the example used here
(`padicInt_intLiesOver`). -/
def IntLiesOver (R : Type*) [CommRing R] [IsLocalRing R] (q : ℕ) : Prop :=
  ∀ (N : ℤ) (n : ℕ), (N : R) ∈ IsLocalRing.maximalIdeal R ^ n ↔ (q : ℤ) ^ n ∣ N

/-- `ℤ_[q]` lies over `q`. Hypothesis: `q` is prime (as a `Fact`). -/
theorem padicInt_intLiesOver (q : ℕ) [Fact q.Prime] : IntLiesOver ℤ_[q] q := by
  intro N n
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

section Model

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [Algebra ℚ K]

/-- The base change of `E_l` to `K` is the base change of the integral model through `R`.
No hypothesis on `l`. -/
theorem baseChange_curve_eq (l : ℕ) :
    (curve (l : ℚ)).baseChange K = ((curveZ l).map (Int.castRingHom R)).baseChange K := by
  rw [curve_eq_map]
  simp only [baseChange, map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- The base change of `E_l` to `K` is integral over `R`. No hypothesis on `l`. -/
theorem curve_isIntegral (l : ℕ) : ((curve (l : ℚ)).baseChange K).IsIntegral R :=
  ⟨⟨_, baseChange_curve_eq l⟩⟩

/-- The integral model over `R` of the base change of `E_l` to `K` is the integral model
`curveZ l` mapped to `R`. Hypothesis: `K` is a fraction field of `R`. No hypothesis on `l`; the
statement holds for every proof of integrality. -/
theorem integralModel_curve [IsFractionRing R K] (l : ℕ)
    [((curve (l : ℚ)).baseChange K).IsIntegral R] :
    ((curve (l : ℚ)).baseChange K).integralModel R = (curveZ l).map (Int.castRingHom R) :=
  map_injective (IsFractionRing.injective R K)
    ((baseChange_integralModel_eq R _).trans (baseChange_curve_eq l))

/-- `Δ` of the base change of `E_l` to `K`, as the image of the integer `2304 l⁶`.
No hypothesis on `l`. -/
theorem curve_baseChange_Δ (l : ℕ) :
    ((curve (l : ℚ)).baseChange K).Δ = algebraMap R K ((2304 * (l : ℤ) ^ 6 : ℤ) : R) := by
  rw [baseChange_curve_eq (R := R), baseChange, map_Δ, map_Δ, curveZ_Δ]
  rfl

/-- `c₄` of the base change of `E_l` to `K`, as the image of the integer `208 l²`.
No hypothesis on `l`. -/
theorem curve_baseChange_c₄ (l : ℕ) :
    ((curve (l : ℚ)).baseChange K).c₄ = algebraMap R K ((208 * (l : ℤ) ^ 2 : ℤ) : R) := by
  rw [baseChange_curve_eq (R := R), baseChange, map_c₄, map_c₄, curveZ_c₄]
  rfl

end Model

section LocalGeneral

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a discrete valuation ring lying over `q`, the valuation of an integer is at most
`exp (-n)` exactly when `q ^ n` divides it. Hypothesis: `R` lies over `q`. -/
theorem val_intCast_le_exp_iff {q : ℕ} (hR : IntLiesOver R q) (N : ℤ) (n : ℕ) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (N : R)) ≤
      WithZero.exp (-(n : ℤ)) ↔ (q : ℤ) ^ n ∣ N := by
  rw [valuation_of_algebraMap, intValuation_le_pow_iff_mem]
  exact hR N n

/-- Over a discrete valuation ring lying over `q`, the valuation of an integer is `< 1` exactly
when `q` divides it. Hypothesis: `R` lies over `q`. -/
theorem val_intCast_lt_one_iff {q : ℕ} (hR : IntLiesOver R q) (N : ℤ) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (N : R)) < 1 ↔
      (q : ℤ) ∣ N := by
  rw [valuation_lt_one_iff_mem]
  have h := hR N 1
  rw [pow_one, pow_one] at h
  exact h

/-- A minimality criterion: an integral Weierstrass equation over the fraction field of a discrete
valuation ring whose discriminant has valuation `> exp (-12)` (normalized order `< 12`) is minimal.
Hypotheses: `W` is integral, and the valuation bound. -/
theorem isMinimal_of_exp_neg_twelve_lt (W : WeierstrassCurve K) [hW : W.IsIntegral R]
    (h : WithZero.exp (-12 : ℤ) < valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ) :
    W.IsMinimal R := by
  have h1 : ((1 : VariableChange K) • W).IsIntegral R := by rwa [one_smul]
  refine ⟨⟨h1, fun C hC _ => ?_⟩⟩
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral (hW := hC),
    valuation_Δ_aux_eq_of_isIntegral (hW := h1), one_smul]
  have hint : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ ≤ 1 := by
    have := hC
    obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (C • W)
    rw [← hr]
    exact valuation_le_one _ r
  rw [variableChange_Δ, map_mul, map_pow] at hint ⊢
  have ha : valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u⁻¹ : K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
  have hd : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ ≠ 0 :=
    (lt_of_le_of_lt zero_le h).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℤ,
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u⁻¹ : K) = WithZero.exp A :=
    ⟨_, (WithZero.exp_log ha).symm⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ,
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = WithZero.exp D :=
    ⟨_, (WithZero.exp_log hd).symm⟩
  rw [hA, hD] at hint ⊢
  rw [hD, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at hint
  rw [← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul] at hint ⊢
  push_cast at hint ⊢
  omega

/-- A discriminant of valuation `1` gives a minimal model. Hypotheses: `W` is integral, and
`v(Δ) = 1`. -/
theorem isMinimal_of_val_Δ_eq_one (W : WeierstrassCurve K) [W.IsIntegral R]
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) : W.IsMinimal R := by
  refine isMinimal_of_exp_neg_twelve_lt W ?_
  rw [h, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

variable [Algebra ℚ K]

/-- `q ^ 12 ∤ 2304 l⁶` for every prime `q`. Hypotheses: `q` prime, `l` squarefree, `2 ∤ l`,
`3 ∤ l`. -/
theorem not_pow_twelve_dvd {q l : ℕ} (hq : q.Prime) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (h3 : ¬ 3 ∣ l) : ¬ q ^ 12 ∣ 2304 * l ^ 6 := by
  intro h
  by_cases hq2 : q = 2
  · subst hq2
    have hc : Nat.Coprime (2 ^ 12) (l ^ 6) :=
      Nat.Coprime.pow 12 6 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
    have h' := hc.dvd_of_dvd_mul_right h
    omega
  by_cases hq3 : q = 3
  · subst hq3
    have hc : Nat.Coprime (3 ^ 12) (l ^ 6) :=
      Nat.Coprime.pow 12 6 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
    have h' := hc.dvd_of_dvd_mul_right h
    omega
  have hc : Nat.Coprime (q ^ 12) 2304 := by
    have h2304 : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
    rw [h2304]
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Nat.prime_two).2 hq2))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Nat.prime_three).2 hq3))
  have h' : (q ^ 2) ^ 6 ∣ l ^ 6 := by
    rw [← pow_mul]
    exact hc.dvd_of_dvd_mul_left h
  have h'' : q * q ∣ l := by
    rw [← pow_two]
    exact (Nat.pow_dvd_pow_iff (by norm_num)).1 h'
  exact hq.one_lt.ne' (Nat.isUnit_iff.mp (hsf q h''))

/-- (e, general form) Over a discrete valuation ring lying over a prime `q`, the base change of
`E_l` is minimal. Hypotheses: `R` lies over `q`, `q` prime, `l` squarefree, `2 ∤ l`, `3 ∤ l`. -/
theorem curve_isMinimal_of_intLiesOver {q l : ℕ} (hR : IntLiesOver R q) (hq : q.Prime)
    (hsf : Squarefree l) (h2 : ¬ 2 ∣ l) (h3 : ¬ 3 ∣ l) :
    ((curve (l : ℚ)).baseChange K).IsMinimal R := by
  have := curve_isIntegral (R := R) (K := K) l
  refine isMinimal_of_exp_neg_twelve_lt _ ?_
  rw [curve_baseChange_Δ (R := R)]
  refine lt_of_not_ge fun h => not_pow_twelve_dvd hq hsf h2 h3 ?_
  have h' := (val_intCast_le_exp_iff hR (2304 * (l : ℤ) ^ 6) 12).mp (by exact_mod_cast h)
  exact_mod_cast h'

/-- The valuation of `Δ` of the base change of `E_l` is `< 1` at a prime dividing `2l`.
Hypotheses: `R` lies over `q`, and `q ∣ 2 * l`. -/
theorem curve_val_Δ_lt_one {q l : ℕ} (hR : IntLiesOver R q) (hql : q ∣ 2 * l) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) ((curve (l : ℚ)).baseChange K).Δ < 1 := by
  rw [curve_baseChange_Δ (R := R)]
  apply (val_intCast_lt_one_iff hR _).mpr
  have h : q ∣ 2304 * l ^ 6 := dvd_trans hql ⟨1152 * l ^ 5, by ring⟩
  exact_mod_cast h

/-- The valuation of `c₄` of the base change of `E_l` is `< 1` at a prime dividing `2l`.
Hypotheses: `R` lies over `q`, and `q ∣ 2 * l`. -/
theorem curve_val_c₄_lt_one {q l : ℕ} (hR : IntLiesOver R q) (hql : q ∣ 2 * l) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) ((curve (l : ℚ)).baseChange K).c₄ <
      1 := by
  rw [curve_baseChange_c₄ (R := R)]
  apply (val_intCast_lt_one_iff hR _).mpr
  have h : q ∣ 208 * l ^ 2 := dvd_trans hql ⟨104 * l, by ring⟩
  exact_mod_cast h

/-- (f, general form) Good reduction at a prime `q ∤ 6l`. Hypotheses: `R` lies over `q`, `q`
prime, `q ∤ 6l`. -/
theorem curve_hasGoodReduction_of_intLiesOver {q l : ℕ} (hR : IntLiesOver R q) (hq : q.Prime)
    (hq6 : ¬ q ∣ 6 * l) : ((curve (l : ℚ)).baseChange K).HasGoodReduction R := by
  have := curve_isIntegral (R := R) (K := K) l
  have hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      ((curve (l : ℚ)).baseChange K).Δ = 1 := by
    rw [curve_baseChange_Δ (R := R)]
    refine le_antisymm (valuation_le_one _ _) (not_lt.mp fun h => hq6 ?_)
    have h' : q ∣ 2304 * l ^ 6 := by exact_mod_cast (val_intCast_lt_one_iff hR _).mp h
    exact hq.dvd_of_dvd_pow (n := 8) (dvd_trans h' ⟨729 * l ^ 2, by ring⟩)
  exact { toIsMinimal := isMinimal_of_val_Δ_eq_one _ hΔ, goodReduction := hΔ }

/-- (g, general form) Multiplicative reduction over a discrete valuation ring lying over `3`.
Hypotheses: `R` lies over `3`, and `3 ∤ l`. -/
theorem curve_hasMultiplicativeReduction_of_intLiesOver_three {l : ℕ} (hR : IntLiesOver R 3)
    (h3 : ¬ 3 ∣ l) : ((curve (l : ℚ)).baseChange K).HasMultiplicativeReduction R := by
  have hmin : ((curve (l : ℚ)).baseChange K).IsMinimal R := by
    have := curve_isIntegral (R := R) (K := K) l
    refine isMinimal_of_exp_neg_twelve_lt _ ?_
    rw [curve_baseChange_Δ (R := R)]
    refine lt_of_not_ge fun h => ?_
    have h' := (val_intCast_le_exp_iff hR (2304 * (l : ℤ) ^ 6) 12).mp (by exact_mod_cast h)
    have h'' : 3 ^ 12 ∣ 2304 * l ^ 6 := by exact_mod_cast h'
    have hc : Nat.Coprime (3 ^ 12) (l ^ 6) :=
      Nat.Coprime.pow 12 6 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
    have := hc.dvd_of_dvd_mul_right h''
    omega
  refine { toIsMinimal := hmin, badReduction := ?_, multiplicativeReduction := ?_ }
  · rw [curve_baseChange_Δ (R := R)]
    apply (val_intCast_lt_one_iff hR _).mpr
    exact ⟨768 * (l : ℤ) ^ 6, by push_cast; ring⟩
  · rw [curve_baseChange_c₄ (R := R)]
    refine le_antisymm (valuation_le_one _ _) (not_lt.mp fun h => h3 ?_)
    have h' : 3 ∣ 208 * l ^ 2 := by exact_mod_cast (val_intCast_lt_one_iff hR _).mp h
    rcases (Nat.prime_three.dvd_mul).mp h' with h'' | h''
    · omega
    · exact Nat.prime_three.dvd_of_dvd_pow h''

/-- (h, general form) Neither good nor multiplicative reduction at a prime dividing `2l`.
Hypotheses: `R` lies over `q`, and `q ∣ 2 * l`. -/
theorem curve_not_semistable_of_intLiesOver {q l : ℕ} (hR : IntLiesOver R q) (hql : q ∣ 2 * l) :
    ¬ (((curve (l : ℚ)).baseChange K).HasGoodReduction R ∨
      ((curve (l : ℚ)).baseChange K).HasMultiplicativeReduction R) := by
  rintro (h | h)
  · exact (curve_val_Δ_lt_one hR hql).ne h.goodReduction
  · exact (curve_val_c₄_lt_one hR hql).ne h.multiplicativeReduction

open Polynomial in
/-- Over a field, `c·X² - c` splits. No hypothesis. -/
theorem splits_C_mul_X_sq_sub_C {k : Type*} [Field k] (c : k) :
    (C c * X ^ 2 - C c : k[X]).Splits := by
  have h : (C c * X ^ 2 - C c : k[X]) = C c * ((X - C 1) * (X - C (-1))) := by
    simp only [C_1, C_neg]
    ring
  rw [h]
  exact (Splits.C c).mul ((Splits.X_sub_C 1).mul (Splits.X_sub_C (-1)))

/-- `3 ∣ 560 l³ - 208 l²` when `l % 3 = 2`. Hypothesis: `l % 3 = 2`. -/
theorem three_dvd_splitConst {l : ℕ} (hl3 : l % 3 = 2) :
    (3 : ℤ) ∣ 560 * (l : ℤ) ^ 3 - 208 * (l : ℤ) ^ 2 := by
  have hl : (l : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod, hl3]
    rfl
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (560 * (l : ℤ) ^ 3 - 208 * (l : ℤ) ^ 2) 3).mp
  push_cast at h
  apply h
  rw [hl]
  decide

open Polynomial in
/-- (j, general form) Split multiplicative reduction over a discrete valuation ring lying over
`3`: Mathlib's split polynomial reduces to `c·(X² - 1)`. Hypotheses: `R` lies over `3`, and
`l % 3 = 2`. -/
theorem curve_hasSplitMultiplicativeReduction_of_intLiesOver_three {l : ℕ}
    (hR : IntLiesOver R 3) (hl3 : l % 3 = 2) :
    ((curve (l : ℚ)).baseChange K).HasSplitMultiplicativeReduction R := by
  have hm := curve_hasMultiplicativeReduction_of_intLiesOver_three (K := K) (l := l) hR
    (by omega)
  refine { toHasMultiplicativeReduction := hm, splitMultiplicativeReduction := ?_ }
  rw [integralModel_curve (R := R) (K := K) l]
  set I := (curveZ l).map (Int.castRingHom R) with hI
  have h1 : I.a₁ * I.c₄ = 0 := by
    rw [hI, map_a₁]
    simp [curveZ]
  have h2 : 54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄ = ((560 * (l : ℤ) ^ 3 : ℤ) : R) := by
    rw [← curveZ_splitConst, hI, map_b₆, map_b₂, map_b₄, map_a₂, map_c₄]
    simp only [eq_intCast]
    push_cast
    ring
  have h3 : I.c₄ = ((208 * (l : ℤ) ^ 2 : ℤ) : R) := by
    rw [hI, map_c₄, curveZ_c₄, eq_intCast]
  rw [h1, h2, h3]
  have hres : algebraMap R (IsLocalRing.ResidueField R) ((560 * (l : ℤ) ^ 3 : ℤ) : R) =
      algebraMap R (IsLocalRing.ResidueField R) ((208 * (l : ℤ) ^ 2 : ℤ) : R) := by
    rw [← sub_eq_zero, ← map_sub, ← Int.cast_sub, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.residue_eq_zero_iff]
    have h := (hR (560 * (l : ℤ) ^ 3 - 208 * (l : ℤ) ^ 2) 1).mpr
    rw [pow_one, pow_one] at h
    exact h (by exact_mod_cast three_dvd_splitConst hl3)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, _root_.map_zero, zero_mul, add_zero, hres]
  exact splits_C_mul_X_sq_sub_C _

end LocalGeneral

/-! ### The facts over `ℤ_[q]` -/

/-- (e) `E_l` is minimal over `ℤ_[q]` at every prime `q`. Hypotheses: `l` squarefree, `2 ∤ l`,
`3 ∤ l` (all implied by `Squarefree l` and `l % 12 = 11`). -/
theorem curve_isMinimal {l : ℕ} (hsf : Squarefree l) (h2 : ¬ 2 ∣ l) (h3 : ¬ 3 ∣ l) :
    ∀ (q : ℕ) (_ : Fact q.Prime), ((curve (l : ℚ)).baseChange ℚ_[q]).IsMinimal ℤ_[q] :=
  fun q hq => curve_isMinimal_of_intLiesOver (padicInt_intLiesOver q) hq.out hsf h2 h3

/-- (f) `E_l` has good reduction at every prime `q ∤ 6l`. No hypothesis on `l`. -/
theorem curve_hasGoodReduction (l : ℕ) :
    ∀ (q : ℕ) (_ : Fact q.Prime), ¬ q ∣ 6 * l →
      ((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] :=
  fun q hq hq6 => curve_hasGoodReduction_of_intLiesOver (padicInt_intLiesOver q) hq.out hq6

/-- (g) `E_l` has multiplicative reduction at `3`. Hypothesis: `3 ∤ l`. -/
theorem curve_hasMultiplicativeReduction_three {l : ℕ} (h3 : ¬ 3 ∣ l) :
    ∀ _ : Fact (Nat.Prime 3),
      ((curve (l : ℚ)).baseChange ℚ_[3]).HasMultiplicativeReduction ℤ_[3] :=
  fun _ => curve_hasMultiplicativeReduction_of_intLiesOver_three (padicInt_intLiesOver 3) h3

/-- (h) `E_l` has neither good nor multiplicative reduction at `2` and at every prime dividing
`l`. No hypothesis on `l`. -/
theorem curve_not_semistable (l : ℕ) :
    ∀ (q : ℕ) (_ : Fact q.Prime), (q = 2 ∨ q ∣ l) →
      ¬ (((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] ∨
        ((curve (l : ℚ)).baseChange ℚ_[q]).HasMultiplicativeReduction ℤ_[q]) := by
  intro q _ hq
  refine curve_not_semistable_of_intLiesOver (padicInt_intLiesOver q) ?_
  rcases hq with rfl | hq
  · exact dvd_mul_right 2 l
  · exact dvd_mul_of_dvd_right hq 2

/-- (i) `0 ≤ v_q(j(E_l))` for every prime `q ≠ 3`, for any instance of
`(curve (l : ℚ)).IsElliptic`. No other hypothesis on `l`. -/
theorem curve_padicValRat_j_nonneg (l : ℕ) [(curve (l : ℚ)).IsElliptic] :
    ∀ (q : ℕ) (_ : Fact q.Prime), q ≠ 3 → 0 ≤ padicValRat q (curve (l : ℚ)).j := by
  intro q hq hq3
  rw [curve_j_eq]
  have h : (2 ^ 4 * 13 ^ 3 / 3 ^ 2 : ℚ) = ((35152 : ℕ) : ℚ) / ((9 : ℕ) : ℚ) := by norm_num
  rw [h, padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat]
  have h9 : padicValNat q 9 = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have h3 : q ∣ 3 := hq.out.dvd_of_dvd_pow (n := 2) (by norm_num; exact hdvd)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three).mp h3)
  rw [h9]
  simp

/-- (j) The multiplicative reduction of `E_l` at `3` is split (so the local factor at `3` is
`1 - T` and `a₃ = 1`). Hypothesis: `l % 3 = 2` (implied by `l % 12 = 11`). -/
theorem curve_hasSplitMultiplicativeReduction_three {l : ℕ} (hl3 : l % 3 = 2) :
    ∀ _ : Fact (Nat.Prime 3),
      ((curve (l : ℚ)).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3] :=
  fun _ => curve_hasSplitMultiplicativeReduction_of_intLiesOver_three
    (padicInt_intLiesOver 3) hl3

/-! ### The concrete case `l = 11` -/

/-- (k) `l = 11` satisfies the hypotheses `0 < l`, `Squarefree l`, `l % 12 = 11`. -/
theorem eleven_hyps : 0 < (11 : ℕ) ∧ Squarefree (11 : ℕ) ∧ (11 : ℕ) % 12 = 11 :=
  ⟨by norm_num, (Nat.prime_iff.mp (by norm_num)).squarefree, by norm_num⟩

/-! ### The bundle -/

/-- The facts (a)–(j) for `E_l`, in the forms the package uses: (a) `Δ` and `c₄`; (b) `IsUnit Δ`
and `IsElliptic`; (c) `j`, for every instance of `IsElliptic`; (d) integral coefficients; (e)
minimality over `ℤ_[q]` at every prime; (f) good reduction at every prime `q ∤ 6l`; (g)
multiplicative reduction at `3`; (h) neither good nor multiplicative reduction at `2` and at the
primes dividing `l`; (i) `0 ≤ v_q(j)` for every prime `q ≠ 3`; (j) split multiplicative reduction
at `3`. Hypotheses: `0 < l`, `Squarefree l`, `l % 12 = 11`. -/
theorem curve_facts {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (hmod : l % 12 = 11) :
    (curve (l : ℚ)).Δ = 2 ^ 8 * 3 ^ 2 * (l : ℚ) ^ 6 ∧
    (curve (l : ℚ)).c₄ = 2 ^ 4 * 13 * (l : ℚ) ^ 2 ∧
    IsUnit (curve (l : ℚ)).Δ ∧
    (curve (l : ℚ)).IsElliptic ∧
    (∀ _ : (curve (l : ℚ)).IsElliptic, (curve (l : ℚ)).j = 2 ^ 4 * 13 ^ 3 / 3 ^ 2) ∧
    (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, (curve (l : ℚ)).a₁ = a₁ ∧ (curve (l : ℚ)).a₂ = a₂ ∧
      (curve (l : ℚ)).a₃ = a₃ ∧ (curve (l : ℚ)).a₄ = a₄ ∧ (curve (l : ℚ)).a₆ = a₆) ∧
    (∀ (q : ℕ) (_ : Fact q.Prime), ((curve (l : ℚ)).baseChange ℚ_[q]).IsMinimal ℤ_[q]) ∧
    (∀ (q : ℕ) (_ : Fact q.Prime), ¬ q ∣ 6 * l →
      ((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
    (∀ _ : Fact (Nat.Prime 3),
      ((curve (l : ℚ)).baseChange ℚ_[3]).HasMultiplicativeReduction ℤ_[3]) ∧
    (∀ (q : ℕ) (_ : Fact q.Prime), (q = 2 ∨ q ∣ l) →
      ¬ (((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] ∨
        ((curve (l : ℚ)).baseChange ℚ_[q]).HasMultiplicativeReduction ℤ_[q])) ∧
    (∀ _ : (curve (l : ℚ)).IsElliptic, ∀ (q : ℕ) (_ : Fact q.Prime), q ≠ 3 →
      0 ≤ padicValRat q (curve (l : ℚ)).j) ∧
    (∀ _ : Fact (Nat.Prime 3),
      ((curve (l : ℚ)).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3]) := by
  have h2 : ¬ 2 ∣ l := by omega
  have h3 : ¬ 3 ∣ l := by omega
  have hl3 : l % 3 = 2 := by omega
  exact ⟨curve_Δ_eq l, curve_c₄_eq l, curve_isUnit_Δ hl, curve_isElliptic hl,
    fun _ => curve_j_eq l, curve_integral l, curve_isMinimal hsf h2 h3, curve_hasGoodReduction l,
    curve_hasMultiplicativeReduction_three h3, curve_not_semistable l,
    fun _ => curve_padicValRat_j_nonneg l, curve_hasSplitMultiplicativeReduction_three hl3⟩

/-- (k) The facts (a)–(j) at `l = 11`. No hypothesis. -/
theorem curve_eleven :
    (curve ((11 : ℕ) : ℚ)).Δ = 2 ^ 8 * 3 ^ 2 * ((11 : ℕ) : ℚ) ^ 6 ∧
    (curve ((11 : ℕ) : ℚ)).c₄ = 2 ^ 4 * 13 * ((11 : ℕ) : ℚ) ^ 2 ∧
    IsUnit (curve ((11 : ℕ) : ℚ)).Δ ∧
    (curve ((11 : ℕ) : ℚ)).IsElliptic ∧
    (∀ _ : (curve ((11 : ℕ) : ℚ)).IsElliptic,
      (curve ((11 : ℕ) : ℚ)).j = 2 ^ 4 * 13 ^ 3 / 3 ^ 2) ∧
    (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, (curve ((11 : ℕ) : ℚ)).a₁ = a₁ ∧ (curve ((11 : ℕ) : ℚ)).a₂ = a₂ ∧
      (curve ((11 : ℕ) : ℚ)).a₃ = a₃ ∧ (curve ((11 : ℕ) : ℚ)).a₄ = a₄ ∧
      (curve ((11 : ℕ) : ℚ)).a₆ = a₆) ∧
    (∀ (q : ℕ) (_ : Fact q.Prime),
      ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[q]).IsMinimal ℤ_[q]) ∧
    (∀ (q : ℕ) (_ : Fact q.Prime), ¬ q ∣ 6 * 11 →
      ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
    (∀ _ : Fact (Nat.Prime 3),
      ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[3]).HasMultiplicativeReduction ℤ_[3]) ∧
    (∀ (q : ℕ) (_ : Fact q.Prime), (q = 2 ∨ q ∣ 11) →
      ¬ (((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] ∨
        ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[q]).HasMultiplicativeReduction ℤ_[q])) ∧
    (∀ _ : (curve ((11 : ℕ) : ℚ)).IsElliptic, ∀ (q : ℕ) (_ : Fact q.Prime), q ≠ 3 →
      0 ≤ padicValRat q (curve ((11 : ℕ) : ℚ)).j) ∧
    (∀ _ : Fact (Nat.Prime 3),
      ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3]) :=
  curve_facts eleven_hyps.1 eleven_hyps.2.1 eleven_hyps.2.2

end ZInQ.Manuscript.PoleS12.HRankV1
