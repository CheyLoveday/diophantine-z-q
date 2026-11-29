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
* (l) `curve_LFunction_three`: Mathlib's `a₃(E_l) = (curve l).LFunction 3 = 1`.
* (m) `curve_LFunction_eq_zero`: `a_q(E_l) = 0` at `q = 2` and at every prime `q ∣ l`.
* `curve_facts`: all of the above in the package's bundled form (the statement text of the
  package interface `CurveLFacts`).
* `g1LocalGood_holds` (the package's `G1LocalGood`): for `E/ℚ` with integral coefficients and
  good reduction at `p` over `ℤ_[p]`, `E.LFunction p = p + 1 - #Ẽ_p(𝔽_p)`, with `Ẽ_p` the curve
  over `ZMod p` with the coefficients reduced mod `p`.

The local predicates are Mathlib's `IsMinimal`, `HasGoodReduction`, `HasMultiplicativeReduction`
and `HasSplitMultiplicativeReduction` over `ℤ_[q]`, for the base change of the curve to `ℚ_[q]`.
The local arguments are written for any discrete valuation ring `R` whose maximal ideal meets `ℤ`
like that of `ℤ_[q]` (`IntLiesOver R q`), and are then specialized to `ℤ_[q]` and to the integers
of the completion of `ℚ` at a finite place, where Mathlib's `WeierstrassCurve.LFunction` reads
its local factors. The bridge to Mathlib's L-function has three general parts: the Euler product
at a prime power (`LFunction_apply_prime_pow`), the invariance of the reduction type under a
change between minimal models (`hasGoodReduction_minimal_iff` and its multiplicative and split
companions, through `splitPoly_smul`), and the point count of the reduction under a change of
variables and a residue field isomorphism (`card_point_smul`, `card_point_map_ringEquiv`).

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

section IntModel

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [Algebra ℚ K]

/-- A curve over `ℚ` coming from `E_ℤ` over `ℤ` has base change to `K` equal to that of `E_ℤ`
through `R`. Hypothesis: `E = E_ℤ` over `ℚ`. -/
theorem baseChange_eq_of_eq_map {E : WeierstrassCurve ℚ} {EZ : WeierstrassCurve ℤ}
    (hE : E = EZ.map (Int.castRingHom ℚ)) :
    E.baseChange K = (EZ.map (Int.castRingHom R)).baseChange K := by
  rw [hE]
  simp only [baseChange, map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- Such a base change is integral over `R`. Hypothesis: `E = E_ℤ` over `ℚ`. -/
theorem isIntegral_of_eq_map {E : WeierstrassCurve ℚ} {EZ : WeierstrassCurve ℤ}
    (hE : E = EZ.map (Int.castRingHom ℚ)) : (E.baseChange K).IsIntegral R :=
  ⟨⟨_, baseChange_eq_of_eq_map hE⟩⟩

/-- Its integral model over `R` is `E_ℤ` mapped to `R`. Hypotheses: `K` is a fraction field of
`R`, `E = E_ℤ` over `ℚ`; the statement holds for every proof of integrality. -/
theorem integralModel_of_eq_map [IsFractionRing R K] {E : WeierstrassCurve ℚ}
    {EZ : WeierstrassCurve ℤ} (hE : E = EZ.map (Int.castRingHom ℚ))
    [(E.baseChange K).IsIntegral R] :
    (E.baseChange K).integralModel R = EZ.map (Int.castRingHom R) :=
  map_injective (IsFractionRing.injective R K)
    ((baseChange_integralModel_eq R _).trans (baseChange_eq_of_eq_map hE))

/-- Its discriminant is the image of the integer `Δ(E_ℤ)`. Hypothesis: `E = E_ℤ` over `ℚ`. -/
theorem baseChange_Δ_of_eq_map {E : WeierstrassCurve ℚ} {EZ : WeierstrassCurve ℤ}
    (hE : E = EZ.map (Int.castRingHom ℚ)) :
    (E.baseChange K).Δ = algebraMap R K (EZ.Δ : R) := by
  rw [baseChange_eq_of_eq_map (R := R) hE, baseChange, map_Δ, map_Δ]
  rfl

/-- Its `c₄` is the image of the integer `c₄(E_ℤ)`. Hypothesis: `E = E_ℤ` over `ℚ`. -/
theorem baseChange_c₄_of_eq_map {E : WeierstrassCurve ℚ} {EZ : WeierstrassCurve ℤ}
    (hE : E = EZ.map (Int.castRingHom ℚ)) :
    (E.baseChange K).c₄ = algebraMap R K (EZ.c₄ : R) := by
  rw [baseChange_eq_of_eq_map (R := R) hE, baseChange, map_c₄, map_c₄]
  rfl

end IntModel

section Model

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [Algebra ℚ K]

/-- The base change of `E_l` to `K` is the base change of the integral model through `R`.
No hypothesis on `l`. -/
theorem baseChange_curve_eq (l : ℕ) :
    (curve (l : ℚ)).baseChange K = ((curveZ l).map (Int.castRingHom R)).baseChange K :=
  baseChange_eq_of_eq_map (curve_eq_map l)

/-- The base change of `E_l` to `K` is integral over `R`. No hypothesis on `l`. -/
theorem curve_isIntegral (l : ℕ) : ((curve (l : ℚ)).baseChange K).IsIntegral R :=
  isIntegral_of_eq_map (curve_eq_map l)

/-- The integral model over `R` of the base change of `E_l` to `K` is the integral model
`curveZ l` mapped to `R`. Hypothesis: `K` is a fraction field of `R`. No hypothesis on `l`; the
statement holds for every proof of integrality. -/
theorem integralModel_curve [IsFractionRing R K] (l : ℕ)
    [((curve (l : ℚ)).baseChange K).IsIntegral R] :
    ((curve (l : ℚ)).baseChange K).integralModel R = (curveZ l).map (Int.castRingHom R) :=
  integralModel_of_eq_map (curve_eq_map l)

/-- `Δ` of the base change of `E_l` to `K`, as the image of the integer `2304 l⁶`.
No hypothesis on `l`. -/
theorem curve_baseChange_Δ (l : ℕ) :
    ((curve (l : ℚ)).baseChange K).Δ = algebraMap R K ((2304 * (l : ℤ) ^ 6 : ℤ) : R) := by
  rw [baseChange_Δ_of_eq_map (R := R) (curve_eq_map l), curveZ_Δ]

/-- `c₄` of the base change of `E_l` to `K`, as the image of the integer `208 l²`.
No hypothesis on `l`. -/
theorem curve_baseChange_c₄ (l : ℕ) :
    ((curve (l : ℚ)).baseChange K).c₄ = algebraMap R K ((208 * (l : ℤ) ^ 2 : ℤ) : R) := by
  rw [baseChange_c₄_of_eq_map (R := R) (curve_eq_map l), curveZ_c₄]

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

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

/-! ### Places of `ℚ` -/

/-- The rational prime below a finite place `v` of `ℚ`. -/
noncomputable abbrev placePrime (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
  (Rat.HeightOneSpectrum.primesEquiv v : ℕ)

/-- The rational prime below a place is prime. No hypothesis. -/
theorem placePrime_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (placePrime v).Prime :=
  (Rat.HeightOneSpectrum.primesEquiv v).2

/-- Distinct places lie over distinct primes. No hypothesis. -/
theorem placePrime_injective : Function.Injective placePrime :=
  fun _ _ h => Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

/-- The finite place of `ℚ` over a prime `p`. Hypothesis: `p` is prime. -/
noncomputable def placeOf (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩

/-- The place over `p` lies over `p`. Hypothesis: `p` is prime. -/
theorem placePrime_placeOf (p : ℕ) (hp : p.Prime) : placePrime (placeOf p hp) = p :=
  congrArg Subtype.val (Equiv.apply_symm_apply Rat.HeightOneSpectrum.primesEquiv _)

/-- The residue field of the completion of `ℚ` at `v` has `p_v` elements. No hypothesis. -/
theorem card_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = placePrime v := by
  have : Fact (placePrime v).Prime := ⟨placePrime_prime v⟩
  set e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv,
    Nat.card_congr (PadicInt.residueField (p := placePrime v)).toEquiv, Nat.card_zmod]

/-- The integers of the completion of `ℚ` at `v` lie over `p_v`. No hypothesis. -/
theorem adicCompletionIntegers_intLiesOver (v : HeightOneSpectrum (𝓞 ℚ)) :
    IntLiesOver (v.adicCompletionIntegers ℚ) (placePrime v) := by
  have : Fact (placePrime v).Prime := ⟨placePrime_prime v⟩
  set e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  have hmax : (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)).map e =
      IsLocalRing.maximalIdeal ℤ_[placePrime v] :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)
  intro N n
  rw [← padicInt_intLiesOver (placePrime v) N n, ← hmax, ← Ideal.map_pow, ← map_intCast e N,
    ← Ideal.mem_comap, Ideal.comap_map_of_bijective e e.bijective]

/-! ### The Euler product at a prime power -/

open ArithmeticFunction in
/-- A Dirichlet convolution at a prime power. Hypothesis: `p` prime. -/
theorem mul_apply_prime_pow (g h : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (g * h) (p ^ k) = ∑ i ∈ Finset.range (k + 1), g (p ^ i) * h (p ^ (k - i)) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => g a * h b), Nat.divisors_prime_pow hp,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Nat.pow_div (Finset.mem_range_succ_iff.mp hi) hp.pos]

open ArithmeticFunction in
/-- `f(q⁻ˢ)` vanishes at the positive powers of a prime `p ≠ q`. Hypotheses: `q`, `p` prime,
`q ≠ p`, `0 < i`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≠ p)
    (f : PowerSeries ℤ) {i : ℕ} (hi : 0 < i) : ofPowerSeries q f (p ^ i) = 0 := by
  rw [ofPowerSeries_apply hq.one_lt, Function.extend_apply']
  · rfl
  rintro ⟨a, ha⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simp only [pow_zero] at ha
    exact hp.one_lt.ne' (Nat.pow_eq_one.mp ha.symm |>.resolve_right hi.ne')
  · have hdvd : q ∣ p ^ i := ha ▸ dvd_pow_self q ha0.ne'
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

open ArithmeticFunction in
/-- A finite product of local factors `f_i(q_i⁻ˢ)` at a prime power `p ^ k`: the factor at the
index `i₀` over `p` gives the `k`-th coefficient, the others contribute nothing. Hypotheses: the
`q_i` are primes, `i ↦ q_i` is injective, every `f_i` has constant coefficient `1`, `p` is prime
and `q_{i₀} = p`. -/
theorem prod_ofPowerSeries_apply_prime_pow {ι : Type*} [DecidableEq ι] (q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (f : ι → PowerSeries ℤ)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) {p : ℕ} (hp : p.Prime) (i₀ : ι)
    (hi₀ : q i₀ = p) (s : Finset ι) (k : ℕ) :
    (∏ i ∈ s, ofPowerSeries (q i) (f i)) (p ^ k) =
      if i₀ ∈ s then PowerSeries.coeff k (f i₀) else if k = 0 then 1 else 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ite_false, ArithmeticFunction.one_apply]
    by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_right (fun h => hk ((Nat.pow_eq_one.mp h).resolve_left hp.ne_one)),
        ite_eq_right hk]
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, mul_apply_prime_pow _ _ hp]
    by_cases hw0 : w = i₀
    · subst hw0
      rw [ite_eq_left (Finset.mem_insert_self w s), Finset.sum_eq_single k]
      · rw [Nat.sub_self, ih 0, ite_eq_right hw, ite_eq_left rfl, mul_one, ← hi₀,
          ofPowerSeries_apply_pow (hq w).one_lt]
      · intro i hi hik
        have hlt : 0 < k - i := by
          have := Finset.mem_range_succ_iff.mp hi
          omega
        rw [ih (k - i), ite_eq_right hw, ite_eq_right hlt.ne', mul_zero]
      · intro h
        exact absurd (Finset.mem_range_succ_iff.mpr le_rfl) h
    · have hqw : q w ≠ p := fun h => hw0 (hinj (h.trans hi₀.symm))
      rw [Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, ih k, pow_zero, ofPowerSeries_apply_one, hf w, one_mul]
        simp only [Finset.mem_insert, Ne.symm hw0, false_or]
      · intro i _ hi0
        rw [ofPowerSeries_apply_prime_pow_of_ne (hq w) hp hqw _ (Nat.pos_of_ne_zero hi0), zero_mul]
      · intro h
        exact absurd (Finset.mem_range_succ_iff.mpr (Nat.zero_le k)) h

/-- The local power series of a Weierstrass curve has constant coefficient `1`. No hypothesis
beyond the standing ones on `R` and `K`. -/
theorem constantCoeff_localPowerSeries {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  rw [localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  simp

/-- The first coefficient of the local power series is minus the linear coefficient of the local
polynomial. No hypothesis beyond the standing ones on `R` and `K`. -/
theorem coeff_one_localPowerSeries {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.coeff 1 (W.localPowerSeries R) = -(W.localPolynomial R).coeff 1 := by
  rw [localPowerSeries, PowerSeries.coeff_invOfUnit]
  simp [Finset.Nat.antidiagonal_succ, Polynomial.coeff_coe]

/-- **The Euler product at a prime power.** For every `E/ℚ` and prime `p`, `E.LFunction (p ^ k)`
is the `k`-th coefficient of the local power series at the place over `p`. Hypothesis: `p`
prime. -/
theorem LFunction_apply_prime_pow (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange ((placeOf p hp).adicCompletion ℚ)).localPowerSeries
        ((placeOf p hp).adicCompletionIntegers ℚ)) := by
  classical
  set q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) with hqdef
  have hqv : ∀ v, q v = placePrime v := card_residueField_adicCompletionIntegers
  have hN : Northcott q := by
    constructor
    intro b
    have hset : {v | q v ≤ b} =
        Rat.HeightOneSpectrum.primesEquiv ⁻¹' {p : Nat.Primes | (p : ℕ) ≤ b} := by
      ext v
      simp [hqv]
    rw [hset]
    refine Set.Finite.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn) ?_
    exact (Set.finite_le_nat b).preimage (Subtype.val_injective.injOn)
  obtain ⟨s, hs, hs'⟩ := ((ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q
    (fun v => (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
    (fun v => constantCoeff_localPowerSeries _) (p ^ k)).and
    (Filter.eventually_ge_atTop {placeOf p hp})).exists
  rw [show E.LFunction = ArithmeticFunction.eulerProduct (fun v => ArithmeticFunction.ofPowerSeries
      (q v) ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)))
      from rfl, ← hs,
    prod_ofPowerSeries_apply_prime_pow q (fun v => (hqv v) ▸ placePrime_prime v)
      (fun v w h => placePrime_injective (by rw [← hqv, ← hqv]; exact h))
      _ (fun v => constantCoeff_localPowerSeries _) hp (placeOf p hp)
      (by rw [hqv, placePrime_placeOf]) s k,
    ite_eq_left (hs' (Finset.mem_singleton_self _))]

/-! ### Changing between minimal models -/

section MinimalModels

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A minimal model has the largest valuation of `Δ` among integral models. Hypotheses: `W` is
minimal, `C • W` is integral. -/
theorem val_Δ_smul_le (W : WeierstrassCurve K) [hW : W.IsMinimal R] (C : VariableChange K)
    (hC : (C • W).IsIntegral R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
  have h1 : ((1 : VariableChange K) • W).IsIntegral R := by
    rw [one_smul]
    infer_instance
  have key : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) := by
    rcases le_total (valuation_Δ_aux R ((1 : VariableChange K) • W))
      (valuation_Δ_aux R (C • W)) with h' | h'
    · exact hW.val_Δ_maximal.2 hC h'
    · exact h'
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral (hW := hC),
    valuation_Δ_aux_eq_of_isIntegral (hW := h1), one_smul] at key
  exact key

/-- A change of variables between two minimal models has `v(u) = 1`. Hypotheses: `W` and `C • W`
are minimal, and `Δ(W) ≠ 0`. -/
theorem val_u_inv_eq_one (W : WeierstrassCurve K) [W.IsMinimal R] (C : VariableChange K)
    [(C • W).IsMinimal R] (hΔ : W.Δ ≠ 0) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u⁻¹ : K) = 1 := by
  have h1 := val_Δ_smul_le (R := R) W C inferInstance
  have h2 := val_Δ_smul_le (R := R) (C • W) C⁻¹ (by rw [inv_smul_smul]; infer_instance)
  rw [inv_smul_smul] at h2
  have heq := le_antisymm h1 h2
  rw [variableChange_Δ, map_mul, map_pow] at heq
  have hd : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hΔ
  have ha : valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u⁻¹ : K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
  obtain ⟨A, hA⟩ : ∃ A : ℤ,
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u⁻¹ : K) = WithZero.exp A :=
    ⟨_, (WithZero.exp_log ha).symm⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ,
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = WithZero.exp D :=
    ⟨_, (WithZero.exp_log hd).symm⟩
  rw [hA, hD, ← WithZero.exp_nsmul, ← WithZero.exp_add] at heq
  rw [hA, ← WithZero.exp_zero]
  have := WithZero.exp_injective heq
  simp only [nsmul_eq_mul] at this
  push_cast at this
  congr 1
  omega

/-- An element of valuation `1` of the fraction field is the image of a unit. Hypothesis:
`v(x) = 1`. -/
theorem exists_unit_of_val_eq_one {x : K}
    (hx : valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1) :
    ∃ u : Rˣ, algebraMap R K u = x := by
  have hunit : ∀ r : R,
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) = 1 → IsUnit r := by
    intro r hr
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h := (valuation_lt_one_iff_mem (K := K) (IsDiscreteValuationRing.maximalIdeal R) r).mpr
      hmem
    rw [hr] at h
    exact lt_irrefl _ h
  rcases ValuationRing.isInteger_or_isInteger R x with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨(hunit r (hr ▸ hx)).unit, hr⟩
  · have hr1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) = 1 := by
      rw [hr, map_inv₀, hx, inv_one]
    obtain ⟨u0, hu0⟩ := hunit r hr1
    refine ⟨u0⁻¹, ?_⟩
    have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx; exact zero_ne_one hx
    have hmul : algebraMap R K ↑u0⁻¹ * algebraMap R K ↑u0 = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hu0, hr] at hmul
    exact (mul_inv_eq_one₀ hx0).mp hmul

/-- Good reduction passes to another minimal model. Hypotheses: `W` and `C • W` minimal, `W`
has good reduction. -/
theorem hasGoodReduction_smul (W : WeierstrassCurve K) [W.IsMinimal R] (C : VariableChange K)
    [hC : (C • W).IsMinimal R] (hW : W.HasGoodReduction R) : (C • W).HasGoodReduction R := by
  have hΔ : W.Δ ≠ 0 := fun h => by
    have := hW.goodReduction
    rw [h, map_zero] at this
    exact zero_ne_one this
  refine { toIsMinimal := hC, goodReduction := ?_ }
  rw [variableChange_Δ, map_mul, map_pow, val_u_inv_eq_one (R := R) W C hΔ, one_pow, one_mul]
  exact hW.goodReduction

/-- Multiplicative reduction passes to another minimal model. Hypotheses: `W` and `C • W`
minimal, `Δ(W) ≠ 0`, `W` has multiplicative reduction. -/
theorem hasMultiplicativeReduction_smul (W : WeierstrassCurve K) [W.IsMinimal R]
    (C : VariableChange K) [hC : (C • W).IsMinimal R] (hΔ : W.Δ ≠ 0)
    (hW : W.HasMultiplicativeReduction R) : (C • W).HasMultiplicativeReduction R := by
  have hu := val_u_inv_eq_one (R := R) W C hΔ
  refine { toIsMinimal := hC, badReduction := ?_, multiplicativeReduction := ?_ }
  · rw [variableChange_Δ, map_mul, map_pow, hu, one_pow, one_mul]
    exact hW.badReduction
  · rw [variableChange_c₄, map_mul, map_pow, hu, one_pow, one_mul]
    exact hW.multiplicativeReduction

open Polynomial in
/-- Mathlib's split polynomial `c₄ T² + a₁ c₄ T - (54 b₆ - 3 b₂ b₄ + a₂ c₄)` of a Weierstrass
curve over a commutative ring. -/
noncomputable def splitPoly {A : Type*} [CommRing A] (J : WeierstrassCurve A) : A[X] :=
  C J.c₄ * X ^ 2 + C (J.a₁ * J.c₄) * X - C (54 * J.b₆ - 3 * J.b₂ * J.b₄ + J.a₂ * J.c₄)

open Polynomial in
/-- The split polynomial commutes with ring homomorphisms. No hypothesis. -/
theorem map_splitPoly {A B : Type*} [CommRing A] [CommRing B] (J : WeierstrassCurve A)
    (φ : A →+* B) : (splitPoly J).map φ = splitPoly (J.map φ) := by
  simp only [splitPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, map_sub, map_add,
    map_ofNat, Polynomial.map_ofNat, map_c₄, map_a₁, map_a₂, map_b₂, map_b₄, map_b₆]

open Polynomial in
/-- Over a field, a change of variables `(u, r, s, t)` turns the split polynomial `P` into
`u⁻⁶ · P(u T + s)`. No hypothesis. -/
theorem splitPoly_smul {k : Type*} [Field k] (J : WeierstrassCurve k) (D : VariableChange k) :
    splitPoly (D • J) =
      C ((↑D.u⁻¹ : k) ^ 6) * (splitPoly J).comp (C (↑D.u : k) * X + C D.s) := by
  have hu : (↑D.u : k) ≠ 0 := D.u.ne_zero
  have hv : (↑D.u⁻¹ : k) = (↑D.u)⁻¹ := Units.val_inv_eq_inv_val _
  have key : ∀ α β γ α' β' γ' : k, α = α' → β = β' → γ = γ' →
      C α * X ^ 2 + C β * X + C γ = C α' * X ^ 2 + C β' * X + C γ' := by
    intro α β γ α' β' γ' h1 h2 h3
    rw [h1, h2, h3]
  have hR : C ((↑D.u⁻¹ : k) ^ 6) * (C J.c₄ * (C (↑D.u : k) * X + C D.s) ^ 2 +
      C (J.a₁ * J.c₄) * (C (↑D.u : k) * X + C D.s) -
        C (54 * J.b₆ - 3 * J.b₂ * J.b₄ + J.a₂ * J.c₄)) =
      C ((↑D.u⁻¹ : k) ^ 6 * J.c₄ * (↑D.u : k) ^ 2) * X ^ 2 +
        C ((↑D.u⁻¹ : k) ^ 6 * (2 * J.c₄ * (↑D.u : k) * D.s + J.a₁ * J.c₄ * (↑D.u : k))) * X +
        C ((↑D.u⁻¹ : k) ^ 6 * (J.c₄ * D.s ^ 2 + J.a₁ * J.c₄ * D.s -
          (54 * J.b₆ - 3 * J.b₂ * J.b₄ + J.a₂ * J.c₄))) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
    ring
  rw [splitPoly, splitPoly]
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp, Polynomial.X_comp]
  rw [hR, sub_eq_add_neg, ← map_neg C]
  apply key
  · rw [variableChange_c₄, hv]
    field_simp
  · rw [variableChange_a₁, variableChange_c₄, hv]
    field_simp
    ring
  · rw [variableChange_b₆, variableChange_b₂, variableChange_b₄, variableChange_a₂,
      variableChange_c₄]
    simp only [WeierstrassCurve.c₄]
    ring

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The integral model of `C • W` is `C_R • (integral model of W)` when `C` descends to `R`.
Hypotheses: `W`, `C • W` integral; `C = C_R` base changed. -/
theorem integralModel_smul (W : WeierstrassCurve K) [W.IsIntegral R] (C : VariableChange K)
    [(C • W).IsIntegral R] (CR : VariableChange R) (hCR : CR.baseChange K = C) :
    (C • W).integralModel R = CR • W.integralModel R := by
  apply map_injective (IsFractionRing.injective R K)
  change ((C • W).integralModel R).baseChange K = (CR • W.integralModel R).baseChange K
  rw [baseChange_integralModel_eq, baseChange, ← map_variableChange]
  change C • W = CR.baseChange K • (W.integralModel R).baseChange K
  rw [baseChange_integralModel_eq, hCR]

open Polynomial in
/-- Split multiplicative reduction passes to another minimal model. Hypotheses: `W` and `C • W`
minimal, `Δ(W) ≠ 0`, `W` has split multiplicative reduction. -/
theorem hasSplitMultiplicativeReduction_smul (W : WeierstrassCurve K) [W.IsMinimal R]
    (C : VariableChange K) [hC : (C • W).IsMinimal R] (hΔ : W.Δ ≠ 0)
    (hW : W.HasSplitMultiplicativeReduction R) : (C • W).HasSplitMultiplicativeReduction R := by
  have hm := hasMultiplicativeReduction_smul (R := R) W C hΔ hW.toHasMultiplicativeReduction
  refine { toHasMultiplicativeReduction := hm, splitMultiplicativeReduction := ?_ }
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u : K) = 1 := by
    have h := val_u_inv_eq_one (R := R) W C hΔ
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at h
    exact h
  obtain ⟨u', hu'⟩ := exists_unit_of_val_eq_one hu
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral (W := W) (W' := C • W) rfl hu'
  have hsplit := hW.splitMultiplicativeReduction
  change ((splitPoly (W.integralModel R)).map
    (algebraMap R (IsLocalRing.ResidueField R))).Splits at hsplit
  change ((splitPoly ((C • W).integralModel R)).map
    (algebraMap R (IsLocalRing.ResidueField R))).Splits
  rw [integralModel_smul W C CR hCR, map_splitPoly, ← map_variableChange, splitPoly_smul]
  rw [map_splitPoly] at hsplit
  exact (Splits.C _).mul (hsplit.comp_of_degree_le_one (degree_linear_le))

/-- The chosen minimal model `W.minimal R` is `C • W` for the chosen `C`. No hypothesis. -/
theorem minimal_eq_smul (W : WeierstrassCurve K) :
    W.minimal R = (W.exists_isMinimal R).choose • W := rfl

/-- If `W` is minimal, the chosen minimal model has good reduction exactly when `W` has.
Hypotheses: `W` minimal, `Δ(W) ≠ 0`. -/
theorem hasGoodReduction_minimal_iff (W : WeierstrassCurve K) [W.IsMinimal R] :
    (W.minimal R).HasGoodReduction R ↔ W.HasGoodReduction R := by
  set C := (W.exists_isMinimal R).choose
  have hC : (C • W).IsMinimal R := (W.exists_isMinimal R).choose_spec
  constructor
  · intro h
    have h' := hasGoodReduction_smul (R := R) (C • W) C⁻¹
      (hC := by rw [inv_smul_smul]; infer_instance) h
    rwa [inv_smul_smul] at h'
  · exact hasGoodReduction_smul (R := R) W C

/-- If `W` is minimal, the chosen minimal model has multiplicative reduction exactly when `W` has.
Hypotheses: `W` minimal, `Δ(W) ≠ 0`. -/
theorem hasMultiplicativeReduction_minimal_iff (W : WeierstrassCurve K) [W.IsMinimal R]
    (hΔ : W.Δ ≠ 0) :
    (W.minimal R).HasMultiplicativeReduction R ↔ W.HasMultiplicativeReduction R := by
  set C := (W.exists_isMinimal R).choose
  have hC : (C • W).IsMinimal R := (W.exists_isMinimal R).choose_spec
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  constructor
  · intro h
    have h' := hasMultiplicativeReduction_smul (R := R) (C • W) C⁻¹
      (hC := by rw [inv_smul_smul]; infer_instance) hΔ' h
    rwa [inv_smul_smul] at h'
  · exact hasMultiplicativeReduction_smul (R := R) W C hΔ

/-- If `W` is minimal, the chosen minimal model has split multiplicative reduction exactly when
`W` has. Hypotheses: `W` minimal, `Δ(W) ≠ 0`. -/
theorem hasSplitMultiplicativeReduction_minimal_iff (W : WeierstrassCurve K) [W.IsMinimal R]
    (hΔ : W.Δ ≠ 0) :
    (W.minimal R).HasSplitMultiplicativeReduction R ↔ W.HasSplitMultiplicativeReduction R := by
  set C := (W.exists_isMinimal R).choose
  have hC : (C • W).IsMinimal R := (W.exists_isMinimal R).choose_spec
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  constructor
  · intro h
    have h' := hasSplitMultiplicativeReduction_smul (R := R) (C • W) C⁻¹
      (hC := by rw [inv_smul_smul]; infer_instance) hΔ' h
    rwa [inv_smul_smul] at h'
  · exact hasSplitMultiplicativeReduction_smul (R := R) W C hΔ

open Polynomial in
/-- The local polynomial of a minimal model with good reduction:
`1 - a T + q T²`, `q = #κ`, `a = q + 1 - #(reduction of the chosen minimal model)`.
Hypotheses: `W` minimal with good reduction. -/
theorem localPolynomial_of_hasGoodReduction (W : WeierstrassCurve K) [W.IsMinimal R]
    (h : W.HasGoodReduction R) :
    W.localPolynomial R =
      1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
          (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)) * X +
        C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  rw [localPolynomial, ite_eq_left ((hasGoodReduction_minimal_iff W).mpr h)]

open Polynomial in
/-- The local polynomial of a minimal model with split multiplicative reduction is `1 - T`.
Hypotheses: `W` minimal, `Δ(W) ≠ 0`, split multiplicative reduction. -/
theorem localPolynomial_of_hasSplitMultiplicativeReduction (W : WeierstrassCurve K)
    [W.IsMinimal R] (hΔ : W.Δ ≠ 0) (h : W.HasSplitMultiplicativeReduction R) :
    W.localPolynomial R = 1 - X := by
  have hs := (hasSplitMultiplicativeReduction_minimal_iff W hΔ).mpr h
  rw [localPolynomial, ite_eq_right hs.toHasMultiplicativeReduction.not_hasGoodReduction,
    ite_eq_left hs]

open Polynomial in
/-- The local polynomial of a minimal model with neither good nor multiplicative reduction is `1`.
Hypotheses: `W` minimal, `Δ(W) ≠ 0`, not good, not multiplicative. -/
theorem localPolynomial_of_additive (W : WeierstrassCurve K) [W.IsMinimal R] (hΔ : W.Δ ≠ 0)
    (hg : ¬ W.HasGoodReduction R) (hm : ¬ W.HasMultiplicativeReduction R) :
    W.localPolynomial R = 1 := by
  have hg' : ¬ (W.minimal R).HasGoodReduction R :=
    fun h => hg ((hasGoodReduction_minimal_iff W).mp h)
  have hm' : ¬ (W.minimal R).HasMultiplicativeReduction R :=
    fun h => hm ((hasMultiplicativeReduction_minimal_iff W hΔ).mp h)
  have hs' : ¬ (W.minimal R).HasSplitMultiplicativeReduction R :=
    fun h => hm' h.toHasMultiplicativeReduction
  rw [localPolynomial, ite_eq_right hg', ite_eq_right hs', ite_eq_right hm']

end MinimalModels

/-! ### `a₃(E_l) = 1` and `a_q(E_l) = 0` at `q = 2` and `q ∣ l` -/

/-- `Δ` of the base change of `E_l` is nonzero. Hypothesis: `0 < l`. -/
theorem curve_baseChange_Δ_ne_zero {K : Type*} [Field K] [Algebra ℚ K] {l : ℕ} (hl : 0 < l) :
    ((curve (l : ℚ)).baseChange K).Δ ≠ 0 := by
  rw [baseChange, map_Δ]
  exact (map_ne_zero _).mpr (curve_isUnit_Δ hl).ne_zero

/-- (l) `a₃(E_l) = 1`: Mathlib's L-function coefficient at `3`. Hypotheses: `0 < l`, `Squarefree l`,
`l % 12 = 11`. -/
theorem curve_LFunction_three {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (hmod : l % 12 = 11) :
    (curve (l : ℚ)).LFunction 3 = 1 := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  set v := placeOf 3 hp3
  have hR : IntLiesOver (v.adicCompletionIntegers ℚ) 3 := by
    have h := adicCompletionIntegers_intLiesOver v
    rwa [placePrime_placeOf] at h
  have hmin : ((curve (l : ℚ)).baseChange (v.adicCompletion ℚ)).IsMinimal
      (v.adicCompletionIntegers ℚ) :=
    curve_isMinimal_of_intLiesOver hR hp3 hsf (by omega) (by omega)
  have hsplit := curve_hasSplitMultiplicativeReduction_of_intLiesOver_three
    (K := v.adicCompletion ℚ) hR (show l % 3 = 2 by omega)
  have h := LFunction_apply_prime_pow (curve (l : ℚ)) hp3 1
  rw [pow_one] at h
  rw [h, coeff_one_localPowerSeries, localPolynomial_of_hasSplitMultiplicativeReduction _
    (curve_baseChange_Δ_ne_zero hl) hsplit]
  simp [Polynomial.coeff_one]

/-- (m) `a_q(E_l) = 0` at `q = 2` and at every prime `q ∣ l`. Hypotheses: `0 < l`,
`Squarefree l`, `l % 12 = 11`. -/
theorem curve_LFunction_eq_zero {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (hmod : l % 12 = 11) :
    ∀ q : ℕ, q.Prime → (q = 2 ∨ q ∣ l) → (curve (l : ℚ)).LFunction q = 0 := by
  intro q hq hql
  set v := placeOf q hq
  have hR : IntLiesOver (v.adicCompletionIntegers ℚ) q := by
    have h := adicCompletionIntegers_intLiesOver v
    rwa [placePrime_placeOf] at h
  have hmin : ((curve (l : ℚ)).baseChange (v.adicCompletion ℚ)).IsMinimal
      (v.adicCompletionIntegers ℚ) :=
    curve_isMinimal_of_intLiesOver hR hq hsf (by omega) (by omega)
  have h2l : q ∣ 2 * l := by
    rcases hql with rfl | h
    · exact dvd_mul_right 2 l
    · exact dvd_mul_of_dvd_right h 2
  have hns := curve_not_semistable_of_intLiesOver (K := v.adicCompletion ℚ) hR h2l
  have h := LFunction_apply_prime_pow (curve (l : ℚ)) hq 1
  rw [pow_one] at h
  rw [h, coeff_one_localPowerSeries, localPolynomial_of_additive _
    (curve_baseChange_Δ_ne_zero hl) (fun hg => hns (Or.inl hg)) (fun hm => hns (Or.inr hm))]
  simp [Polynomial.coeff_one]

/-! ### `G1`: the coefficient at a good prime -/


/-- Nonsingular points under a change of variables over a field: `(x, y)` is nonsingular on
`D • J` exactly when `(u²x + r, u³y + u²sx + t)` is nonsingular on `J`. No hypothesis. -/
theorem nonsingular_smul_iff {k : Type*} [Field k] (J : WeierstrassCurve k)
    (D : VariableChange k) (x y : k) :
    (D • J).toAffine.Nonsingular x y ↔ J.toAffine.Nonsingular (↑D.u ^ 2 * x + D.r)
      (↑D.u ^ 3 * y + ↑D.u ^ 2 * D.s * x + D.t) := by
  have hu : (↑D.u : k) ≠ 0 := D.u.ne_zero
  have hv : (↑D.u⁻¹ : k) = (↑D.u)⁻¹ := Units.val_inv_eq_inv_val _
  rw [Affine.nonsingular_iff, Affine.nonsingular_iff, Affine.equation_iff, Affine.equation_iff]
  change ((y ^ 2 + (D • J).a₁ * x * y + (D • J).a₃ * y =
      x ^ 3 + (D • J).a₂ * x ^ 2 + (D • J).a₄ * x + (D • J).a₆) ∧
    ((D • J).a₁ * y ≠ 3 * x ^ 2 + 2 * (D • J).a₂ * x + (D • J).a₄ ∨
      y ≠ -y - (D • J).a₁ * x - (D • J).a₃)) ↔ _
  rw [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, hv]
  set u : k := ↑D.u
  set X : k := u ^ 2 * x + D.r with hX
  set Y : k := u ^ 3 * y + u ^ 2 * D.s * x + D.t with hY
  set e' : k := (y ^ 2 + u⁻¹ * (J.a₁ + 2 * D.s) * x * y +
      u⁻¹ ^ 3 * (J.a₃ + D.r * J.a₁ + 2 * D.t) * y) -
    (x ^ 3 + u⁻¹ ^ 2 * (J.a₂ - D.s * J.a₁ + 3 * D.r - D.s ^ 2) * x ^ 2 +
      u⁻¹ ^ 4 * (J.a₄ - D.s * J.a₃ + 2 * D.r * J.a₂ - (D.t + D.r * D.s) * J.a₁ +
        3 * D.r ^ 2 - 2 * D.s * D.t) * x +
      u⁻¹ ^ 6 * (J.a₆ + D.r * J.a₄ + D.r ^ 2 * J.a₂ + D.r ^ 3 - D.t * J.a₃ - D.t ^ 2 -
        D.r * D.t * J.a₁)) with he'
  set e : k := (Y ^ 2 + J.a₁ * X * Y + J.a₃ * Y) - (X ^ 3 + J.a₂ * X ^ 2 + J.a₄ * X + J.a₆)
    with he
  set fx' : k := u⁻¹ * (J.a₁ + 2 * D.s) * y -
    (3 * x ^ 2 + 2 * (u⁻¹ ^ 2 * (J.a₂ - D.s * J.a₁ + 3 * D.r - D.s ^ 2)) * x +
      u⁻¹ ^ 4 * (J.a₄ - D.s * J.a₃ + 2 * D.r * J.a₂ - (D.t + D.r * D.s) * J.a₁ +
        3 * D.r ^ 2 - 2 * D.s * D.t)) with hfx'
  set fy' : k := y - (-y - u⁻¹ * (J.a₁ + 2 * D.s) * x - u⁻¹ ^ 3 * (J.a₃ + D.r * J.a₁ +
    2 * D.t)) with hfy'
  set fx : k := J.a₁ * Y - (3 * X ^ 2 + 2 * J.a₂ * X + J.a₄) with hfx
  set fy : k := Y - (-Y - J.a₁ * X - J.a₃) with hfy
  have hE : e = u ^ 6 * e' := by
    rw [he, he', hX, hY]
    field_simp
    ring
  have hFY : fy = u ^ 3 * fy' := by
    rw [hfy, hfy', hX, hY]
    field_simp
    ring
  have hFX : fx + D.s * fy = u ^ 4 * fx' := by
    rw [hfx, hfy, hfx', hX, hY]
    field_simp
    ring
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero _ hu
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero _ hu
  rw [← sub_eq_zero, ← he', ← sub_eq_zero (a := Y ^ 2 + J.a₁ * X * Y + J.a₃ * Y), ← he,
    ← sub_ne_zero, ← hfx', ← sub_ne_zero (a := y), ← hfy', ← sub_ne_zero (a := J.a₁ * Y),
    ← hfx, ← sub_ne_zero (a := Y), ← hfy, hE, mul_eq_zero, or_iff_right hu6]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    by_cases hfy0 : fy = 0
    · left
      intro hfx0
      rcases h1 with h | h
      · apply h
        have := hFX
        rw [hfx0, hfy0, mul_zero, add_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hu4
      · apply h
        rw [hfy0] at hFY
        exact (mul_eq_zero.mp hFY.symm).resolve_left hu3
    · exact Or.inr hfy0
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    by_cases hfy0 : fy = 0
    · left
      intro hfx0
      rcases h1 with h | h
      · apply h
        have := hFX
        rw [hfx0, hfy0, mul_zero, add_zero, mul_zero] at this
        exact this
      · exact h hfy0
    · right
      intro hfy0'
      apply hfy0
      rw [hFY, hfy0', mul_zero]

/-- A change of variables over a field preserves the number of points. No hypothesis. -/
theorem card_point_smul {k : Type*} [Field k] (J : WeierstrassCurve k) (D : VariableChange k) :
    Nat.card (D • J).toAffine.Point = Nat.card J.toAffine.Point := by
  have hu : (↑D.u : k) ≠ 0 := D.u.ne_zero
  let e : k × k ≃ k × k :=
    { toFun := fun xy => (↑D.u ^ 2 * xy.1 + D.r, ↑D.u ^ 3 * xy.2 + ↑D.u ^ 2 * D.s * xy.1 + D.t)
      invFun := fun XY => ((XY.1 - D.r) / ↑D.u ^ 2,
        (XY.2 - D.t - D.s * (XY.1 - D.r)) / ↑D.u ^ 3)
      left_inv := fun xy => by
        ext
        · simp only
          field_simp
          ring
        · simp only
          field_simp
          ring
      right_inv := fun XY => by
        ext
        · simp only
          field_simp
          ring
        · simp only
          field_simp
          ring }
  exact Nat.card_congr ((Affine.nonsingularPointEquiv _).trans
    ((Equiv.optionCongr (e.subtypeEquiv fun xy => nonsingular_smul_iff J D xy.1 xy.2)).trans
      (Affine.nonsingularPointEquiv _).symm))

/-- A ring isomorphism of fields preserves the number of points. No hypothesis. -/
theorem card_point_map_ringEquiv {k k' : Type*} [Field k] [Field k'] (J : WeierstrassCurve k)
    (σ : k ≃+* k') :
    Nat.card (J.map (σ : k →+* k')).toAffine.Point = Nat.card J.toAffine.Point := by
  let e : k × k ≃ k' × k' := σ.toEquiv.prodCongr σ.toEquiv
  refine (Nat.card_congr ((Affine.nonsingularPointEquiv _).trans
    ((Equiv.optionCongr (e.subtypeEquiv fun xy => ?_)).trans
      (Affine.nonsingularPointEquiv _).symm))).symm
  exact (Affine.map_nonsingular J.toAffine σ.injective xy.1 xy.2).symm

/-- The reduction of the chosen minimal model has as many points as the reduction of the integral
model of a minimal `W`. Hypotheses: `W` minimal, `Δ(W) ≠ 0`. -/
theorem card_reduction_minimal {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    [W.IsMinimal R] (hΔ : W.Δ ≠ 0) :
    Nat.card ((W.minimal R).reduction R).toAffine.Point =
      Nat.card ((W.integralModel R).map (IsLocalRing.residue R)).toAffine.Point := by
  set C := (W.exists_isMinimal R).choose
  have hC : (C • W).IsMinimal R := (W.exists_isMinimal R).choose_spec
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑C.u : K) = 1 := by
    have h := val_u_inv_eq_one (R := R) W C hΔ
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at h
    exact h
  obtain ⟨u', hu'⟩ := exists_unit_of_val_eq_one hu
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral (W := W) (W' := C • W) rfl hu'
  change Nat.card (((C • W).integralModel R).map (IsLocalRing.residue R)).toAffine.Point = _
  rw [integralModel_smul W C CR hCR, ← map_variableChange, card_point_smul]

/-- **G1**, `G1LocalGood` in the package interface (identical statement text): for `E/ℚ` with
integral coefficients `a₁, …, a₆` and good reduction at `p` over `ℤ_[p]`,
`E.LFunction p = p + 1 - #Ẽ_p(𝔽_p)`, where `Ẽ_p` is the curve over `ZMod p` with coefficients
`aᵢ mod p`. Hypotheses: as in the statement. -/
theorem g1LocalGood_holds :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (a₁ a₂ a₃ a₄ a₆ : ℤ),
    E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆ →
    ∀ (p : ℕ) [Fact p.Prime], (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] →
      E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod p)).toAffine.Point : ℤ) := by
  intro E _ a₁ a₂ a₃ a₄ a₆ hE p hp hgood
  have hp' : p.Prime := hp.out
  set EZ : WeierstrassCurve ℤ := ⟨a₁, a₂, a₃, a₄, a₆⟩ with hEZdef
  have hEZ : E = EZ.map (Int.castRingHom ℚ) := by
    obtain ⟨h1, h2, h3, h4, h6⟩ := hE
    ext <;> simp [EZ, h1, h2, h3, h4, h6]
  -- `p ∤ Δ(E_ℤ)`, from good reduction over `ℤ_[p]`
  have hΔp : ¬ (p : ℤ) ∣ EZ.Δ := by
    intro hdvd
    have h1 := hgood.goodReduction
    rw [baseChange_Δ_of_eq_map (R := ℤ_[p]) hEZ] at h1
    have h2 := (val_intCast_lt_one_iff (K := ℚ_[p]) (padicInt_intLiesOver p) EZ.Δ).mpr hdvd
    rw [h1] at h2
    exact lt_irrefl _ h2
  -- good reduction at the place over `p`
  set v := placeOf p hp'
  have hR : IntLiesOver (v.adicCompletionIntegers ℚ) p := by
    have h := adicCompletionIntegers_intLiesOver v
    rwa [placePrime_placeOf] at h
  have := isIntegral_of_eq_map (R := v.adicCompletionIntegers ℚ) (K := v.adicCompletion ℚ) hEZ
  have hΔv : valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (E.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    rw [baseChange_Δ_of_eq_map (R := v.adicCompletionIntegers ℚ) hEZ]
    exact le_antisymm (valuation_le_one _ _)
      (not_lt.mp fun h => hΔp ((val_intCast_lt_one_iff hR _).mp h))
  have hmin := isMinimal_of_val_Δ_eq_one (R := v.adicCompletionIntegers ℚ) _ hΔv
  have hgv : (E.baseChange (v.adicCompletion ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) :=
    { toIsMinimal := hmin, goodReduction := hΔv }
  have hΔne : (E.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := fun h => by
    rw [h, map_zero] at hΔv
    exact zero_ne_one hΔv
  -- the coefficient
  have h := LFunction_apply_prime_pow E hp' 1
  rw [pow_one] at h
  rw [h, coeff_one_localPowerSeries, localPolynomial_of_hasGoodReduction _ hgv,
    card_residueField_adicCompletionIntegers, placePrime_placeOf,
    card_reduction_minimal _ hΔne, integralModel_of_eq_map hEZ, map_map]
  -- the residue field is `ZMod p`
  have : Fact (placePrime v).Prime := ⟨placePrime_prime v⟩
  set σ : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    ((IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
        (PadicInt.residueField (p := placePrime v))).trans
          (ZMod.ringEquivCongr (placePrime_placeOf p hp'))
  have hred : (EZ.map ((IsLocalRing.residue (v.adicCompletionIntegers ℚ)).comp
      (Int.castRingHom _))).map (σ : _ →+* ZMod p) = ⟨a₁, a₂, a₃, a₄, a₆⟩ := by
    have hφ : ((σ : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) →+* ZMod p).comp
        ((IsLocalRing.residue (v.adicCompletionIntegers ℚ)).comp (Int.castRingHom _))) =
        Int.castRingHom (ZMod p) := RingHom.ext_int _ _
    rw [map_map, hφ]
    ext <;> simp [EZ]
  rw [← card_point_map_ringEquiv _ σ, hred]
  simp [Polynomial.coeff_one]

/-! ### The concrete case `l = 11` -/

/-- (k) `l = 11` satisfies the hypotheses `0 < l`, `Squarefree l`, `l % 12 = 11`. -/
theorem eleven_hyps : 0 < (11 : ℕ) ∧ Squarefree (11 : ℕ) ∧ (11 : ℕ) % 12 = 11 :=
  ⟨by norm_num, (Nat.prime_iff.mp (by norm_num)).squarefree, by norm_num⟩

/-! ### The bundle -/

/-- **The package statement `CurveLFacts`**, with identical statement text: for `l > 0`
squarefree with `l ≡ 11 (mod 12)`, `Δ`, `c₄`, `IsUnit Δ`, and for every instance of
`IsElliptic`: `j`, integral coefficients, minimality at every prime, good reduction at `q ∤ 6l`,
multiplicative and split multiplicative reduction at `3`, `a₃ = 1`, neither good nor
multiplicative reduction at `q = 2` and `q ∣ l` with `a_q = 0` there, and `0 ≤ v_q(j)` for
`q ≠ 3`. Hypotheses: `0 < l`, `Squarefree l`, `l % 12 = 11`, as in the statement. -/
theorem curve_facts :
  ∀ l : ℕ, 0 < l → Squarefree l → l % 12 = 11 →
    (curve (l : ℚ)).Δ = 2 ^ 8 * 3 ^ 2 * (l : ℚ) ^ 6 ∧
    (curve (l : ℚ)).c₄ = 2 ^ 4 * 13 * (l : ℚ) ^ 2 ∧
    IsUnit (curve (l : ℚ)).Δ ∧
    ∀ [(curve (l : ℚ)).IsElliptic],
      (curve (l : ℚ)).j = 2 ^ 4 * 13 ^ 3 / 3 ^ 2 ∧
      (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, (curve (l : ℚ)).a₁ = a₁ ∧ (curve (l : ℚ)).a₂ = a₂ ∧
        (curve (l : ℚ)).a₃ = a₃ ∧ (curve (l : ℚ)).a₄ = a₄ ∧ (curve (l : ℚ)).a₆ = a₆) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), ((curve (l : ℚ)).baseChange ℚ_[q]).IsMinimal ℤ_[q]) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), ¬ q ∣ 6 * l →
        ((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      (∀ _ : Fact (Nat.Prime 3),
        ((curve (l : ℚ)).baseChange ℚ_[3]).HasMultiplicativeReduction ℤ_[3]) ∧
      (∀ _ : Fact (Nat.Prime 3),
        ((curve (l : ℚ)).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3]) ∧
      (curve (l : ℚ)).LFunction 3 = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), (q = 2 ∨ q ∣ l) →
        ¬ (((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] ∨
          ((curve (l : ℚ)).baseChange ℚ_[q]).HasMultiplicativeReduction ℤ_[q])) ∧
      (∀ q : ℕ, q.Prime → (q = 2 ∨ q ∣ l) → (curve (l : ℚ)).LFunction q = 0) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), q ≠ 3 → 0 ≤ padicValRat q (curve (l : ℚ)).j) := by
  intro l hl hsf hmod
  have h2 : ¬ 2 ∣ l := by omega
  have h3 : ¬ 3 ∣ l := by omega
  have hl3 : l % 3 = 2 := by omega
  refine ⟨curve_Δ_eq l, curve_c₄_eq l, curve_isUnit_Δ hl, ?_⟩
  intro _
  exact ⟨curve_j_eq l, curve_integral l, curve_isMinimal hsf h2 h3, curve_hasGoodReduction l,
    curve_hasMultiplicativeReduction_three h3, curve_hasSplitMultiplicativeReduction_three hl3,
    curve_LFunction_three hl hsf hmod, curve_not_semistable l, curve_LFunction_eq_zero hl hsf hmod,
    curve_padicValRat_j_nonneg l⟩

/-- (k) The bundle at `l = 11`: the instance of `curve_facts` there, written out. No
hypothesis. -/
theorem curve_eleven :
    (curve ((11 : ℕ) : ℚ)).Δ = 2 ^ 8 * 3 ^ 2 * ((11 : ℕ) : ℚ) ^ 6 ∧
    (curve ((11 : ℕ) : ℚ)).c₄ = 2 ^ 4 * 13 * ((11 : ℕ) : ℚ) ^ 2 ∧
    IsUnit (curve ((11 : ℕ) : ℚ)).Δ ∧
    ∀ [(curve ((11 : ℕ) : ℚ)).IsElliptic],
      (curve ((11 : ℕ) : ℚ)).j = 2 ^ 4 * 13 ^ 3 / 3 ^ 2 ∧
      (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, (curve ((11 : ℕ) : ℚ)).a₁ = a₁ ∧
        (curve ((11 : ℕ) : ℚ)).a₂ = a₂ ∧ (curve ((11 : ℕ) : ℚ)).a₃ = a₃ ∧
        (curve ((11 : ℕ) : ℚ)).a₄ = a₄ ∧ (curve ((11 : ℕ) : ℚ)).a₆ = a₆) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[q]).IsMinimal ℤ_[q]) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), ¬ q ∣ 6 * 11 →
        ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      (∀ _ : Fact (Nat.Prime 3),
        ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[3]).HasMultiplicativeReduction ℤ_[3]) ∧
      (∀ _ : Fact (Nat.Prime 3),
        ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3]) ∧
      (curve ((11 : ℕ) : ℚ)).LFunction 3 = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), (q = 2 ∨ q ∣ 11) →
        ¬ (((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] ∨
          ((curve ((11 : ℕ) : ℚ)).baseChange ℚ_[q]).HasMultiplicativeReduction ℤ_[q])) ∧
      (∀ q : ℕ, q.Prime → (q = 2 ∨ q ∣ 11) → (curve ((11 : ℕ) : ℚ)).LFunction q = 0) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), q ≠ 3 → 0 ≤ padicValRat q (curve ((11 : ℕ) : ℚ)).j) :=
  curve_facts 11 eleven_hyps.1 eleven_hyps.2.1 eleven_hyps.2.2

end ZInQ.Manuscript.PoleS12.HRankV1
