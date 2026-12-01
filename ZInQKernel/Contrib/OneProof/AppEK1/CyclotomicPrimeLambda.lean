import Mathlib

/-!
# The cyclotomic height-one primes `𝔭ₙ = (Φ_{2ⁿ}(1+t))` of `Λ = ℤ₂[[t]]`

Algebra for the reciprocity leaf (R1): Kato, Astérisque 295 (2004), proof of Prop. 13.7, p. 227,
argues with the images of the Iwasawa class modulo the height-one primes `𝔭` of `Λ` cut out by
finite-order characters of the cyclotomic tower. For the real tower `Λ = ℤ₂[[t]]`
(`t = [γ₀] - 1`) the prime attached to a character of exact order `2ⁿ` is
`𝔭ₙ = (Φ_{2ⁿ}(1+t))`, whatever the character of that order.

* `cycPoly n = Φ_{2ⁿ}(X+1) ∈ ℤ₂[X]`, `cycGen n` its image in `Λ`, `cycPrime n = (cycGen n)`;
  `cycGen_eq_eval₂` gives the generator in the form `Φ_{2ⁿ}(1+t)`.
* `cycPoly_isDistinguished`: `Φ_{2ⁿ}(X+1)` is monic with all lower coefficients in `2ℤ₂`; it is
  Eisenstein for `n ≥ 1` (`cycPoly_isEisensteinAt`) and prime in `ℤ₂[X]` (`prime_cycPoly`).
* `cycQuotEquiv`: Weierstrass division gives `ℤ₂[X]/(Φ_{2ⁿ}(X+1)) ≅ Λ/𝔭ₙ`; hence `Λ/𝔭ₙ` is a
  domain (`cycPrime_isPrime`), free of finite rank `φ(2ⁿ)` over `ℤ₂` (`finrank_cycQuot`).
* `exists_mul_sub_two_pow_mem`: an element `f ∉ 𝔭ₙ` is invertible modulo `𝔭ₙ` up to a power
  of `2` (the quotient is a domain integral over `ℤ₂`).
* `finite_setOf_mem_cycPrime`: a nonzero `f` lies in only finitely many `𝔭ₙ` (the degree bound:
  modulo the maximal ideal of `ℤ₂`, `Φ_{2ⁿ}(1+t) ≡ t^{φ(2ⁿ)}`, so `φ(2ⁿ)` is at most the order of
  the reduction of `2^{-μ} f`).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open Polynomial

/-! ### The polynomial `Φ_{2ⁿ}(X+1)` -/

/-- `Φ_{2ⁿ}(X+1) ∈ ℤ₂[X]`. -/
def cycPoly (n : ℕ) : ℤ_[2][X] := (cyclotomic (2 ^ n) ℤ_[2]).comp (X + 1)

/-- The generator `Φ_{2ⁿ}(1+t)` of the cyclotomic prime, as an element of `ℤ₂[[t]]`. -/
def cycGen (n : ℕ) : PowerSeries ℤ_[2] := ((cycPoly n : ℤ_[2][X]) : PowerSeries ℤ_[2])

/-- **The cyclotomic height-one prime** `𝔭ₙ = (Φ_{2ⁿ}(1+t))` of `Λ = ℤ₂[[t]]`. -/
def cycPrime (n : ℕ) : Ideal (PowerSeries ℤ_[2]) := Ideal.span {cycGen n}

theorem cycGen_mem_cycPrime (n : ℕ) : cycGen n ∈ cycPrime n := Ideal.mem_span_singleton_self _

/-- The generator in the form `Φ_{2ⁿ}(1+t)`. -/
theorem cycGen_eq_eval₂ (n : ℕ) :
    cycGen n = (cyclotomic (2 ^ n) ℤ_[2]).eval₂ PowerSeries.C (1 + PowerSeries.X) := by
  have h : ∀ p : ℤ_[2][X], ((p.comp (X + 1) : ℤ_[2][X]) : PowerSeries ℤ_[2]) =
      p.eval₂ PowerSeries.C (1 + PowerSeries.X) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_comp, Polynomial.coe_add, hp, hq, eval₂_add]
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
        Polynomial.coe_one, eval₂_mul, eval₂_C, eval₂_X_pow, add_comm]
  exact h _

theorem X_add_one_eq (R : Type*) [CommRing R] : (X + 1 : R[X]) = X + C 1 := by simp

theorem cycPoly_monic (n : ℕ) : (cycPoly n).Monic := by
  rw [cycPoly, X_add_one_eq]
  exact (cyclotomic.monic _ _).comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; exact one_ne_zero)

theorem natDegree_cycPoly (n : ℕ) : (cycPoly n).natDegree = Nat.totient (2 ^ n) := by
  rw [cycPoly, natDegree_comp, X_add_one_eq, natDegree_X_add_C, mul_one, natDegree_cyclotomic]

theorem cycPoly_eq_map (n : ℕ) :
    cycPoly n = ((cyclotomic (2 ^ n) ℤ).comp (X + 1)).map (Int.castRingHom ℤ_[2]) := by
  rw [cycPoly, Polynomial.map_comp, map_cyclotomic, Polynomial.map_add, map_X, Polynomial.map_one]

theorem cycPoly_zero : cycPoly 0 = X := by
  rw [cycPoly, pow_zero, cyclotomic_one, sub_comp, X_comp, one_comp, add_sub_cancel_right]

theorem two_mem_maximalIdeal : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span (by simp)

theorem two_not_isUnit : ¬ IsUnit (2 : ℤ_[2]) :=
  (IsLocalRing.mem_maximalIdeal _).mp two_mem_maximalIdeal

/-- `Φ_{2^{k+1}}(X+1)` is Eisenstein at the maximal ideal of `ℤ₂`. -/
theorem cycPoly_isEisensteinAt (k : ℕ) :
    (cycPoly (k + 1)).IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[2]) := by
  have h := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt 2 k
  refine ⟨?_, ?_, ?_⟩
  · rw [(cycPoly_monic _).leadingCoeff]
    exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  · intro i hi
    have hi' : i < ((cyclotomic (2 ^ (k + 1)) ℤ).comp (X + 1)).natDegree := by
      rw [natDegree_comp, X_add_one_eq, natDegree_X_add_C, mul_one, natDegree_cyclotomic]
      rwa [natDegree_cycPoly] at hi
    have hm := h.mem hi'
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    rw [cycPoly_eq_map, coeff_map, hc, map_mul]
    exact Ideal.mul_mem_right _ _ (by simpa using two_mem_maximalIdeal)
  · rw [coeff_zero_eq_eval_zero, cycPoly, eval_comp, eval_add, eval_X, eval_one, zero_add,
      eval_one_cyclotomic_prime_pow, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    apply two_not_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨c, ?_⟩
    have h2 : (2 : ℤ_[2]) * 1 = 2 * (2 * c) := by
      push_cast at hc
      linear_combination hc
    exact (mul_left_cancel₀ two_ne_zero h2).symm

/-- `Φ_{2ⁿ}(X+1)` is distinguished at the maximal ideal of `ℤ₂`. -/
theorem cycPoly_isDistinguished (n : ℕ) :
    (cycPoly n).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2]) := by
  rcases n with _ | k
  · refine ⟨⟨?_⟩, cycPoly_monic 0⟩
    intro i hi
    rw [cycPoly_zero, natDegree_X] at hi
    rw [cycPoly_zero, Nat.lt_one_iff.mp hi, coeff_X_zero]
    exact Ideal.zero_mem _
  · exact ⟨(cycPoly_isEisensteinAt k).isWeaklyEisensteinAt, cycPoly_monic _⟩

/-- `Φ_{2ⁿ}(X+1)` is prime in `ℤ₂[X]`. -/
theorem prime_cycPoly (n : ℕ) : Prime (cycPoly n) := by
  rcases n with _ | k
  · rw [cycPoly_zero]; exact prime_X
  · refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_
    refine (cycPoly_isEisensteinAt k).irreducible (IsLocalRing.maximalIdeal.isMaximal _).isPrime
      (cycPoly_monic _).isPrimitive ?_
    rw [natDegree_cycPoly]
    exact Nat.totient_pos.mpr (by positivity)

/-! ### The quotient `Λ/𝔭ₙ` -/

/-- **Weierstrass division by `Φ_{2ⁿ}(1+t)`**: `ℤ₂[X]/(Φ_{2ⁿ}(X+1)) ≅ Λ/𝔭ₙ` as `ℤ₂`-algebras. -/
def cycQuotEquiv (n : ℕ) : AdjoinRoot (cycPoly n) ≃ₐ[ℤ_[2]] PowerSeries ℤ_[2] ⧸ cycPrime n :=
  (cycPoly_isDistinguished n).algEquivQuotient

instance cycAdjoin_isDomain (n : ℕ) : IsDomain (AdjoinRoot (cycPoly n)) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime (prime_cycPoly n).ne_zero).mpr (prime_cycPoly n))

/-- `Λ/𝔭ₙ` is a domain. -/
instance cycQuot_isDomain (n : ℕ) : IsDomain (PowerSeries ℤ_[2] ⧸ cycPrime n) :=
  (cycQuotEquiv n).symm.toMulEquiv.isDomain

/-- `𝔭ₙ` is a prime ideal of `Λ`. -/
theorem cycPrime_isPrime (n : ℕ) : (cycPrime n).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp (cycQuot_isDomain n)

instance cycAdjoin_free (n : ℕ) : Module.Free ℤ_[2] (AdjoinRoot (cycPoly n)) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (cycPoly_monic n)).basis

instance cycAdjoin_finite (n : ℕ) : Module.Finite ℤ_[2] (AdjoinRoot (cycPoly n)) :=
  (AdjoinRoot.powerBasis' (cycPoly_monic n)).finite

/-- `Λ/𝔭ₙ` is a free `ℤ₂`-module. -/
instance cycQuot_free (n : ℕ) : Module.Free ℤ_[2] (PowerSeries ℤ_[2] ⧸ cycPrime n) :=
  Module.Free.of_equiv (cycQuotEquiv n).toLinearEquiv

/-- `Λ/𝔭ₙ` is a finite `ℤ₂`-module. -/
instance cycQuot_finite (n : ℕ) : Module.Finite ℤ_[2] (PowerSeries ℤ_[2] ⧸ cycPrime n) :=
  Module.Finite.equiv (cycQuotEquiv n).toLinearEquiv

/-- `Λ/𝔭ₙ` has `ℤ₂`-rank `φ(2ⁿ)`. -/
theorem finrank_cycQuot (n : ℕ) :
    Module.finrank ℤ_[2] (PowerSeries ℤ_[2] ⧸ cycPrime n) = Nat.totient (2 ^ n) := by
  rw [← (cycQuotEquiv n).toLinearEquiv.finrank_eq,
    (AdjoinRoot.powerBasis' (cycPoly_monic n)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_cycPoly]

/-- **Invertibility modulo `𝔭ₙ` up to a power of `2`**: if `f ∉ 𝔭ₙ` then `g f ≡ 2^k (mod 𝔭ₙ)`
for some `g ∈ Λ` and `k ∈ ℕ`. -/
theorem exists_mul_sub_two_pow_mem {n : ℕ} {f : PowerSeries ℤ_[2]} (hf : f ∉ cycPrime n) :
    ∃ (g : PowerSeries ℤ_[2]) (k : ℕ), g * f - 2 ^ k ∈ cycPrime n := by
  have hf' : Ideal.Quotient.mk (cycPrime n) f ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hint : IsIntegral ℤ_[2] (Ideal.Quotient.mk (cycPrime n) f) :=
    Algebra.IsIntegral.isIntegral _
  have hne := Ideal.under_ne_bot_of_integral_mem hf' (Ideal.mem_span_singleton_self _) hint
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Ideal.under, Ideal.mem_comap, Ideal.mem_span_singleton'] at hc
  obtain ⟨s, hs⟩ := hc
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨algebraMap ℤ_[2] (PowerSeries ℤ_[2]) (↑(PadicInt.unitCoeff hc0)⁻¹ : ℤ_[2]) * g,
    c.valuation, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, mul_assoc, hs,
    Ideal.Quotient.mk_algebraMap, ← map_mul, map_pow]
  have hcu := congrArg (fun y => (((PadicInt.unitCoeff hc0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * y)
    (PadicInt.unitCoeff_spec hc0)
  rw [hcu, ← mul_assoc, Units.inv_mul, one_mul, map_pow, map_natCast, map_ofNat, Nat.cast_ofNat,
    sub_self]

/-! ### A nonzero element lies in finitely many `𝔭ₙ` -/

instance twoPS_neZero : NeZero (2 : PowerSeries ℤ_[2]) :=
  ⟨fun h => by
    have := congrArg PowerSeries.constantCoeff h
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this⟩

/-- Reduction modulo the maximal ideal of `ℤ₂`, coefficientwise. -/
abbrev resPS : PowerSeries ℤ_[2] →+* PowerSeries (IsLocalRing.ResidueField ℤ_[2]) :=
  PowerSeries.map (IsLocalRing.residue ℤ_[2])

theorem resPS_cycGen (n : ℕ) :
    resPS (cycGen n) = PowerSeries.X ^ (Nat.totient (2 ^ n)) := by
  rw [cycGen, resPS, ← Polynomial.polynomial_map_coe]
  have h := (cycPoly_isDistinguished n).map_eq_X_pow
  rw [natDegree_cycPoly] at h
  have h' : (cycPoly n).map (IsLocalRing.residue ℤ_[2]) = X ^ (Nat.totient (2 ^ n)) := h
  rw [h', Polynomial.coe_pow, Polynomial.coe_X]

theorem resPS_cycGen_ne_zero (n : ℕ) : resPS (cycGen n) ≠ 0 := by
  rw [resPS_cycGen]
  exact pow_ne_zero _ PowerSeries.X_ne_zero

theorem resPS_two : resPS 2 = 0 := by
  rw [map_ofNat]
  change (2 : PowerSeries (IsLocalRing.ResidueField ℤ_[2])) = 0
  have : (2 : IsLocalRing.ResidueField ℤ_[2]) = 0 := by
    rw [← map_ofNat (IsLocalRing.residue ℤ_[2]) 2, IsLocalRing.residue_eq_zero_iff]
    exact two_mem_maximalIdeal
  rw [← map_ofNat (PowerSeries.C (R := IsLocalRing.ResidueField ℤ_[2])) 2, this, map_zero]

/-- `2 ∣ q` in `Λ` iff the reduction of `q` vanishes. -/
theorem two_dvd_iff_resPS_eq_zero (q : PowerSeries ℤ_[2]) :
    (2 : PowerSeries ℤ_[2]) ∣ q ↔ resPS q = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [map_mul, resPS_two, zero_mul]
  · intro h
    have hc : ∀ i, ∃ c : ℤ_[2], PowerSeries.coeff i q = 2 * c := fun i => by
      have := congrArg (PowerSeries.coeff i) h
      rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff,
        PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by rw [hc]; norm_num⟩
    refine ⟨PowerSeries.mk fun i => (hc i).choose, PowerSeries.ext fun i => ?_⟩
    rw [show (2 : PowerSeries ℤ_[2]) = PowerSeries.C (2 : ℤ_[2]) from (map_ofNat _ 2).symm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (hc i).choose_spec

theorem two_pow_dvd_of_dvd_cycGen_mul (n : ℕ) :
    ∀ (j : ℕ) (k : PowerSeries ℤ_[2]), (2 : PowerSeries ℤ_[2]) ^ j ∣ cycGen n * k →
      (2 : PowerSeries ℤ_[2]) ^ j ∣ k := by
  intro j
  induction j with
  | zero => intro k _; exact one_dvd k
  | succ j ih =>
    intro k hk
    obtain ⟨k', rfl⟩ := ih k (dvd_trans (pow_dvd_pow 2 (Nat.le_succ j)) hk)
    have h2 : (2 : PowerSeries ℤ_[2]) ∣ cycGen n * k' := by
      rw [pow_succ, mul_left_comm] at hk
      exact (mul_dvd_mul_iff_left (pow_ne_zero j two_ne_zero)).mp hk
    rw [two_dvd_iff_resPS_eq_zero, map_mul] at h2
    have hk' := (mul_eq_zero.mp h2).resolve_left (resPS_cycGen_ne_zero n)
    rw [← two_dvd_iff_resPS_eq_zero] at hk'
    rw [pow_succ]
    exact mul_dvd_mul_left _ hk'

theorem exists_two_pow_mul_not_dvd {f : PowerSeries ℤ_[2]} (hf : f ≠ 0) :
    ∃ (μ : ℕ) (g : PowerSeries ℤ_[2]), f = 2 ^ μ * g ∧ ¬ (2 : PowerSeries ℤ_[2]) ∣ g := by
  classical
  have hex : ∃ j : ℕ, ¬ (2 : PowerSeries ℤ_[2]) ^ j ∣ f := by
    obtain ⟨i, hi⟩ : ∃ i, PowerSeries.coeff i f ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (PowerSeries.ext fun i => by rw [h i, map_zero])
    refine ⟨(PowerSeries.coeff i f).valuation + 1, fun ⟨r, hr⟩ => ?_⟩
    have hci := congrArg (PowerSeries.coeff i) hr
    rw [show (2 : PowerSeries ℤ_[2]) ^ ((PowerSeries.coeff i f).valuation + 1) =
        PowerSeries.C ((2 : ℤ_[2]) ^ ((PowerSeries.coeff i f).valuation + 1)) by
        rw [map_pow, map_ofNat], PowerSeries.coeff_C_mul] at hci
    have hcu := PadicInt.unitCoeff_spec hi
    push_cast at hcu
    apply two_not_isUnit
    have h2 : (2 : ℤ_[2]) ^ (PowerSeries.coeff i f).valuation *
        ((PadicInt.unitCoeff hi : ℤ_[2])) =
        (2 : ℤ_[2]) ^ (PowerSeries.coeff i f).valuation * (2 * PowerSeries.coeff i r) := by
      linear_combination hci - hcu
    have h3 := mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h2
    exact isUnit_of_mul_isUnit_left (h3 ▸ (PadicInt.unitCoeff hi).isUnit)
  let j₀ := Nat.find hex
  have hj₀ : ¬ (2 : PowerSeries ℤ_[2]) ^ j₀ ∣ f := Nat.find_spec hex
  have hj₀0 : j₀ ≠ 0 := fun h => hj₀ (by rw [h, pow_zero]; exact one_dvd f)
  obtain ⟨μ, hμ⟩ := Nat.exists_eq_succ_of_ne_zero hj₀0
  have hdvd : (2 : PowerSeries ℤ_[2]) ^ μ ∣ f := by
    by_contra h
    have := Nat.find_min' hex h
    omega
  obtain ⟨g, rfl⟩ := hdvd
  refine ⟨μ, g, rfl, fun h2 => hj₀ ?_⟩
  rw [hμ, pow_succ]
  exact mul_dvd_mul_left _ h2

theorem le_totient_two_pow (n : ℕ) : n ≤ Nat.totient (2 ^ n) := by
  rcases n with _ | n
  · exact Nat.zero_le _
  · rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos n), Nat.succ_sub_one,
      show (2 - 1 : ℕ) = 1 from rfl, mul_one]
    exact n.lt_two_pow_self

/-- **A nonzero `f ∈ Λ` lies in only finitely many `𝔭ₙ`** (degree bound: with `f = 2^μ g`,
`2 ∤ g`, `f ∈ 𝔭ₙ` forces `g ∈ 𝔭ₙ` and then `t^{φ(2ⁿ)}` divides the reduction of `g`). -/
theorem finite_setOf_mem_cycPrime {f : PowerSeries ℤ_[2]} (hf : f ≠ 0) :
    {n : ℕ | f ∈ cycPrime n}.Finite := by
  obtain ⟨μ, g, rfl, hg⟩ := exists_two_pow_mul_not_dvd hf
  have hres : resPS g ≠ 0 := fun h => hg ((two_dvd_iff_resPS_eq_zero g).mpr h)
  obtain ⟨m, hm⟩ : ∃ m, PowerSeries.coeff m (resPS g) ≠ 0 := by
    by_contra h
    push Not at h
    exact hres (PowerSeries.ext fun i => by rw [h i, map_zero])
  refine (Set.finite_Iic m).subset fun n hn => ?_
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hn
  rw [mul_comm] at hk
  obtain ⟨k', rfl⟩ := two_pow_dvd_of_dvd_cycGen_mul n μ k (hk ▸ dvd_mul_right _ _)
  have hgk : g = cycGen n * k' := by
    have : (2 : PowerSeries ℤ_[2]) ^ μ * g = 2 ^ μ * (cycGen n * k') := by rw [← hk]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) this
  have hX : PowerSeries.X ^ (Nat.totient (2 ^ n)) ∣ resPS g := by
    rw [hgk, map_mul, resPS_cycGen]
    exact dvd_mul_right _ _
  rw [PowerSeries.X_pow_dvd_iff] at hX
  have : Nat.totient (2 ^ n) ≤ m := by
    by_contra h
    exact hm (hX m (not_le.mp h))
  exact (le_totient_two_pow n).trans this

end ZInQ.Manuscript.AppEK1
