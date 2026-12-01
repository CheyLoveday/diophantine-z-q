import ZInQKernel.RouteK.Rank.LFunctionCd

/-!
# The Hecke relation of the Dirichlet coefficients of `L(E, s)` at a good prime

For a Weierstrass curve `E` over `ℚ` and a prime `q` at which `E` has good reduction, the
Dirichlet coefficients `a_n` of Mathlib's `E.LFunction` satisfy, for every `m > 0`,

`a (q m) + [q ∣ m] q a (m / q) = a q * a m`.

At a prime power `q ^ k`, the coefficient is the coefficient of `T ^ k` in the inverse of the local
polynomial `1 − a_q T + q T ^ 2`, which gives the recursion `a (q ^ (k + 2)) = a q a (q ^ (k + 1)) −
q a (q ^ k)`; the general case follows by multiplicativity.

## Main results

* `LFunction_apply_natGenerator_pow`: `a (p ^ k)` is the `k`-th coefficient of the inverse of the
  local polynomial at the place `v` with `p = natGenerator v`.
* `LFunction_prime_pow_succ_succ_of_hasGoodReduction`: the prime-power recursion at a good place.
* `LFunction_hecke_of_hasGoodReduction`: the Hecke relation, with good reduction at the place.
* `LFunction_hecke_of_not_dvd_Δ`: the Hecke relation for `E = W₀ ⁄ ℚ` with `W₀` over `ℤ` and
  `q ∤ Δ(W₀)`.
-/

namespace ZInQ.Manuscript.RC.Ms2ThetaRows

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum ArithmeticFunction
  Rat.HeightOneSpectrum ZInQ.Literature

/-- The Dirichlet coefficient of `L(W, s)` at `p ^ k`, `p = natGenerator v`, is the `k`-th
coefficient of the inverse of the local polynomial of `W` at `v`. -/
theorem LFunction_apply_natGenerator_pow (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (k : ℕ) :
    W.LFunction (natGenerator v ^ k) =
      PowerSeries.coeff k (PowerSeries.invOfUnit
        ((W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) :
          PowerSeries ℤ) 1) := by
  classical
  have hp := prime_natGenerator v
  set q := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) with hq_def
  set F := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    (W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ) with hF_def
  have hF : ∀ w, PowerSeries.constantCoeff (F w) = 1 := fun w => by
    simp [F, localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  have hf1 : ∀ w, ofPowerSeries (q w) (F w) 1 = 1 := fun w => by
    rw [ofPowerSeries_apply_one, hF]
  have hvan : ∀ w, w ≠ v → ∀ m, m ∣ natGenerator v ^ k → m ≠ 1 →
      ofPowerSeries (q w) (F w) m = 0 := by
    intro w hw m hm hm1
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hm
    have hqw : q w = natGenerator w := natCard_residueField w
    rw [hqw, ofPowerSeries_apply (prime_natGenerator w).one_lt, Function.extend_apply']
    · rfl
    rintro ⟨l, hl⟩
    rcases j with _ | j
    · exact hm1 (pow_zero _)
    rcases l with _ | l
    · exact (Nat.one_lt_pow (Nat.succ_ne_zero j) hp.one_lt).ne (by simpa using hl)
    · have hdvd : natGenerator w ∣ natGenerator v ^ (j + 1) :=
        hl ▸ dvd_pow_self _ (Nat.succ_ne_zero l)
      exact hw (natGenerator_injective ((Nat.prime_dvd_prime_iff_eq (prime_natGenerator w) hp).mp
        ((prime_natGenerator w).dvd_of_dvd_pow hdvd)))
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp
    (tendsTo_eulerProduct_ofPowerSeries q F hF (natGenerator v ^ k))
  have key := hs0 (insert v s0) (Finset.subset_insert _ _)
  change eulerProduct (fun w => ofPowerSeries (q w) (F w)) (natGenerator v ^ k) = _
  have hrest := prod_vanish (fun w => ofPowerSeries (q w) (F w)) (natGenerator v ^ k)
    ((insert v s0).erase v) fun w hw => ⟨hf1 w, hvan w (Finset.ne_of_mem_erase hw)⟩
  rw [← key, ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v s0), mul_comm,
    mul_apply_of_vanish hrest.1 hrest.2]
  have hq : q v = natGenerator v := natCard_residueField v
  rw [hq, ofPowerSeries_apply_pow hp.one_lt]
  rfl

open Polynomial in
/-- The coefficients of `1 / (1 − a T + c T ^ 2)`: `b 0 = 1`, `b 1 = a`, and
`b (k + 2) = a b (k + 1) − c b k`. -/
theorem coeff_invOfUnit_quadratic (a c : ℤ) :
    PowerSeries.coeff 0 (PowerSeries.invOfUnit
        ((1 - C a * X + C c * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) = 1 ∧
      PowerSeries.coeff 1 (PowerSeries.invOfUnit
        ((1 - C a * X + C c * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) = a ∧
      ∀ k : ℕ, PowerSeries.coeff (k + 2) (PowerSeries.invOfUnit
          ((1 - C a * X + C c * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) =
        a * PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit
          ((1 - C a * X + C c * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) -
        c * PowerSeries.coeff k (PowerSeries.invOfUnit
          ((1 - C a * X + C c * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) := by
  set P : ℤ[X] := 1 - C a * X + C c * X ^ 2 with hP
  set b := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 with hb
  have hP' : (P : PowerSeries ℤ) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [hP, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  have h0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = ((1 : ℤˣ) : ℤ) := by
    rw [hP']; simp
  have hmul : (P : PowerSeries ℤ) * b = 1 := PowerSeries.mul_invOfUnit _ _ h0
  have hexp : (P : PowerSeries ℤ) * b =
      b - PowerSeries.C a * (PowerSeries.X * b) +
        PowerSeries.C c * (PowerSeries.X * (PowerSeries.X * b)) := by
    rw [hP']; ring
  rw [hexp] at hmul
  have hb0 : PowerSeries.coeff 0 b = 1 := by
    rw [hb, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
    simp
  refine ⟨hb0, ?_, fun k => ?_⟩
  · have h := congrArg (PowerSeries.coeff 1) hmul
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, hb0] at h
    simp at h
    linarith
  · have h := congrArg (PowerSeries.coeff (k + 2)) hmul
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one] at h
    simp at h
    linarith

/-- At a place of good reduction, the coefficient of `L(W, s)` at the prime `natGenerator v` is
the coefficient of `T` in `1 / (local polynomial)`, and the prime-power coefficients satisfy the
recursion `a (p ^ (k + 2)) = a p a (p ^ (k + 1)) − p a (p ^ k)`. -/
theorem LFunction_prime_pow_succ_succ_of_hasGoodReduction (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    [HasGoodReduction (v.adicCompletionIntegers ℚ) (W.baseChange (v.adicCompletion ℚ))]
    (k : ℕ) :
    W.LFunction (natGenerator v ^ (k + 2)) =
      W.LFunction (natGenerator v) * W.LFunction (natGenerator v ^ (k + 1)) -
        (natGenerator v : ℤ) * W.LFunction (natGenerator v ^ k) := by
  have hloc := localPolynomial_of_hasGoodReduction (R := v.adicCompletionIntegers ℚ)
    (W.baseChange (v.adicCompletion ℚ))
  rw [natCard_residueField] at hloc
  have h1 := LFunction_apply_natGenerator_pow W v 1
  rw [pow_one] at h1
  rw [LFunction_apply_natGenerator_pow, LFunction_apply_natGenerator_pow,
    LFunction_apply_natGenerator_pow, h1, hloc]
  obtain ⟨-, hb1, hrec⟩ := coeff_invOfUnit_quadratic
    ((natGenerator v : ℤ) + 1 - Nat.card ((W.baseChange (v.adicCompletion ℚ)).reduction
      (v.adicCompletionIntegers ℚ)).toAffine.Point) (natGenerator v : ℤ)
  rw [hrec k, hb1]

/-- **The Hecke relation of the coefficients of `L(W, s)`** at a place `v` of good reduction,
`q = natGenerator v`: for every `m > 0`,
`a (q m) + [q ∣ m] q a (m / q) = a q * a m`. -/
theorem LFunction_hecke_of_hasGoodReduction (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    [HasGoodReduction (v.adicCompletionIntegers ℚ) (W.baseChange (v.adicCompletion ℚ))]
    {q : ℕ} (hv : natGenerator v = q) (m : ℕ) (hm : 0 < m) :
    W.LFunction (q * m) + (if q ∣ m then (q : ℤ) * W.LFunction (m / q) else 0) =
      W.LFunction q * W.LFunction m := by
  subst hv
  set p := natGenerator v with hp_def
  have hp : p.Prime := prime_natGenerator v
  have hmult := isMultiplicative_LFunction W
  have hrec := LFunction_prime_pow_succ_succ_of_hasGoodReduction W v
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
  have hcop : ∀ j, Nat.Coprime (p ^ j) m' := fun j =>
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hm')
  have hsplit : ∀ j, W.LFunction (p ^ j * m') = W.LFunction (p ^ j) * W.LFunction m' := fun j =>
    hmult.map_mul_of_coprime (hcop j)
  rw [← mul_assoc, ← pow_succ', hsplit, hsplit]
  rcases k with _ | j
  · have hnd : ¬ p ∣ p ^ 0 * m' := by simpa using hm'
    rw [ite_eq_right hnd, pow_zero, pow_one, hmult.map_one]
    ring
  · have hd : p ∣ p ^ (j + 1) * m' := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero j)) _
    have hdiv : p ^ (j + 1) * m' / p = p ^ j * m' := by
      rw [pow_succ, mul_assoc, mul_comm p, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
    rw [ite_eq_left hd, hdiv, hsplit, hrec j]
    ring

/-- Good reduction at `v` of `W₀ ⁄ ℚ` for an integral model `W₀` over `ℤ` whose discriminant is
prime to `natGenerator v`. -/
theorem hasGoodReduction_of_not_dvd_Δ (W₀ : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hΔ : ¬ (natGenerator v : ℤ) ∣ W₀.Δ) :
    HasGoodReduction (v.adicCompletionIntegers ℚ)
      ((W₀.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := by
  set W₁ : WeierstrassCurve (v.adicCompletionIntegers ℚ) :=
    W₀.map (Int.castRingHom (v.adicCompletionIntegers ℚ)) with hW₁
  have hbc : W₁.baseChange (v.adicCompletion ℚ) =
      (W₀.baseChange ℚ).baseChange (v.adicCompletion ℚ) := by
    simp only [hW₁, baseChange, map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hΔ₁ : W₁.Δ = ((W₀.Δ : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [hW₁, map_Δ]; rfl
  have hm : W₁.Δ ∉ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) := by
    rw [hΔ₁]
    intro h
    have := (intCast_mem_maximalIdeal_pow_iff v W₀.Δ 1).mp (by simpa using h)
    exact hΔ (by simpa using this)
  have hmin : IsMinimal (v.adicCompletionIntegers ℚ) (W₁.baseChange (v.adicCompletion ℚ)) := by
    apply isMinimal_baseChange_of_notMem
    exact fun h => hm (Ideal.pow_le_self (by norm_num) h)
  rw [← hbc]
  refine (hasGoodReduction_iff _ _).mpr ⟨hmin, ?_⟩
  rw [baseChange, map_Δ]
  rw [valuation_of_algebraMap, intValuation_eq_one_iff]
  exact hm

/-- **The Hecke relation of the coefficients of `L(E, s)`** for `E = W₀ ⁄ ℚ`, `W₀` a Weierstrass
curve over `ℤ`, at a prime `q ∤ Δ(W₀)`: for every `m > 0`,
`a (q m) + [q ∣ m] q a (m / q) = a q * a m`. -/
theorem LFunction_hecke_of_not_dvd_Δ (W₀ : WeierstrassCurve ℤ) {q : ℕ} (hq : q.Prime)
    (hΔ : ¬ (q : ℤ) ∣ W₀.Δ) (m : ℕ) (hm : 0 < m) :
    (W₀.baseChange ℚ).LFunction (q * m) +
        (if q ∣ m then (q : ℤ) * (W₀.baseChange ℚ).LFunction (m / q) else 0) =
      (W₀.baseChange ℚ).LFunction q * (W₀.baseChange ℚ).LFunction m := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, hv⟩ := exists_natGenerator_eq q
  have : HasGoodReduction (v.adicCompletionIntegers ℚ)
      ((W₀.baseChange ℚ).baseChange (v.adicCompletion ℚ)) :=
    hasGoodReduction_of_not_dvd_Δ W₀ v (hv ▸ hΔ)
  exact LFunction_hecke_of_hasGoodReduction (W₀.baseChange ℚ) v hv m hm

end ZInQ.Manuscript.RC.Ms2ThetaRows
