import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSBridge
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoPeriodUniform
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The Euler product of Kato's `L_S` for the coefficients of `L(E_ℓ, s)`

Kato (Astérisque 295, §6.2, p. 161) defines, for a finite set `S` of primes containing those of `m` and of the
level, and a character `χ` modulo `m`,
`L_S(f, χ, s) = Σ_{(n,S)=1} a_n χ(n) n^{−s} = ∏_{ℓ∉S} (1 − a_ℓ χ(ℓ) ℓ^{−s} + ε(ℓ) χ²(ℓ) ℓ^{k−1−2s})^{−1}`,
both converging absolutely for `Re s > (k + 1)/2`.

For the coefficients `a_n` of Mathlib's `L(E_ℓ, s)` (`ellAW ℓ`), this file PROVES the analytic half of that
definition at `k = 2`: on `Re s > 3/2` the series over `n` prime to `S` converges absolutely, and its sum is the
product over primes `ℓ ∉ S` of Kato's factors. The only input is the Hasse bound `a_p² ≤ 4p` at the primes of good
reduction of the integral model `ecurveZ ℓ`.

* At a prime `p ∤ Δ(ecurveZ ℓ)`, `(1 − a_p X + p X²) · Σ_k a_{p^k} X^k = 1` (`localPowerSeries_good`).
* The coefficients `u_k = a_{p^k}` satisfy `u_{k+2} = a_p u_{k+1} − p u_k`, and
  `u_{k+1}² − a_p u_{k+1} u_k + p u_k² = p^{k+1}`; with `a_p² ≤ 4p` this gives `|u_k| ≤ (k + 1) p^{k/2}`
  (`abs_le_of_rec`).
* By multiplicativity, `|a_n| ≤ d(n) √n` for `n` prime to the bad primes, and `Σ d(n) n^{−t}` converges for
  `t > 1` (`d = ζ * ζ`), so the twisted series converges absolutely on `Re s > 3/2`.
* Mathlib's Euler product for multiplicative functions, with the local factor computed from
  `(1 − a_p X + p X²) · Σ_k a_{p^k} X^k = 1` at `X = χ(p) p^{−s}`, gives the product over `ℓ ∉ S`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.KatoLS

open IsLocalRing WeierstrassCurve ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16KatoModular

/-! ### The local factor at a prime of good reduction -/

/-- The coefficients `a_{p^k}` of `L(E, s)` at the powers of `p`, as a power series. -/
def lps (E : WeierstrassCurve ℚ) (p : Nat.Primes) : PowerSeries ℤ :=
  PowerSeries.mk fun k => E.LFunction ((p : ℕ) ^ k)

theorem coeff_lps (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    PowerSeries.coeff k (lps E p) = E.LFunction ((p : ℕ) ^ k) := by
  rw [lps, PowerSeries.coeff_mk]

/-- **Mathlib's local factor at a prime of good reduction of an integral model** (PROVED). Let `Wz` be an integral
model isomorphic over `ℚ` to `E`, and `P` a prime with `P ∤ Δ(Wz)` (and `P ≠ 2` or `P ∣ c₄(Wz)`). Then
`(1 − a_P X + P X²) · Σ_k a_{P^k} X^k = 1`, where `a_n` are the coefficients of `L(E, s)`. -/
theorem localPowerSeries_good (E : WeierstrassCurve ℚ) (Wz : WeierstrassCurve ℤ) (φ : VariableChange ℚ)
    (hφ : φ • E = Wz.map (Int.castRingHom ℚ)) (P : Nat.Primes) (hΔ : ¬ ((P : ℕ) : ℤ) ∣ Wz.Δ)
    (h2 : (P : ℕ) ≠ 2 ∨ ((P : ℕ) : ℤ) ∣ Wz.c₄) :
    ((1 - Polynomial.C (E.LFunction (P : ℕ)) * Polynomial.X +
        Polynomial.C ((P : ℕ) : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) * lps E P = 1 := by
  classical
  let _ : Algebra ℚ ((vAt P).adicCompletion ℚ) :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ (vAt P)
  have hlps : lps E P = (E.baseChange ((vAt P).adicCompletion ℚ)).localPowerSeries
      ((vAt P).adicCompletionIntegers ℚ) := by
    ext k
    rw [coeff_lps, LFunction_prime_pow]
  have hLF := LFunction_prime_pow E P 1
  rw [pow_one] at hLF
  have hWΔ : (Wz.map (algebraMap ℤ ((vAt P).adicCompletionIntegers ℚ))).Δ =
      ((Wz.Δ : ℤ) : (vAt P).adicCompletionIntegers ℚ) := by
    rw [map_Δ, eq_intCast]
  have hWc4 : (Wz.map (algebraMap ℤ ((vAt P).adicCompletionIntegers ℚ))).c₄ =
      ((Wz.c₄ : ℤ) : (vAt P).adicCompletionIntegers ℚ) := by
    rw [map_c₄, eq_intCast]
  have hres : residue ((vAt P).adicCompletionIntegers ℚ)
      (Wz.map (algebraMap ℤ ((vAt P).adicCompletionIntegers ℚ))).Δ ≠ 0 := by
    rw [hWΔ]
    exact fun h => hΔ ((residue_intCast_eq_zero_iff P _).mp h)
  have hnot : (Wz.map (algebraMap ℤ ((vAt P).adicCompletionIntegers ℚ))).Δ ∉
      maximalIdeal ((vAt P).adicCompletionIntegers ℚ) ^ 12 := by
    rw [hWΔ, intCast_mem_maximalIdeal_pow_iff]
    exact fun h => hΔ (dvd_trans (dvd_pow_self _ (by norm_num)) h)
  have hmin := isMinimal_baseChange_of_Δ_notMem (K := (vAt P).adicCompletion ℚ) _ hnot
  have hΔ0 : (Wz.map (algebraMap ℤ ((vAt P).adicCompletionIntegers ℚ))).Δ ≠ 0 :=
    fun h0 => hres (by rw [h0, map_zero])
  have hφK : φ.baseChange ((vAt P).adicCompletion ℚ) • E.baseChange ((vAt P).adicCompletion ℚ) =
      (Wz.map (algebraMap ℤ ((vAt P).adicCompletionIntegers ℚ))).baseChange ((vAt P).adicCompletion ℚ) := by
    simp only [WeierstrassCurve.baseChange, VariableChange.baseChange]
    rw [map_variableChange, hφ, map_map, map_map]
    congr 1
    exact RingHom.ext_int _ _
  have h2' : ringChar (ResidueField ((vAt P).adicCompletionIntegers ℚ)) ≠ 2 ∨
      residue ((vAt P).adicCompletionIntegers ℚ)
        (Wz.map (algebraMap ℤ ((vAt P).adicCompletionIntegers ℚ))).c₄ = 0 := by
    rw [ringChar_residueField_vAt]
    rcases h2 with h | h
    · exact Or.inl h
    · right
      rw [hWc4, residue_intCast_eq_zero_iff]
      exact h
  have hpoly := localPolynomial_eq_of_variableChange _ _ hmin _ hφK h2' hΔ0
  rw [ite_eq_left hres, card_residueField_vAt, natCard_point_reduction_eq] at hpoly
  have hmul := localPolynomial_mul_localPowerSeries ((vAt P).adicCompletionIntegers ℚ)
    (E.baseChange ((vAt P).adicCompletion ℚ))
  rw [hpoly] at hmul
  have hc := coeff_one_eq_neg_of_mul_eq_one _ _ hmul (by simp)
  have hcE : E.LFunction (P : ℕ) = (P : ℕ) + 1 -
      (Nat.card (Wz.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point : ℤ) := by
    rw [hLF, hc]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, Polynomial.coeff_X_pow]
    norm_num
  rw [hcE, hlps]
  exact hmul

/-- If `(1 − c X + b X²) · Σ_k a_{p^k} X^k = 1`, then `c` is the `p`-th coefficient of `L(E, s)` (PROVED). -/
theorem LFunction_prime_eq_of_mul {E : WeierstrassCurve ℚ} {p : Nat.Primes} {c b : ℤ}
    (hmul : ((1 - Polynomial.C c * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ) :
      PowerSeries ℤ) * lps E p = 1) :
    E.LFunction (p : ℕ) = c := by
  have hc := coeff_one_eq_neg_of_mul_eq_one _ _ hmul (by simp)
  rw [coeff_lps, pow_one] at hc
  rw [hc]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_one, Polynomial.coeff_X_pow]
  norm_num

/-! ### The three-term recursion and the Hasse-type bound -/

/-- The coefficients of `1 / (1 − c X + b X²)`: `u₀ = 1`, `u₁ = c`, `u_{k+2} = c u_{k+1} − b u_k` (PROVED). -/
theorem coeff_rec_of_mul_eq_one {c b : ℤ} {P : PowerSeries ℤ}
    (hmul : ((1 - Polynomial.C c * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ) :
      PowerSeries ℤ) * P = 1) :
    PowerSeries.coeff 0 P = 1 ∧ PowerSeries.coeff 1 P = c ∧
      ∀ k, PowerSeries.coeff (k + 2) P = c * PowerSeries.coeff (k + 1) P - b * PowerSeries.coeff k P := by
  have hexp : ((1 - Polynomial.C c * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * P =
      P - PowerSeries.C c * (PowerSeries.X * P) + PowerSeries.C b * (PowerSeries.X ^ 2 * P) := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    ring
  rw [hexp] at hmul
  have h0 : PowerSeries.coeff 0 P = 1 := by
    have := congrArg (PowerSeries.coeff 0) hmul
    simpa using this
  have h1 : PowerSeries.coeff 1 P = c := by
    have := congrArg (PowerSeries.coeff 1) hmul
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one] at this
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul'] at this
    simp only [h0] at this
    norm_num at this
    linarith
  refine ⟨h0, h1, fun k => ?_⟩
  have := congrArg (PowerSeries.coeff (k + 2)) hmul
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one] at this
  rw [show k + 2 = (k + 1) + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    show k + 1 + 1 = k + 2 from rfl, PowerSeries.coeff_X_pow_mul] at this
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false] at this
  linarith

/-- The conserved quantity of the recursion: `u_{k+1}² − c u_{k+1} u_k + b u_k² = b^{k+1}` (PROVED). -/
theorem conserved_of_rec {c b : ℤ} {u : ℕ → ℤ} (h0 : u 0 = 1) (h1 : u 1 = c)
    (hrec : ∀ k, u (k + 2) = c * u (k + 1) - b * u k) :
    ∀ k, u (k + 1) ^ 2 - c * u (k + 1) * u k + b * u k ^ 2 = b ^ (k + 1) := by
  intro k
  induction k with
  | zero => rw [h0, zero_add, h1]; ring
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 from rfl, hrec k]
    linear_combination b * ih

/-- **The Hasse-type bound** (PROVED): if `c² ≤ 4b`, then `|u_k| ≤ (k + 1) b^{k/2}`. -/
theorem abs_le_of_rec {c b : ℤ} {u : ℕ → ℤ} (h0 : u 0 = 1) (h1 : u 1 = c)
    (hrec : ∀ k, u (k + 2) = c * u (k + 1) - b * u k) (hb : 0 ≤ b) (hc : c ^ 2 ≤ 4 * b) (k : ℕ) :
    |(u k : ℝ)| ≤ ((k : ℝ) + 1) * Real.sqrt (b : ℝ) ^ k := by
  have hcons := conserved_of_rec h0 h1 hrec
  have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hsq : Real.sqrt (b : ℝ) ^ 2 = b := Real.sq_sqrt hbR
  have hs0 : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
  have hcabs : |(c : ℝ)| ≤ 2 * Real.sqrt (b : ℝ) := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hsq]
    have : ((c ^ 2 : ℤ) : ℝ) ≤ ((4 * b : ℤ) : ℝ) := by exact_mod_cast hc
    push_cast at this
    linarith
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hk := hcons k
    have hid : (2 * u (k + 1) - c * u k) ^ 2 = 4 * b ^ (k + 1) - (4 * b - c ^ 2) * u k ^ 2 := by
      linear_combination 4 * hk
    have hle : (2 * u (k + 1) - c * u k) ^ 2 ≤ 4 * b ^ (k + 1) := by
      have := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (u k))
      rw [hid]
      linarith
    have hw2 : ((2 * u (k + 1) - c * u k : ℤ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (b : ℝ) ^ (k + 1)) ^ 2 := by
      have hR : (((2 * u (k + 1) - c * u k) ^ 2 : ℤ) : ℝ) ≤ ((4 * b ^ (k + 1) : ℤ) : ℝ) := by
        exact_mod_cast hle
      calc ((2 * u (k + 1) - c * u k : ℤ) : ℝ) ^ 2
          = (((2 * u (k + 1) - c * u k) ^ 2 : ℤ) : ℝ) := by push_cast; ring
        _ ≤ ((4 * b ^ (k + 1) : ℤ) : ℝ) := hR
        _ = 4 * (Real.sqrt (b : ℝ) ^ 2) ^ (k + 1) := by rw [hsq]; push_cast; ring
        _ = (2 * Real.sqrt (b : ℝ) ^ (k + 1)) ^ 2 := by ring
    have hw : |((2 * u (k + 1) - c * u k : ℤ) : ℝ)| ≤ 2 * Real.sqrt (b : ℝ) ^ (k + 1) :=
      abs_le_of_sq_le_sq hw2 (by positivity)
    have hsplit : (u (k + 1) : ℝ) =
        (((2 * u (k + 1) - c * u k : ℤ) : ℝ) + (c : ℝ) * (u k : ℝ)) / 2 := by
      push_cast; ring
    have htri : |((2 * u (k + 1) - c * u k : ℤ) : ℝ) + (c : ℝ) * (u k : ℝ)| ≤
        2 * Real.sqrt (b : ℝ) ^ (k + 1) +
          2 * Real.sqrt (b : ℝ) * (((k : ℝ) + 1) * Real.sqrt (b : ℝ) ^ k) := by
      calc _ ≤ |((2 * u (k + 1) - c * u k : ℤ) : ℝ)| + |(c : ℝ) * (u k : ℝ)| := abs_add_le _ _
        _ = |((2 * u (k + 1) - c * u k : ℤ) : ℝ)| + |(c : ℝ)| * |(u k : ℝ)| := by rw [abs_mul]
        _ ≤ _ := add_le_add hw (mul_le_mul hcabs ih (abs_nonneg _) (by positivity))
    rw [hsplit, abs_div, abs_two]
    calc _ ≤ (2 * Real.sqrt (b : ℝ) ^ (k + 1) +
          2 * Real.sqrt (b : ℝ) * (((k : ℝ) + 1) * Real.sqrt (b : ℝ) ^ k)) / 2 :=
          div_le_div_of_nonneg_right htri (by norm_num)
      _ = (((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt (b : ℝ) ^ (k + 1) := by push_cast; ring

/-- `√(x^k) = (√x)^k` for `x ≥ 0` (PROVED). -/
theorem sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  rw [show x ^ k = (Real.sqrt x ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) k)

/-! ### The coefficients of `L(E_ℓ, s)` -/

variable {ℓ : ℕ}

/-- **The local bound at a prime of good reduction** (PROVED): `|a_{q^k}| ≤ d(q^k) √(q^k)` from `a_q² ≤ 4q`. -/
theorem abs_ellAW_prime_pow_le
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ → (ellTraceOfFrob (ecurveZ ℓ) p) ^ 2 ≤ 4 * (p : ℤ))
    {q : ℕ} (hq : q.Prime) (hΔ : ¬ (q : ℤ) ∣ (ecurveZ ℓ).Δ) (k : ℕ) :
    |((ellAW ℓ (q ^ k) : ℤ) : ℝ)| ≤
      (ArithmeticFunction.sigma 0 (q ^ k) : ℝ) * Real.sqrt ((q ^ k : ℕ) : ℝ) := by
  let P : Nat.Primes := ⟨q, hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply hΔ
    rw [ecurveZ_Δ_eq]
    exact Dvd.dvd.mul_right (by norm_num) _
  have hmul := localPowerSeries_good (Ecurve ℓ) (ecurveZ ℓ) 1
    (by rw [one_smul]; exact (ecurveZ_map ℓ).symm) P hΔ (Or.inl hq2)
  obtain ⟨h0, h1, hrec⟩ := coeff_rec_of_mul_eq_one hmul
  simp only [coeff_lps] at h0 h1 hrec
  have hap : ellAW ℓ q = ellTraceOfFrob (ecurveZ ℓ) q := ellAW_good ℓ (ecurveZ ℓ) (ecurveZ_map ℓ) q hq hΔ
  have hc2 : ((Ecurve ℓ).LFunction (P : ℕ)) ^ 2 ≤ 4 * ((P : ℕ) : ℤ) := by
    have := hH q hq hΔ
    rw [← hap] at this
    exact this
  have hb := abs_le_of_rec (u := fun k => (Ecurve ℓ).LFunction ((P : ℕ) ^ k)) h0 h1 hrec
    (by positivity) hc2 k
  rw [ArithmeticFunction.sigma_zero_apply_prime_pow hq, Nat.cast_pow, sqrt_pow_eq _ (Nat.cast_nonneg _)]
  have hA : ellAW ℓ (q ^ k) = (Ecurve ℓ).LFunction ((P : ℕ) ^ k) := rfl
  rw [hA]
  have hcast : (((P : ℕ) : ℤ) : ℝ) = (q : ℝ) := by push_cast; rfl
  rw [hcast] at hb
  push_cast
  exact hb

/-- **The divisor bound** (PROVED): `|a_n| ≤ d(n) √n` for every `n` prime to the primes of `S`, when every prime
outside `S` is a prime of good reduction of `ecurveZ ℓ`. -/
theorem abs_ellAW_le
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ → (ellTraceOfFrob (ecurveZ ℓ) p) ^ 2 ≤ 4 * (p : ℤ))
    {S : Finset ℕ} (hgood : ∀ p : ℕ, p.Prime → p ∉ S → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ) (n : ℕ)
    (hn : ∀ q ∈ S, ¬ q ∣ n) :
    |((ellAW ℓ n : ℤ) : ℝ)| ≤ (ArithmeticFunction.sigma 0 n : ℝ) * Real.sqrt (n : ℝ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow q k hq hk =>
    have hqS : q ∉ S := fun h => hn q h (dvd_pow_self q hk.ne')
    exact abs_ellAW_prime_pow_le hH hq (hgood q hq hqS) k
  | zero => simp [ellAW]
  | one => simp [ellAW, (isMultiplicative_LFunction _).map_one]
  | coprime a b _ _ hab iha ihb =>
    have hna : ∀ q ∈ S, ¬ q ∣ a := fun q hq h => hn q hq (h.trans (dvd_mul_right a b))
    have hnb : ∀ q ∈ S, ¬ q ∣ b := fun q hq h => hn q hq (h.trans (dvd_mul_left b a))
    have hmulA : ellAW ℓ (a * b) = ellAW ℓ a * ellAW ℓ b :=
      (isMultiplicative_LFunction (Ecurve ℓ)).map_mul_of_coprime hab
    have hmulS : ArithmeticFunction.sigma 0 (a * b) =
        ArithmeticFunction.sigma 0 a * ArithmeticFunction.sigma 0 b :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab
    rw [hmulA, hmulS, Int.cast_mul, abs_mul, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    calc |((ellAW ℓ a : ℤ) : ℝ)| * |((ellAW ℓ b : ℤ) : ℝ)|
        ≤ ((ArithmeticFunction.sigma 0 a : ℝ) * Real.sqrt (a : ℝ)) *
          ((ArithmeticFunction.sigma 0 b : ℝ) * Real.sqrt (b : ℝ)) :=
          mul_le_mul (iha hna) (ihb hnb) (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-! ### Kato's twisted series for the coefficients of `L(E_ℓ, s)` -/

section Twisted

variable (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ → (ellTraceOfFrob (ecurveZ ℓ) p) ^ 2 ≤ 4 * (p : ℤ))
  (W : KatoNewformRep (Ecurve ℓ)) (hWa : W.a = ellAW ℓ) {S : Finset ℕ}
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ) {D : ℕ} (χ : DirichletCharacter ℂ D)

include hH hWa hgood in
/-- `‖a_n χ(n) 1_{(n,S)=1}‖ ≤ d(n) √n` (PROVED). -/
theorem norm_katoLSCoeff_le (n : ℕ) :
    ‖katoLSCoeff W S χ n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) * Real.sqrt (n : ℝ) := by
  unfold katoLSCoeff
  split_ifs with hn
  · rw [norm_mul, hWa]
    calc ‖((ellAW ℓ n : ℤ) : ℂ)‖ * ‖χ (n : ZMod D)‖ ≤ ‖((ellAW ℓ n : ℤ) : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
      _ = |((ellAW ℓ n : ℤ) : ℝ)| := by rw [mul_one, Complex.norm_intCast]
      _ ≤ _ := abs_ellAW_le hH hgood n hn
  · rw [norm_zero]
    positivity

include hH hWa hgood in
/-- **Absolute convergence on `Re s > 3/2`** (PROVED): comparison with `Σ d(n) n^{−(s − 1/2)}`, `d = ζ * ζ`. -/
theorem LSeriesSummable_katoLSCoeff {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (katoLSCoeff W S χ) s := by
  have ht : 1 < (s - 1 / 2).re := by
    rw [Complex.sub_re]
    norm_num
    linarith
  have hz : LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) (s - 1 / 2) := by
    have := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ht
    simpa only [ArithmeticFunction.natCoe_apply] using this
  have hσ : LSeriesSummable (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (s - 1 / 2) := by
    have h := ArithmeticFunction.LSeriesSummable_mul hz hz
    have heq : (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n) =
        fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) := by
      funext n
      rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply,
        ← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
    rw [heq] at h
    exact h
  refine Summable.of_norm_bounded (summable_norm_iff.mpr hσ) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb := norm_katoLSCoeff_le hH W hWa hgood χ n
  rw [Complex.norm_natCast, Complex.sub_re]
  have hre : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
  rw [hre]
  have hpow : (n : ℝ) ^ s.re = (n : ℝ) ^ (s.re - 1 / 2) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
    congr 1
    ring
  rw [hpow]
  have hpos : 0 < (n : ℝ) ^ (s.re - 1 / 2) := Real.rpow_pos_of_pos hn0 _
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  rw [div_le_div_iff₀ (mul_pos hpos hsq) hpos]
  calc ‖katoLSCoeff W S χ n‖ * (n : ℝ) ^ (s.re - 1 / 2)
      ≤ ((ArithmeticFunction.sigma 0 n : ℝ) * Real.sqrt (n : ℝ)) * (n : ℝ) ^ (s.re - 1 / 2) :=
        mul_le_mul_of_nonneg_right hb hpos.le
    _ = (ArithmeticFunction.sigma 0 n : ℝ) * ((n : ℝ) ^ (s.re - 1 / 2) * Real.sqrt (n : ℝ)) := by ring

omit hH hgood in
include hWa in
theorem katoLSCoeff_one (hSp : ∀ q ∈ S, q.Prime) : katoLSCoeff W S χ 1 = 1 := by
  unfold katoLSCoeff
  rw [ite_eq_left (fun q hq hd => (hSp q hq).one_lt.ne' (Nat.dvd_one.mp hd)), hWa]
  simp [ellAW, (isMultiplicative_LFunction _).map_one]

omit hH hgood in
include hWa in
theorem katoLSCoeff_mul (hSp : ∀ q ∈ S, q.Prime) {m n : ℕ} (hmn : m.Coprime n) :
    katoLSCoeff W S χ (m * n) = katoLSCoeff W S χ m * katoLSCoeff W S χ n := by
  have hiff : (∀ q ∈ S, ¬ q ∣ m * n) ↔ (∀ q ∈ S, ¬ q ∣ m) ∧ (∀ q ∈ S, ¬ q ∣ n) := by
    constructor
    · intro h
      exact ⟨fun q hq hd => h q hq (hd.mul_right n), fun q hq hd => h q hq (hd.mul_left m)⟩
    · rintro ⟨h1, h2⟩ q hq hd
      rcases (Nat.Prime.dvd_mul (hSp q hq)).mp hd with h | h
      · exact h1 q hq h
      · exact h2 q hq h
  unfold katoLSCoeff
  by_cases hm : ∀ q ∈ S, ¬ q ∣ m
  · by_cases hn : ∀ q ∈ S, ¬ q ∣ n
    · rw [ite_eq_left (hiff.mpr ⟨hm, hn⟩), ite_eq_left hm, ite_eq_left hn, hWa]
      have hA : ellAW ℓ (m * n) = ellAW ℓ m * ellAW ℓ n :=
        (isMultiplicative_LFunction (Ecurve ℓ)).map_mul_of_coprime hmn
      rw [hA, Nat.cast_mul, map_mul, Int.cast_mul]
      ring
    · rw [ite_eq_right (fun h => hn (hiff.mp h).2), ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h => hm (hiff.mp h).1), ite_eq_right hm, zero_mul]

/-- `p · (p^{−s})² = p^{1−2s}` (PROVED). -/
theorem natCast_cpow_one_sub_two_mul (p : ℕ) (hp : p ≠ 0) (s : ℂ) :
    (p : ℂ) ^ (1 - 2 * s) = (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [show (1 : ℂ) - 2 * s = 1 + ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_add _ _ hp0,
    Complex.cpow_one, Complex.cpow_nat_mul]

include hH hWa hgood in
/-- **Kato's Euler product for the coefficients of `L(E_ℓ, s)`** (PROVED). On `Re s > 3/2`, the series
`Σ_{(n,S)=1} a_n χ(n) n^{−s}` converges absolutely, and its sum is the product over primes `ℓ ∉ S` of Kato's factors
`(1 − a_ℓ χ(ℓ) ℓ^{−s} + ε(ℓ) χ²(ℓ) ℓ^{1−2s})^{−1}`. -/
theorem katoLS_hasSum_hasProd (hN : W.N ≠ 0) (hSp : ∀ q ∈ S, q.Prime) (hSN : W.N.primeFactors ⊆ S)
    {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesHasSum (katoLSCoeff W S χ) s (LSeries (katoLSCoeff W S χ) s) ∧
      HasProd (fun ℓ' : {ℓ' : Nat.Primes // (ℓ' : ℕ) ∉ S} => katoLSFactor W χ s ℓ')
        (LSeries (katoLSCoeff W S χ) s) := by
  have hsum := LSeriesSummable_katoLSCoeff hH W hWa hgood χ hs
  refine ⟨hsum.LSeriesHasSum, ?_⟩
  have hc1 := katoLSCoeff_one W hWa χ hSp
  have hprod := EulerProduct.eulerProduct_hasProd (f := LSeries.term (katoLSCoeff W S χ) s)
    (by rw [LSeries.term_of_ne_zero one_ne_zero, hc1]; simp)
    (fun {m n} hmn => by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [LSeries.term_zero]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
        LSeries.term_of_ne_zero hn, katoLSCoeff_mul W hWa χ hSp hmn, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, mul_div_mul_comm])
    (summable_norm_iff.mpr hsum) (LSeries.term_zero _ _)
  have hbad : ∀ p : Nat.Primes, (p : ℕ) ∈ S →
      ∑' e, LSeries.term (katoLSCoeff W S χ) s ((p : ℕ) ^ e) = 1 := by
    intro p hpS
    rw [tsum_eq_single 0 (fun e he => ?_)]
    · rw [pow_zero, LSeries.term_of_ne_zero one_ne_zero, hc1]
      simp
    · rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.2.ne_zero)]
      unfold katoLSCoeff
      rw [ite_eq_right (fun h => h p hpS (dvd_pow_self _ he)), zero_div]
  have hgoodfac : ∀ p : Nat.Primes, (p : ℕ) ∉ S →
      ∑' e, LSeries.term (katoLSCoeff W S χ) s ((p : ℕ) ^ e) = katoLSFactor W χ s p := by
    intro p hpS
    have hΔ := hgood p p.2 hpS
    have hp2 : (p : ℕ) ≠ 2 := by
      intro h
      apply hΔ
      rw [h, ecurveZ_Δ_eq]
      exact Dvd.dvd.mul_right (by norm_num) _
    have hmul := localPowerSeries_good (Ecurve ℓ) (ecurveZ ℓ) 1
      (by rw [one_smul]; exact (ecurveZ_map ℓ).symm) p hΔ (Or.inl hp2)
    set x : ℂ := χ ((p : ℕ) : ZMod D) * ((p : ℕ) : ℂ) ^ (-s) with hx
    have hterm : ∀ e, LSeries.term (katoLSCoeff W S χ) s ((p : ℕ) ^ e) =
        ((PowerSeries.coeff e (lps (Ecurve ℓ) p) : ℤ) : ℂ) * x ^ e := by
      intro e
      have hcp : katoLSCoeff W S χ ((p : ℕ) ^ e) =
          (((Ecurve ℓ).LFunction ((p : ℕ) ^ e) : ℤ) : ℂ) * χ ((p : ℕ) : ZMod D) ^ e := by
        unfold katoLSCoeff
        rw [ite_eq_left (fun q hq hd => hpS (by
          have := (Nat.prime_dvd_prime_iff_eq (hSp q hq) p.2).mp ((hSp q hq).dvd_of_dvd_pow hd)
          rw [← this]
          exact hq)), hWa, Nat.cast_pow, map_pow]
        rfl
      rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.2.ne_zero), hcp, coeff_lps, hx, mul_pow,
        Complex.cpow_neg, inv_pow, ← Complex.cpow_nat_mul, Nat.cast_pow,
        Complex.natCast_cpow_natCast_mul]
      ring
    have hS : HasSum (fun e => ((PowerSeries.coeff e (lps (Ecurve ℓ) p) : ℤ) : ℂ) * x ^ e)
        (∑' e, LSeries.term (katoLSCoeff W S χ) s ((p : ℕ) ^ e)) := by
      have := ((show Summable (LSeries.term (katoLSCoeff W S χ) s) from hsum).comp_injective
        (Nat.pow_right_injective p.2.two_le)).hasSum
      simpa only [Function.comp_def, hterm] using this
    have h := hasSum_coeff_mul_poly _ _ _ hS (1 - Polynomial.C ((Ecurve ℓ).LFunction (p : ℕ)) * Polynomial.X +
      Polynomial.C ((p : ℕ) : ℤ) * Polynomial.X ^ 2)
    rw [hmul] at h
    have h1 : HasSum (fun n => ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * x ^ n) 1 := by
      have : (fun n => ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * x ^ n) =
          fun n => if n = 0 then 1 else 0 := by
        funext n
        rw [PowerSeries.coeff_one]
        split_ifs with hn <;> simp [hn]
      rw [this]
      exact hasSum_ite_eq 0 1
    rw [eq_inv_of_mul_eq_one_right (h.unique h1), katoLSFactor_eps_eq W hN hSN χ s hpS, katoLSFactorOne,
      natCast_cpow_one_sub_two_mul _ p.2.ne_zero, hWa]
    congr 1
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow]
    simp only [eq_intCast, hx]
    push_cast
    simp only [ellAW]
    ring
  have hsupp : Function.mulSupport (fun p : Nat.Primes =>
      ∑' e, LSeries.term (katoLSCoeff W S χ) s ((p : ℕ) ^ e)) ⊆ {p : Nat.Primes | (p : ℕ) ∉ S} := by
    intro p hp hpS
    exact hp (hbad p hpS)
  have hfun : (fun ℓ' : {ℓ' : Nat.Primes // (ℓ' : ℕ) ∉ S} => katoLSFactor W χ s ℓ') =
      (fun p : Nat.Primes => ∑' e, LSeries.term (katoLSCoeff W S χ) s ((p : ℕ) ^ e)) ∘
        (Subtype.val : {ℓ' : Nat.Primes // (ℓ' : ℕ) ∉ S} → Nat.Primes) := by
    funext ℓ'
    exact (hgoodfac ℓ' ℓ'.2).symm
  rw [hfun]
  exact (hasProd_subtype_iff_of_mulSupport_subset hsupp).mpr hprod

end Twisted

/-- A prime dividing `Δ(ecurveZ ℓ) = 2304 ℓ⁶` lies in the bad set `{2, 3} ∪ prime(ℓ)` (PROVED). -/
theorem mem_ellBadSet_of_dvd_Δ (hℓ : ℓ ≠ 0) {p : ℕ} (hp : p.Prime) (hpΔ : (p : ℤ) ∣ (ecurveZ ℓ).Δ) :
    p ∈ ellBadSet ℓ := by
  rw [ecurveZ_Δ_eq] at hpΔ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.mem_primeFactors]
  rcases hpZ.dvd_or_dvd hpΔ with h | h
  · left
    have h' : p ∣ 2304 := by exact_mod_cast h
    have h'' : p ∣ 2 ^ 8 * 3 ^ 2 := by
      rw [show (2 : ℕ) ^ 8 * 3 ^ 2 = 2304 by norm_num]
      exact h'
    rcases (Nat.Prime.dvd_mul hp).mp h'' with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
  · right
    have h' : (p : ℤ) ∣ (ℓ : ℤ) := hpZ.dvd_of_dvd_pow h
    exact ⟨hp, by exact_mod_cast h', hℓ⟩

/-! ### The version 2.12 leaf: Kato's `L_S` as the continuation of his Dirichlet series -/

open ZInQ.Manuscript.RC.KatoSupport in
/-- **Kato's `L_S(f, χ, 1)` as the value at `1` of the continuation of his Dirichlet series** (the leaf of the
version 2.12 headline; Kato, Astérisque 295, §6.2, p. 161: the zeta functions "are extended as holomorphic
functions to the whole s-plane"; the continuation for every character is Atkin–Li, Prop. 3.1, p. 227, with the
Mellin transform). Some entire `G` equals `Σ_{(n,S)=1} a_n χ(n) n^{−s}` on `Re s > 3/2`, and the posited value
`Pd.LS S D χ` is `G(1)`. The Euler-product half of Kato's definition is not part of this leaf: for the
coefficients of `L(E_ℓ, s)` it is PROVED (`katoLS_hasSum_hasProd`). -/
def KatoLSContinuationPd {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'} (Pd : KatoPeriodDatum W)
    (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D) : Prop :=
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    (∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum (katoLSCoeff W S χ) s (G s)) ∧ Pd.LS S D χ = G 1

open ZInQ.Manuscript.RC.KatoSupport in
/-- **Kato's full reading of `L_S` from the continuation leaf** (PROVED): for the coefficients of `L(E_ℓ, s)`,
the continuation reading gives `KatoLSReadingPd` (series = product = `G` on `Re s > 3/2`, `Pd.LS = G 1`). -/
theorem katoLSReadingPd_of_continuation
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ → (ellTraceOfFrob (ecurveZ ℓ) p) ^ 2 ≤ 4 * (p : ℤ))
    {W : KatoNewformRep (Ecurve ℓ)} (Pd : KatoPeriodDatum W) (hWa : W.a = ellAW ℓ) (hN : W.N ≠ 0)
    {S : Finset ℕ} (hSp : ∀ q ∈ S, q.Prime) (hSN : W.N.primeFactors ⊆ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ) {D : ℕ} (χ : DirichletCharacter ℂ D)
    (h : KatoLSContinuationPd Pd S D χ) : KatoLSReadingPd Pd S D χ := by
  obtain ⟨G, hG, hGs, hLS⟩ := h
  refine ⟨G, hG, fun s hs => ⟨hGs s hs, ?_⟩, hLS⟩
  obtain ⟨hsum, hprod⟩ := katoLS_hasSum_hasProd hH W hWa hgood χ hN hSp hSN hs
  rw [HasSum.unique (hGs s hs) hsum]
  exact hprod

end ZInQ.Manuscript.RC.Even.KatoLS

namespace ZInQ.Manuscript.RC.Even.ExpStar.EllKatoUniform

open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.KatoLS

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **The version 2.12 leaf at the level of `K`**: Kato's continuation reading of `L_{prime(2DN)}(f, χ, 1)` for
every level `D` and character `χ` modulo `D`, for the uniform period datum. -/
def KatoLSContinuationAll (K : EllKatoUniform ℓ N hℓ hNp L cE) : Prop :=
  ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D),
    KatoLSContinuationPd K.Pd (2 * D * K.W.N).primeFactors D χ

/-- **The universal `L_S` reading from the continuation leaf** (PROVED), for native coefficients
`K.W.a = ellAW ℓ` and a level whose double contains the bad primes of `ecurveZ ℓ`. -/
theorem katoLSReadingAll_of_continuation (K : EllKatoUniform ℓ N hℓ hNp L cE)
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ → (ellTraceOfFrob (ecurveZ ℓ) p) ^ 2 ≤ 4 * (p : ℤ))
    (hWa : K.W.a = ellAW ℓ) (hN : K.W.N ≠ 0)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (ecurveZ ℓ).Δ → p ∣ 2 * K.W.N)
    (h : K.KatoLSContinuationAll) : K.KatoLSReadingAll := by
  intro D _ χ
  have hD : D ≠ 0 := NeZero.ne D
  have h0 : 2 * D * K.W.N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hD) hN
  refine katoLSReadingPd_of_continuation hH K.Pd hWa hN (fun q hq => Nat.prime_of_mem_primeFactors hq)
    (fun q hq => ?_) (fun p hp hpS hpΔ => ?_) χ (h D χ)
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left _ _), h0⟩
  · exact hpS (Nat.mem_primeFactors.mpr ⟨hp, (hbad p hp hpΔ).trans
      (mul_dvd_mul_right (dvd_mul_right 2 D) K.W.N), h0⟩)

/-- **The version 2.12 leaf is weaker than the version 2.11 reading** (PROVED): forget the Euler product. -/
theorem katoLSContinuationAll_of_readingAll (K : EllKatoUniform ℓ N hℓ hNp L cE) (h : K.KatoLSReadingAll) :
    K.KatoLSContinuationAll := by
  intro D _ χ
  obtain ⟨G, hG, hGs, hLS⟩ := h D χ
  exact ⟨G, hG, fun s hs => (hGs s hs).1, hLS⟩

end ZInQ.Manuscript.RC.Even.ExpStar.EllKatoUniform
