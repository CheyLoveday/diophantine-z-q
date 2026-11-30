import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSEulerProduct
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSMinimalModel
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneEcurve

/-!
# The Fourier coefficients of `E_ℓ` from its `L`-function

Mathlib's `WeierstrassCurve.LFunction` is the formal Dirichlet series `∏_p 1 / f_p(p^{-s})` of an elliptic curve over
a number field. Here `f_p` is the local polynomial of a minimal model over `ℤ_p`:
* `1 − a_p T + p T²` with `a_p = p + 1 − #Ẽ(𝔽_p)` at good reduction;
* `1 − T` / `1 + T` at split / non-split multiplicative reduction;
* `1` at additive reduction.

This file takes its coefficients as the Fourier coefficients of the newform of `E_ℓ`.

* `LFunction_prime_eq_trace` (PROVED): let `Wz` be an integral model isomorphic over `ℚ` to `E`, and `p` a prime with
  `p ∤ Δ(Wz)` (and `p ≠ 2` or `p ∣ c₄(Wz)`). Then the coefficient of `L(E, s)` at `p` is `p + 1 − #Wz(𝔽_p)`.
  - The local polynomial is computed on a minimal model chosen over `ℤ_p`.
  - `Wz` is minimal at `p` because `v_p(Δ(Wz)) = 0`.
  - The point count of the reduction does not depend on the minimal model
    (`localPolynomial_eq_of_variableChange`).
* `ellAW ℓ n` (the `n`-th coefficient of `L(E_ℓ, s)`) and `ellAW_good` (PROVED): `ellAW ℓ p = p + 1 − #Wz(𝔽_p)` for
  every integral model `Wz` with `Wz ⊗ ℚ = E_ℓ` and every prime `p ∤ Δ(Wz)`. This is the coefficient hypothesis
  of the concrete newform representation, in its exact form.

What remains is the reading that the newform `f` attached to `E_ℓ` (Breuil–Conrad–Diamond–Taylor) has these
coefficients: `L(f, s) = L(E_ℓ, s)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.KatoLS

open IsLocalRing WeierstrassCurve ZInQ.Contrib.CloudB3RC53

/-- **The first coefficient of the inverse of a power series with constant term `1`** (PROVED): if `f · g = 1` with
`f(0) = 1`, then the coefficient of `X` in `g` is minus that in `f`. -/
theorem coeff_one_eq_neg_of_mul_eq_one (f : Polynomial ℤ) (g : PowerSeries ℤ)
    (hfg : (f : PowerSeries ℤ) * g = 1) (hf0 : f.coeff 0 = 1) : PowerSeries.coeff 1 g = -f.coeff 1 := by
  have h0 : PowerSeries.coeff 0 g = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hfg
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Polynomial.coeff_coe, hf0,
      one_mul, PowerSeries.coeff_one, ite_eq_left rfl] at h
    exact h
  have h1 := congrArg (PowerSeries.coeff 1) hfg
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at h1
  simp only [zero_add, Polynomial.coeff_coe, hf0, one_mul, h0, mul_one] at h1
  linear_combination h1

/-- **The coefficient of `L(E, s)` at a prime of good reduction of an integral model** (PROVED). Let `Wz` be an
integral model isomorphic over `ℚ` to `E` (`φ • E = Wz ⊗ ℚ`) and `p` a prime with `p ∤ Δ(Wz)`, and `p ≠ 2` or
`p ∣ c₄(Wz)`. Then the `p`-th coefficient of Mathlib's `L`-function of `E` is `a_p = p + 1 − #Wz(𝔽_p)`.

`Wz` is a minimal model at `p` (`v_p(Δ) = 0 < 12`), and Mathlib's local polynomial, which is defined on its own
choice of minimal model over `ℤ_p`, has the same reduction count (`localPolynomial_eq_of_variableChange`). -/
theorem LFunction_prime_eq_trace (E : WeierstrassCurve ℚ) (Wz : WeierstrassCurve ℤ) (φ : VariableChange ℚ)
    (hφ : φ • E = Wz.map (Int.castRingHom ℚ)) {p : ℕ} (hp : p.Prime) (hΔ : ¬ (p : ℤ) ∣ Wz.Δ)
    (h2 : p ≠ 2 ∨ (p : ℤ) ∣ Wz.c₄) :
    E.LFunction p = ellTraceOfFrob Wz p := by
  classical
  let P : Nat.Primes := ⟨p, hp⟩
  let _ : Algebra ℚ ((vAt P).adicCompletion ℚ) :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ (vAt P)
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
  change E.LFunction (P : ℕ) = _
  rw [hLF, hc]
  simp only [ellTraceOfFrob, ellReductionCount, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_X_pow]
  norm_num
  rfl

/-- `Δ(ecurveZ ℓ) = 2304 ℓ⁶` (PROVED). -/
theorem ecurveZ_Δ_eq (ℓ : ℕ) : (ecurveZ ℓ).Δ = 2304 * (ℓ : ℤ) ^ 6 := by
  simp only [ecurveZ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- **The only integral model whose base change to `ℚ` is `E_ℓ` is `ecurveZ ℓ`** (PROVED). -/
theorem eq_ecurveZ_of_map {ℓ : ℕ} {Wz : WeierstrassCurve ℤ} (h : Wz.map (Int.castRingHom ℚ) = Ecurve ℓ) :
    Wz = ecurveZ ℓ :=
  WeierstrassCurve.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (h.trans (ecurveZ_map ℓ).symm)

/-- **The Fourier coefficients of the newform of `E_ℓ`, read from `L(E_ℓ, s)`**: `a_n` is the `n`-th coefficient of
Mathlib's `L`-function of `E_ℓ` (the Euler product of the local polynomials of minimal models). -/
def ellAW (ℓ : ℕ) : ℕ → ℤ := fun n => (Ecurve ℓ).LFunction n

/-- **`a_p = p + 1 − #Ẽ_ℓ(𝔽_p)` at every prime of good reduction** (PROVED). For every integral model `Wz` with
`Wz ⊗ ℚ = E_ℓ` (necessarily `ecurveZ ℓ`) and every prime `p ∤ Δ(Wz)`, `ellAW ℓ p = p + 1 − #Wz(𝔽_p)`. This is
the coefficient hypothesis of the concrete newform representation, for `a = ellAW ℓ`. -/
theorem ellAW_good (ℓ : ℕ) :
    ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → ellAW ℓ p = ellTraceOfFrob Wz' p := by
  intro Wz' hWz' p hp hΔ
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply hΔ
    rw [eq_ecurveZ_of_map hWz', ecurveZ_Δ_eq]
    exact Dvd.dvd.mul_right (by norm_num) _
  exact LFunction_prime_eq_trace (Ecurve ℓ) Wz' 1 (by rw [one_smul]; exact hWz'.symm) hp hΔ (Or.inl hp2)

end ZInQ.Manuscript.RC.Even.KatoLS
