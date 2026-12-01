import ZInQKernel.Contrib.OneProof.Ms7E21.Dictionary
import ZInQKernel.Contrib.OneProof.RC.GlueSweep.AnaLevel
import ZInQKernel.RouteK.Rank.LFunctionCd

/-!
# `a_p ∈ {0, ±1}` at the primes of the level, by comparing Euler factors

For a newform `f : Newform N 2` of a Weierstrass curve `A` over `ℚ` (`IsNewformOf A f`: trivial
character and `a_n(f) = a_n(A)` for **every** `n ≥ 1`, where `a_n(A)` are the coefficients of
Mathlib's `L(A, s)`), and a prime `p ∣ N`:

1. *Newform side.* `f` is a `U_p`-eigenform with eigenvalue `a_p(f)`, and the character term of its
   prime-power recurrence vanishes at `p ∣ N`, so `a_{p²}(f) = a_p(f)²`
   (`GlueSweep.Ana.newform_coeff_prime_sq_of_dvd`).
2. *Curve side.* Mathlib's local polynomial of `A` at `p` is computed on the minimal model over
   `ℤ_p`: `1 - a T + p T²` at good reduction (the residue field has `p` elements), and `1 - T`,
   `1 + T` or `1` otherwise. So either `a_{p²}(A) = a_p(A)² - p`, or `a_p(A) ∈ {0, ±1}`
   (`lfunction_prime_sq_or_bad`).
3. Through the coefficient identification at `n = p` and `n = p²`, the first alternative gives
   `p = 0`. Hence the minimal model has bad reduction at `p`, and `a_p(f) = a_p(A) ∈ {0, ±1}`
   (`nfCoeff_bad_of_isNewformOf`).

This is the statement `NewformBadCoefficient` at the level where the Waldspurger dictionary
consumes it: for the newforms of Weierstrass curves (`NewformBadCoefficientCurve`), with no
appeal to the theory of newforms at the primes of the level beyond the `U_p` eigen-relation.
All results here are PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E26

open ZInQ.Manuscript.RC HeckeRing.GL2 IsDedekindDomain Rat.HeightOneSpectrum

/-! ### The curve side at one prime -/

/-- The coefficient of `T²` in Mathlib's local polynomial at good reduction is the size of the
residue field, and at bad reduction the coefficient of `T` is `0` or `±1` (PROVED). -/
theorem localPolynomial_coeff_cases (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    ((W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)).coeff 2 =
        (natGenerator v : ℤ) ∨
      ((W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)).coeff 1 =
        0 ∨
      ((W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)).coeff 1 =
        -1 ∨
      ((W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)).coeff 1 =
        1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · left
    simp [Polynomial.coeff_one, ZInQ.Literature.natCard_residueField v]
  · right; right; left
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · right; right; right
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · right; left
    simp [Polynomial.coeff_one]

/-- **The curve side at a prime `p`** (PROVED): the coefficients of Mathlib's `L(W, s)` satisfy
`a_{p²} = a_p² - p` (good reduction of the minimal model at `p`), or `a_p ∈ {0, ±1}` (bad
reduction). -/
theorem lfunction_prime_sq_or_bad (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    W.LFunction (natGenerator v ^ 2) = W.LFunction (natGenerator v) ^ 2 - natGenerator v ∨
      W.LFunction (natGenerator v) = 0 ∨ W.LFunction (natGenerator v) = 1 ∨
        W.LFunction (natGenerator v) = -1 := by
  set P := (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)
    with hPdef
  have hP0 : P.coeff 0 = 1 := TwistDictionary.localPolynomial_coeff_zero _
  have hL1 : W.LFunction (natGenerator v) = -P.coeff 1 := by
    rw [← pow_one (natGenerator v), TwistDictionary.LFunction_prime_pow W v 1]
    exact ZInQ.Literature.coeff_one_invOfUnit P hP0
  have hL2 : W.LFunction (natGenerator v ^ 2) = P.coeff 1 ^ 2 - P.coeff 2 := by
    rw [TwistDictionary.LFunction_prime_pow W v 2]
    exact TwistDictionary.coeff_two_invOfUnit_eq_sq_sub P hP0
  rw [hL1, hL2]
  rcases localPolynomial_coeff_cases W v with h | h | h | h
  · left
    rw [h]
    ring
  · right; left
    rw [h]
    simp
  · right; right; left
    rw [h]
    simp
  · right; right; right
    rw [h]

/-! ### The comparison -/

/-- **`a_p ∈ {0, ±1}` at a prime of the level, for the newform of a curve** (PROVED): if
`IsNewformOf A f` and `p ∣ N`, the `U_p` relation `a_{p²}(f) = a_p(f)²` excludes the good-reduction
alternative `a_{p²}(A) = a_p(A)² - p`, so `a_p(f) = a_p(A) ∈ {0, ±1}`. -/
theorem nfCoeff_bad_of_isNewformOf {A : WeierstrassCurve ℚ} {N : ℕ} [NeZero N]
    {f : Newform N 2} (hf : PrintsAnalytic.IsNewformOf A f) {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) :
    PrintsAnalytic.nfCoeff f p = 0 ∨ PrintsAnalytic.nfCoeff f p = 1 ∨
      PrintsAnalytic.nfCoeff f p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := ZInQ.Literature.exists_natGenerator_eq p
  have hrec := GlueSweep.Ana.newform_coeff_prime_sq_of_dvd f hp hpN
  rw [hf.2 p hp.pos, hf.2 (p ^ 2) (pow_pos hp.pos 2)] at hrec
  rw [hf.2 p hp.pos]
  simp only [PrintsAnalytic.lcoeff] at hrec ⊢
  rcases lfunction_prime_sq_or_bad A v with h | h | h | h <;> rw [hv] at h
  · exfalso
    rw [h] at hrec
    push_cast at hrec
    have hp0 : (p : ℂ) = 0 := by linear_combination -hrec
    exact hp.ne_zero (by exact_mod_cast hp0)
  · left
    rw [h]
    simp
  · right; left
    rw [h]
    simp
  · right; right
    rw [h]
    simp

/-- **The minimal model has bad reduction at every prime of the level** (PROVED), in the form
used above: at `p ∣ N` the good-reduction relation `a_{p²}(A) = a_p(A)² - p` fails. -/
theorem lfunction_prime_sq_ne_of_isNewformOf {A : WeierstrassCurve ℚ} {N : ℕ} [NeZero N]
    {f : Newform N 2} (hf : PrintsAnalytic.IsNewformOf A f) {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) : A.LFunction (p ^ 2) ≠ A.LFunction p ^ 2 - p := by
  intro h
  have hrec := GlueSweep.Ana.newform_coeff_prime_sq_of_dvd f hp hpN
  rw [hf.2 p hp.pos, hf.2 (p ^ 2) (pow_pos hp.pos 2)] at hrec
  simp only [PrintsAnalytic.lcoeff] at hrec
  rw [h] at hrec
  push_cast at hrec
  have hp0 : (p : ℂ) = 0 := by linear_combination -hrec
  exact hp.ne_zero (by exact_mod_cast hp0)

/-- `a_{p^e} = a_p^e` at a prime of the level, for the newform of a curve (PROVED; the `U_p`
relation `a(p n) = a_p a(n)`). -/
theorem nfCoeff_prime_pow_of_dvd {N : ℕ} [NeZero N] (f : Newform N 2) {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) (e : ℕ) : PrintsAnalytic.nfCoeff f (p ^ e) = PrintsAnalytic.nfCoeff f p ^ e := by
  have hU : ∀ n : ℕ, PrintsAnalytic.nfCoeff f (p * n) =
      PrintsAnalytic.nfCoeff f p * PrintsAnalytic.nfCoeff f n :=
    (heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul 2 hp hpN _).mp
      (f.heckeUCuspNat_eq_qExpansion_coeff_smul hp hpN)
  induction e with
  | zero =>
    have h1 : PrintsAnalytic.nfCoeff f 1 = 1 := f.isNorm
    simpa using h1
  | succ e ih => rw [pow_succ, mul_comm, hU, ih, pow_succ, mul_comm]

/-! ### The row at the level the dictionary consumes it -/

/-- `a_p ∈ {0, ±1}` at `p ∣ N` for the newform of a Weierstrass curve over `ℚ`: the statement
`NewformBadCoefficient` restricted to the newforms the Waldspurger dictionary applies it to. -/
def NewformBadCoefficientCurve : Prop :=
  ∀ (A : WeierstrassCurve ℚ) (N : ℕ) [NeZero N] (f : Newform N 2),
    PrintsAnalytic.IsNewformOf A f → ∀ p ∈ N.primeFactors,
      PrintsAnalytic.nfCoeff f p = 0 ∨ PrintsAnalytic.nfCoeff f p = 1 ∨
        PrintsAnalytic.nfCoeff f p = -1

/-- **`NewformBadCoefficient` for the newforms of curves, from the comparison of Euler factors**
(PROVED). -/
theorem newformBadCoefficient_of_comparison : NewformBadCoefficientCurve :=
  fun _ _ _ _ hf _ hp =>
    nfCoeff_bad_of_isNewformOf hf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)

/-- The all-newform row implies the curve row (PROVED): the curve row is a restriction. -/
theorem newformBadCoefficientCurve_of_newformBadCoefficient (h : Ms7E21.NewformBadCoefficient) :
    NewformBadCoefficientCurve :=
  fun _ N _ f hf p hp => h N f hf.1 p hp

end ZInQ.Contrib.OneProof.Ms7Mx.E26
