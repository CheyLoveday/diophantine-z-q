import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces

/-!
# hRank V1, Phase 1, package P-Coef: every coefficient from the prime coefficients

This file proves `coefOfPrimeAgreement_holds : LFunctionEulerQ → CoefOfPrimeAgreement`, the
P-Coef output of the Phase 1 split (`HRankV1/Interfaces.lean`, section "P-Coef: coefficients
from primes"). Let `g` be a newform of weight 2, level `M` and trivial character, and `E/ℚ` an
elliptic curve with a minimal equation at every prime whose bad primes are exactly the primes
dividing `M`. If `a_p(g) = a_p(E)` at every prime `p`, then `a_n(g) = a_n(E)` for every `n ≥ 1`.
Here `a_n(g)` is `coeffN g n` (period-one `q`-expansion coefficient) and `a_n(E)` is Mathlib's
`E.LFunction n`.

## Inputs

* `g` side: R5, the print row `ALThm3` (Atkin–Lehner, *Hecke operators on `Γ₀(m)`*,
  Math. Ann. 185 (1970), Theorem 3, p. 147; stated in `HRankTwist/LocalPrints.lean`). At
  Atkin–Lehner weight `k = 1` (classical weight 2) it gives (i)′ `a(np) − a(n)a(p) + p·a(n/p) = 0`
  for primes `p ∤ M` and (ii)′ `a(nq) − a(n)a(q) = 0` for primes `q ∣ M`, for `n ≥ 1`, with
  `a(n/p) = 0` when `p ∤ n`. With `a(1) = 1` (`Newform.isNorm`) this is all the `g` side uses.
* `E` side: `LFunctionEulerQ` (P-E, G2): `E.LFunction` is multiplicative, and
  `a_{p^{r+2}} = a_p·a_{p^{r+1}} − p·a_{p^r}` at good `p`, `a_{p^{r+2}} = a_p·a_{p^{r+1}}` at bad
  `p`.

## Proof

1. At each prime `p` both sequences satisfy the same two-term recursion on the powers of `p`,
   with constant `c_p = p` if `p ∤ M` and `c_p = 0` if `p ∣ M` (on the `E` side through the
   hypothesis `q ∣ M ↔ ¬ (good reduction at q)`). With `a(1) = 1 = a_1(E)` and
   `a(p) = a_p(E)`, a two-step induction gives `a(p^r) = a_{p^r}(E)` (`Coef.eq_pow_of_rec`).
2. On the `g` side the rule `a(np) = a(n)a(p) − c_p·a(n/p)` gives `a(m·p^r) = a(m)·a(p^r)` for
   `m ≥ 1` with `p ∤ m` (`Coef.mul_pow_of_rec`).
3. Strong induction on `n` (`Coef.eq_of_prime_pow`): write `n = p^e·m` with `p` the smallest
   prime factor of `n`, `p ∤ m`, `e ≥ 1`; then `a(n) = a(m)·a(p^e)` by step 2,
   `a_n(E) = a_m(E)·a_{p^e}(E)` by multiplicativity, and `m < n`.

The generic lemmas take sequences `ℕ → ℂ` as data; `Coef.rec_inhabited` exhibits a concrete
sequence satisfying their hypotheses.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

open ZInQ.Manuscript.PoleS12.HRankTwist.Local HeckeRing.GL2

namespace Coef

/-- **Prime powers from a two-term recursion.** Two sequences `a b : ℕ → ℂ` agree on every power
of `p`. Hypotheses: `h1 : a 1 = b 1`; `hap : a p = b p`; `ha`, `hb`: for every `r`,
`x (p ^ (r + 2)) = x p * x (p ^ (r + 1)) - c * x (p ^ r)` for `x = a` and `x = b`, with the same
constant `c`. (Step 1 of the module proof.) -/
theorem eq_pow_of_rec {a b : ℕ → ℂ} {p : ℕ} {c : ℂ} (h1 : a 1 = b 1) (hap : a p = b p)
    (ha : ∀ r : ℕ, a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c * a (p ^ r))
    (hb : ∀ r : ℕ, b (p ^ (r + 2)) = b p * b (p ^ (r + 1)) - c * b (p ^ r)) :
    ∀ r : ℕ, a (p ^ r) = b (p ^ r) := by
  have key : ∀ r : ℕ, a (p ^ r) = b (p ^ r) ∧ a (p ^ (r + 1)) = b (p ^ (r + 1)) := by
    intro r
    induction r with
    | zero => exact ⟨by simpa using h1, by simpa using hap⟩
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      rw [show r + 1 + 1 = r + 2 from rfl, ha r, hb r, ih.1, ih.2, hap]
  exact fun r => (key r).1

/-- **The two-term recursion from the `n · p` rule.** Hypotheses: `hp : p.Prime`; `hrec`: for
every `n ≥ 1`, `a (n * p) = a n * a p - c * (if p ∣ n then a (n / p) else 0)` (the shape of
Atkin–Lehner, Math. Ann. 185 (1970), Thm 3 (i)′/(ii)′, p. 147). Conclusion: for every `r`,
`a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c * a (p ^ r)` (the rule at `n = p ^ (r + 1)`). -/
theorem pow_rec_of_rec {a : ℕ → ℂ} {p : ℕ} {c : ℂ} (hp : p.Prime)
    (hrec : ∀ n : ℕ, 1 ≤ n → a (n * p) = a n * a p - c * (if p ∣ n then a (n / p) else 0)) :
    ∀ r : ℕ, a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c * a (p ^ r) := by
  intro r
  have hdvd : p ∣ p ^ (r + 1) := dvd_pow_self p (Nat.succ_ne_zero r)
  have hdiv : p ^ (r + 1) / p = p ^ r := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hmul : p ^ (r + 1) * p = p ^ (r + 2) := by ring
  have h := hrec (p ^ (r + 1)) (Nat.one_le_pow _ _ hp.pos)
  rw [ite_eq_left hdvd, hdiv, hmul] at h
  rw [h]
  ring

/-- **The part prime to `p` splits off.** `a (m * p ^ r) = a m * a (p ^ r)` for every `r`.
Hypotheses: `hp : p.Prime`; `h1 : a 1 = 1`; `hrec`: the `n · p` rule of `pow_rec_of_rec`;
`hm : 1 ≤ m`; `hpm : ¬ p ∣ m`. (Step 2 of the module proof.) -/
theorem mul_pow_of_rec {a : ℕ → ℂ} {p : ℕ} {c : ℂ} (hp : p.Prime) (h1 : a 1 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n → a (n * p) = a n * a p - c * (if p ∣ n then a (n / p) else 0))
    {m : ℕ} (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    ∀ r : ℕ, a (m * p ^ r) = a m * a (p ^ r) := by
  have hpow := pow_rec_of_rec hp hrec
  have key : ∀ r : ℕ, a (m * p ^ r) = a m * a (p ^ r) ∧
      a (m * p ^ (r + 1)) = a m * a (p ^ (r + 1)) := by
    intro r
    induction r with
    | zero =>
      have h := hrec m hm
      rw [ite_eq_right hpm, mul_zero, sub_zero] at h
      exact ⟨by simp [h1], by simpa using h⟩
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      have hpos : 1 ≤ m * p ^ (r + 1) :=
        Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 hm)
          (pow_ne_zero _ hp.ne_zero))
      have hdvd : p ∣ m * p ^ (r + 1) := (dvd_pow_self p (Nat.succ_ne_zero r)).mul_left m
      have hdiv : m * p ^ (r + 1) / p = m * p ^ r := by
        rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
      have hmul : m * p ^ (r + 1) * p = m * p ^ (r + 1 + 1) := by ring
      have h := hrec (m * p ^ (r + 1)) hpos
      rw [ite_eq_left hdvd, hdiv, hmul, ih.1, ih.2] at h
      rw [h, show r + 1 + 1 = r + 2 from rfl, hpow r]
      ring
  exact fun r => (key r).1

/-- **Peeling off prime powers.** `a n = b n` for every `n > 0`. Hypotheses: `ha1 : a 1 = 1`;
`hb1 : b 1 = 1`; `hpow`: `a (p ^ r) = b (p ^ r)` for every prime `p` and every `r`; `ha`:
`a (m * p ^ r) = a m * a (p ^ r)` for every prime `p`, `m ≥ 1` with `p ∤ m` and every `r`; `hb`:
`b (m * n) = b m * b n` for coprime `m`, `n`. (Step 3 of the module proof.) -/
theorem eq_of_prime_pow {a b : ℕ → ℂ} (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (hpow : ∀ p : ℕ, p.Prime → ∀ r : ℕ, a (p ^ r) = b (p ^ r))
    (ha : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 1 ≤ m → ¬ p ∣ m → ∀ r : ℕ,
      a (m * p ^ r) = a m * a (p ^ r))
    (hb : ∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n) :
    ∀ n : ℕ, 0 < n → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · obtain rfl : n = 1 := by omega
      rw [ha1, hb1]
    · obtain ⟨p, hp, hpn⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ n :=
        ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
      obtain ⟨e, m, hpm, hnm⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hnm
        omega
      have he0 : e ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hnm
        exact hpm (hnm ▸ hpn)
      have hmlt : m < n := by
        rw [hnm]
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ e * m :=
            Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow he0 hp.one_lt) (Nat.pos_of_ne_zero hm0)
      have hcop : m.Coprime (p ^ e) :=
        (((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).pow_left e).symm
      rw [hnm, mul_comm, ha p hp m (Nat.one_le_iff_ne_zero.2 hm0) hpm e, hb m (p ^ e) hcop,
        ih m hmlt (Nat.pos_of_ne_zero hm0), hpow p hp e]

/-- **Inhabitant check** for the data-carrying binders of the generic lemmas above: the constant
sequence `1 : ℕ → ℂ` has value `1` at `1`, satisfies the `n · p` rule at the prime `p = 2` with
`c = 0`, the two-term recursion on the powers of `2` with `c = 0`, and is multiplicative on
coprime arguments. No hypotheses. -/
theorem rec_inhabited :
    ∃ a : ℕ → ℂ, a 1 = 1 ∧ Nat.Prime 2 ∧
      (∀ n : ℕ, 1 ≤ n → a (n * 2) = a n * a 2 - 0 * (if 2 ∣ n then a (n / 2) else 0)) ∧
      (∀ r : ℕ, a (2 ^ (r + 2)) = a 2 * a (2 ^ (r + 1)) - 0 * a (2 ^ r)) ∧
      (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) :=
  ⟨fun _ => 1, rfl, Nat.prime_two, fun _ _ => by simp, fun _ => by simp, fun _ _ _ => by simp⟩

/-- **R5 (i)′ at weight 2.** Atkin–Lehner, Math. Ann. 185 (1970), Thm 3 (i)′, p. 147, read
through `ALThm3` at `k = 1`: `a(np) = a(n)a(p) − p·a(n/p)` (with `a(n/p) = 0` if `p ∤ n`).
Hypotheses: `hAL : ALThm3`; `g` a newform of level `M` (`NeZero M`) and weight 2;
`hχ : g.χ = 1`; `hp : p.Prime`; `hpM : ¬ p ∣ M`; `hn : 1 ≤ n`. -/
theorem coeffN_mul_prime_of_not_dvd (hAL : ALThm3) {M : ℕ} [NeZero M] (g : Newform M 2)
    (hχ : g.χ = 1) {p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (n : ℕ) (hn : 1 ≤ n) :
    coeffN g (n * p) =
      coeffN g n * coeffN g p - (p : ℂ) * (if p ∣ n then coeffN g (n / p) else 0) := by
  have h : coeffN g (n * p) - coeffN g n * coeffN g p +
      (p : ℂ) ^ (2 * (1 : ℤ) - 1) * (if p ∣ n then coeffN g (n / p) else 0) = 0 :=
    ((hAL 1 le_rfl M g hχ).1 p hp ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM)).2 n hn
  have hpow : (p : ℂ) ^ (2 * (1 : ℤ) - 1) = p := by norm_num
  rw [hpow] at h
  linear_combination h

/-- **R5 (ii)′ at weight 2.** Atkin–Lehner, Math. Ann. 185 (1970), Thm 3 (ii)′, p. 147, read
through `ALThm3` at `k = 1`: `a(nq) = a(n)a(q)`. Hypotheses: `hAL : ALThm3`; `g` a newform of
level `M` (`NeZero M`) and weight 2; `hχ : g.χ = 1`; `hq : q.Prime`; `hqM : q ∣ M`;
`hn : 1 ≤ n`. -/
theorem coeffN_mul_prime_of_dvd (hAL : ALThm3) {M : ℕ} [NeZero M] (g : Newform M 2)
    (hχ : g.χ = 1) {q : ℕ} (hq : q.Prime) (hqM : q ∣ M) (n : ℕ) (hn : 1 ≤ n) :
    coeffN g (n * q) = coeffN g n * coeffN g q := by
  have h : coeffN g (n * q) - coeffN g n * coeffN g q = 0 :=
    ((hAL 1 le_rfl M g hχ).2 q hq hqM).2.2.2 n hn
  linear_combination h

end Coef

/-- **P-Coef.** `LFunctionEulerQ → CoefOfPrimeAgreement` (`HRankV1/Interfaces.lean`).
Hypothesis: `LFunctionEulerQ` (P-E, G2). The hypotheses inside `CoefOfPrimeAgreement` are, in
order: `ALThm3` (R5, Atkin–Lehner, Math. Ann. 185 (1970), Thm 3, p. 147); a level `M` with
`NeZero M` and a newform `g : Newform M 2`; `g.χ = 1`; `E : WeierstrassCurve ℚ` with
`E.IsElliptic`; a minimal equation over `ℤ_q` at every prime `q`; `q ∣ M` iff `E` does not have
good reduction at `q`, for every prime `q`; `coeffN g p = E.LFunction p` at every prime `p`; and
`0 < n`. Conclusion: `coeffN g n = E.LFunction n`. -/
theorem coefOfPrimeAgreement_holds : LFunctionEulerQ → CoefOfPrimeAgreement := by
  intro hEul hAL M _ g hχ E _ hmin hbad hprime
  obtain ⟨hmult, hrecE⟩ := hEul E hmin
  have hrecG : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 1 ≤ n →
      coeffN g (n * p) = coeffN g n * coeffN g p -
        (if p ∣ M then 0 else (p : ℂ)) * (if p ∣ n then coeffN g (n / p) else 0) := by
    intro p hp n hn
    by_cases hpM : p ∣ M
    · rw [ite_eq_left hpM, zero_mul, sub_zero]
      exact Coef.coeffN_mul_prime_of_dvd hAL g hχ hp hpM n hn
    · rw [ite_eq_right hpM]
      exact Coef.coeffN_mul_prime_of_not_dvd hAL g hχ hp hpM n hn
  have hrecE' : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
      ((E.LFunction (p ^ (r + 2)) : ℤ) : ℂ) =
        ((E.LFunction p : ℤ) : ℂ) * ((E.LFunction (p ^ (r + 1)) : ℤ) : ℂ) -
          (if p ∣ M then 0 else (p : ℂ)) * ((E.LFunction (p ^ r) : ℤ) : ℂ) := by
    intro p hp r
    have hfact : Fact p.Prime := ⟨hp⟩
    have hC := congrArg (fun x : ℤ => (x : ℂ)) (hrecE p r)
    by_cases hpM : p ∣ M
    · have hgood : ¬ (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] := (hbad p hfact).1 hpM
      rw [ite_eq_right hgood] at hC
      rw [ite_eq_left hpM]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_zero] at hC
      linear_combination hC
    · have hgood : (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] := by
        by_contra hg
        exact hpM ((hbad p hfact).2 hg)
      rw [ite_eq_left hgood] at hC
      rw [ite_eq_right hpM]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hC
      linear_combination hC
  have hb1 : ((E.LFunction 1 : ℤ) : ℂ) = 1 := by
    rw [hmult.map_one, Int.cast_one]
  refine Coef.eq_of_prime_pow (a := fun n => coeffN g n)
    (b := fun n => ((E.LFunction n : ℤ) : ℂ)) g.isNorm hb1 ?_ ?_ ?_
  · intro p hp
    exact Coef.eq_pow_of_rec (a := fun n => coeffN g n)
      (b := fun n => ((E.LFunction n : ℤ) : ℂ)) (c := if p ∣ M then 0 else (p : ℂ))
      (g.isNorm.trans hb1.symm) (hprime p hp)
      (Coef.pow_rec_of_rec (a := fun n => coeffN g n) hp (hrecG p hp)) (hrecE' p hp)
  · intro p hp m hm hpm
    exact Coef.mul_pow_of_rec (a := fun n => coeffN g n) hp g.isNorm (hrecG p hp) hm hpm
  · intro m n hmn
    show ((E.LFunction (m * n) : ℤ) : ℂ) = ((E.LFunction m : ℤ) : ℂ) * ((E.LFunction n : ℤ) : ℂ)
    rw [hmult.map_mul_of_coprime hmn, Int.cast_mul]

end ZInQ.Manuscript.PoleS12.HRankV1
