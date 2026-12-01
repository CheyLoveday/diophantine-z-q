import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# App E: the dual cusp form `f*` of the newform of `E/ℚ` has the coefficients of `f`

Kato's Theorem 6.6 is stated for `L_S(f*, χ, r)`, with `f*` the dual cusp form of Kato 6.5
(Astérisque 295, p. 163, PRINTED): "6.5. We introduce the dual cusp form f* of f. Let
f* = Σ_{n≥1} ā_n q^n. Then f* ∈ M_k(X₁(N)) ⊗ ℂ, and f* is an eigen newform of level N."
For the newform `f` of `E/ℚ` the coefficients of `f*` and `f` agree. This file proves it, for
coefficient sequences `a` (of `f`) and `b` (of `E`), with `L(c, s) = LSeries c s`, in two forms.

**(A) Coefficient form** (`…_of_coeff`), from the plain binders
* `hab : ∀ n, n ≠ 0 → a n = b n` (PRINTED, with one reading): BCDT, condition (2) (author-final
  manuscript, p. 3): "The L-function L(E, s) of E equals the L-function L(f, s) for some eigenform f
  of weight 2 and level N(E)", and Milne, Elliptic Curves (EC2), V §4, p. 193: "if Σa(n)n^{−s} and
  Σb(n)n^{−s} are equal as functions of s on some half-plane, then a(n) = b(n) for all n". Reading:
  "equals" means equal as functions on a common half-plane (`ℜ s > 3/2`).
* `hrat : ∀ n, ∃ q : ℚ, b n = q` (PRINTED): EC2, p. 194: "(a) (Rationality) Its coefficients a_n lie
  in ℚ."

**(B) Injectivity form**, with Mathlib's `LSeries.eq_of_LSeries_eventually_eq` in place of EC2,
p. 193, from `hrat` and
* `ha : LSeries.abscissaOfAbsConv a < ⊤` (PRINTED): Kato §6.2, p. 161: "These zeta functions converge
  absolutely when Re(s) > (k + 1)/2" (`ℜ s > 3/2` at `k = 2`);
* `hb : LSeries.abscissaOfAbsConv b < ⊤`: EC2, p. 164, prints the convergence of the Euler product
  for `ℜ(s) > 3/2`; the absolute convergence of `Σ a_n(E) n^{−s}` follows from
  `|a_n| ≤ d(n) n^{1/2}` (an elementary step, not printed);
* `hL`: BCDT (2) under the reading above, on large real `s` (`LSeries_eventuallyEq_of_halfPlane`
  derives it from the half-plane form).

Results (PROVED), in each form:
* `katoNewformCoeff_rat…`: `a n ∈ ℚ` for `n ≠ 0`;
* `katoDualCoeff_eq…`, (i): `conj (a n) = a n` for `n ≠ 0` (complex conjugation fixes `ℚ`);
* `katoTwistTrunc_conj_eq…`, (ii): the `χ`-twisted, `S`-truncated coefficient sequences of `f*` and
  `f` are equal; hence so are their `L`-series (`LSeries_katoTwistTrunc_conj_eq…`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ComplexConjugate

/-- The `χ`-twisted, `S`-truncated coefficient sequence of `c`: `n ↦ χ(n) c(n)` for `n ≠ 0` prime to
every element of `S`, and `0` otherwise (the coefficients of the twisted series with the primes of
`S` removed). -/
def katoTwistTrunc (c χ : ℕ → ℂ) (S : Finset ℕ) : ℕ → ℂ :=
  fun n => if n ≠ 0 ∧ ∀ p ∈ S, ¬ p ∣ n then χ n * c n else 0

section Coeff

variable {a b : ℕ → ℂ} (hab : ∀ n, n ≠ 0 → a n = b n) (hrat : ∀ n, ∃ q : ℚ, b n = q)
include hab hrat

/-- **(A) The coefficients of the newform are rational** (PROVED). -/
theorem katoNewformCoeff_rat_of_coeff {n : ℕ} (hn : n ≠ 0) : ∃ q : ℚ, a n = q := by
  obtain ⟨q, hq⟩ := hrat n
  exact ⟨q, (hab n hn).trans hq⟩

/-- **(A)(i) `ā_n = a_n`** (PROVED: complex conjugation fixes `ℚ`, `map_ratCast`). -/
theorem katoDualCoeff_eq_of_coeff {n : ℕ} (hn : n ≠ 0) : conj (a n) = a n := by
  obtain ⟨q, hq⟩ := katoNewformCoeff_rat_of_coeff hab hrat hn
  rw [hq, map_ratCast]

/-- **(A)(ii) The twisted, truncated coefficient sequences of `f*` and `f` agree** (PROVED). -/
theorem katoTwistTrunc_conj_eq_of_coeff (χ : ℕ → ℂ) (S : Finset ℕ) :
    katoTwistTrunc (fun n => conj (a n)) χ S = katoTwistTrunc a χ S := by
  funext n
  simp only [katoTwistTrunc]
  exact ite_congr rfl (fun h => by rw [katoDualCoeff_eq_of_coeff hab hrat h.1]) (fun _ => rfl)

/-- Hence `L_S(f*, χ, s) = L_S(f, χ, s)` as `L`-series (PROVED). -/
theorem LSeries_katoTwistTrunc_conj_eq_of_coeff (χ : ℕ → ℂ) (S : Finset ℕ) :
    LSeries (katoTwistTrunc (fun n => conj (a n)) χ S) = LSeries (katoTwistTrunc a χ S) := by
  rw [katoTwistTrunc_conj_eq_of_coeff hab hrat χ S]

end Coeff

/-- An identity of Dirichlet series on a right half-plane gives their eventual equality on large
real `s` (PROVED). -/
theorem LSeries_eventuallyEq_of_halfPlane {a b : ℕ → ℂ}
    (h : ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → LSeries a s = LSeries b s) :
    (fun x : ℝ => LSeries a x) =ᶠ[Filter.atTop] fun x => LSeries b x := by
  obtain ⟨σ₀, h⟩ := h
  filter_upwards [Filter.eventually_gt_atTop σ₀] with x hx
  exact h x (by rwa [Complex.ofReal_re])

section Injectivity

variable {a b : ℕ → ℂ} (ha : LSeries.abscissaOfAbsConv a < ⊤)
  (hb : LSeries.abscissaOfAbsConv b < ⊤)
  (hL : (fun x : ℝ => LSeries a x) =ᶠ[Filter.atTop] fun x => LSeries b x)
include ha hb hL

/-- **(B) Equal coefficients** (PROVED: `LSeries.eq_of_LSeries_eventually_eq`). -/
theorem coeff_eq_of_LSeries_eventuallyEq : ∀ n, n ≠ 0 → a n = b n :=
  fun _ hn => LSeries.eq_of_LSeries_eventually_eq ha hb hL hn

variable (hrat : ∀ n, ∃ q : ℚ, b n = q)
include hrat

/-- **(B) The coefficients of the newform are rational** (PROVED). -/
theorem katoNewformCoeff_rat {n : ℕ} (hn : n ≠ 0) : ∃ q : ℚ, a n = q :=
  katoNewformCoeff_rat_of_coeff (coeff_eq_of_LSeries_eventuallyEq ha hb hL) hrat hn

/-- **(B)(i) `ā_n = a_n`** (PROVED). -/
theorem katoDualCoeff_eq {n : ℕ} (hn : n ≠ 0) : conj (a n) = a n :=
  katoDualCoeff_eq_of_coeff (coeff_eq_of_LSeries_eventuallyEq ha hb hL) hrat hn

/-- **(B)(ii) The twisted, truncated coefficient sequences of `f*` and `f` agree** (PROVED). -/
theorem katoTwistTrunc_conj_eq (χ : ℕ → ℂ) (S : Finset ℕ) :
    katoTwistTrunc (fun n => conj (a n)) χ S = katoTwistTrunc a χ S :=
  katoTwistTrunc_conj_eq_of_coeff (coeff_eq_of_LSeries_eventuallyEq ha hb hL) hrat χ S

/-- Hence `L_S(f*, χ, s) = L_S(f, χ, s)` as `L`-series (PROVED). -/
theorem LSeries_katoTwistTrunc_conj_eq (χ : ℕ → ℂ) (S : Finset ℕ) :
    LSeries (katoTwistTrunc (fun n => conj (a n)) χ S) = LSeries (katoTwistTrunc a χ S) :=
  LSeries_katoTwistTrunc_conj_eq_of_coeff (coeff_eq_of_LSeries_eventuallyEq ha hb hL) hrat χ S

end Injectivity

end ZInQ.Manuscript.RC.Even.ExpStar
