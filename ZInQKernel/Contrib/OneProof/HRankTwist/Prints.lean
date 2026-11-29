import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.Newform
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Basic

/-!
# Print rows for the twist route to `hRank`

Four single-print rows, stated as propositions over existing objects. Nothing here asserts
them. The only proof is the specialisation `gzThm73NonTorsionAtConductor_of_atLevel`.

* `GZThm73NonTorsionAtConductor`: Gross–Zagier, *Heegner points and derivatives of L-series*,
  Invent. Math. 84 (1986), 225–320, Theorem (7.3), clause 1), p. 231, under the standing
  assumption printed on pp. 230–231 (the curve's own `q`-series is a newform of weight 2 and
  level equal to the conductor).
* `GZThm73NonTorsionAtLevel`: the same clause in the form proved in Chapter V, §2,
  pp. 309–312 (a newform of weight 2 and any level `N`, the level of the newform).
* `ALThm6Converse`: Atkin–Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160,
  Theorem 6, the sentence beginning "Conversely", p. 157, with every printed conclusion.
* `ALThm4`: the same paper, Theorem 4, p. 150 (strong multiplicity one across levels).

## Objects used

* A newform on `Γ₀(m)` of weight `2k` (Atkin–Lehner's weight `k`, p. 135: "Thus weight `k` is
  dimension `−2k`") is a Tau Ceti `HeckeRing.GL2.Newform m (2 * k)` with trivial nebentypus
  `χ = 1`. That structure is Miyake's primitive form: a nonzero cusp form on `Γ₁(m)` in the
  Petersson complement of the old space, an eigenvector of the Hecke ring at every index prime
  to `m`, normalised by `a₁ = 1`.
* `T_p` (`p ∤ m`) is `heckeTCuspNat`; an eigenvector with eigenvalue `c` satisfies
  `a(pn) = c a(n) − χ(p) p^{w−1} a(n/p)` in weight `w`
  (`heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul`), the printed (3.1), p. 141.
* `U_q` (`q ∣ m`) is `heckeUCuspNat`; `U_q F = c F` iff `a(qn) = c a(n)` for all `n`
  (`heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul`), the printed (3.1).
* `W_Q`: the library has no Atkin–Lehner operator on cusp forms. `IsALWMatrix m Q γ` (added
  here) says that `γ` is one of the printed matrices `(Qx, y; mz, Qw)` of determinant `Q`
  (p. 138, (2.3) on p. 139), and `f | W_Q` is Mathlib's slash `f ∣[2k] γ`.
* `g | R_q = ∑ (n/q) a(n) xⁿ` (p. 155, (6.5)) is not an operator here: "`g | R_q` is a newform
  `h` on `Γ₀(m)`" is read as a newform `h` of level `m` whose `q`-expansion coefficients are
  `(n/q) a_n(g)` for every `n` (a cusp form is determined by its expansion).
* `L(E, s)` and its coefficients `a_n(E)` are Mathlib's `WeierstrassCurve.LSeries` and
  `WeierstrassCurve.LFunction`.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankTwist

open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup HeckeRing.GL2

open scoped ModularForm MatrixGroups

/-- **DEFINITION (added; the library has none)**, the Atkin–Lehner matrices `W_Q` of level `m`,
Math. Ann. 185 (1970), p. 138: "We denote by `W_Q`, `W_Q'`, etc., any matrices in `GL⁺(2, ℤ)` such
that `W_Q = (Qx, y; mz, Qw)` and `det(W_Q) = Q`, `Q ∣ m`, `(Q, m/Q) = 1`", and Lemma 9, p. 139,
(2.3): "`W_{q_i} = (q_i^{a_i} x, y; mz, q_i^{a_i} w)`, `(det W_{q_i} = q_i^{a_i})`, where `x`, `y`,
`z` and `w` are any integers satisfying (2.3)".

`IsALWMatrix m Q γ`: the real matrix underlying `γ` is `(Qx, y; mz, Qw)` for some integers
`x, y, z, w` with `Qx · Qw − y · mz = Q`. The conditions `Q ∣ m` and `(Q, m/Q) = 1` are not part
of the predicate; every use below takes `Q` to be the exact power of a prime dividing `m`, so
they hold. The determinant is positive, so Mathlib's slash by `γ` has no conjugation. -/
def IsALWMatrix (m Q : ℕ) (γ : GL (Fin 2) ℝ) : Prop :=
  ∃ x y z w : ℤ,
    (γ : Matrix (Fin 2) (Fin 2) ℝ) = !![(Q * x : ℝ), (y : ℝ); (m * z : ℝ), (Q * w : ℝ)] ∧
      (Q : ℤ) * x * ((Q : ℤ) * w) - y * ((m : ℤ) * z) = Q

/-- **PRINT**, Gross–Zagier, Invent. Math. 84 (1986), Theorem (7.3), clause 1), p. 231, under
the standing assumption of pp. 230–231. This is a proposition; nothing here asserts it.

Verbatim printed text, pp. 230–231: "Let `E` be an elliptic curve over `ℚ`. The L-function
`L(E, s)` is a Dirichlet series `∑_{n≥1} a_n n^{−s}` defined by an Euler product which determines
the number of points on `E` (mod `p`) for all primes `p` [35]. This product converges in the half
plane `Re(s) > 3/2`, but it is generally conjectured that the function
`f(z) = ∑_{n≥1} a_n e^{2πinz}` is a newform of weight 2 and level equal to the conductor `N` of
`E` [35, 38]. In this case, the function `L*(E, s) = [...] = N^{s/2} (2π)^{−s} Γ(s) L(E, s)` is
entire and satisfies a functional equation (7.1) `L*(E, s) = ±L*(E, 2 − s)`. This conjecture may
be verified for a given curve by a finite computation, and *we will assume it is true for all of
the elliptic curves considered below.*" Theorem (7.3), p. 231: "(7.3) **Theorem.** *Assume that
`L(E, 1) = 0`. Then there is a rational point `P` in `E(ℚ)` such that `L′(E, 1) = α·Ω·⟨P, P⟩`
with `α ∈ ℚ^×`. In particular: 1) If `L′(E, 1) ≠ 0`, then `E(ℚ)` contains elements of infinite
order.* [...]"

Formalized: clause 1), under the standing assumption of p. 231 and the hypothesis
`L(E, 1) = 0` of the theorem. Dictionary: (i) "a newform of weight 2 and level `N`" is a Tau
Ceti `Newform N 2` with `χ = 1`; (ii) "the function `f(z) = ∑ a_n e^{2πinz}` is a newform" is
read as a newform whose `q`-expansion coefficients are `a_n(E)` (`E.LFunction n`) for every
`n ≥ 1`; (iii) `L(E, 1) = 0` and `L′(E, 1) ≠ 0` are read through an entire function `F` equal
to `L(E, s)` on `Re s > 3/2` (unique by the identity theorem; it exists under (ii) by the
printed entireness of `L*`); (iv) "elements of infinite order" is a point of Mathlib's
`E.toAffine.Point` not of finite additive order.

**Not stated faithfully: the conductor.** Neither Mathlib nor the tree defines the conductor
of an elliptic curve over `ℚ` (at `p = 2, 3` it needs the Swan conductor or Ogg's formula with
the Néron special fibre). The level clause "level equal to the conductor `N` of `E`" is
therefore stated relative to a function `cond` supplied by the caller. The proposition is the
printed one exactly when `cond E` is the conductor of `E` for every `E` (or for every `E` to
which it is applied); for any other `cond` it is a different statement, asserted by nothing
here. No surrogate conductor is defined. -/
def GZThm73NonTorsionAtConductor (cond : WeierstrassCurve ℚ → ℕ) : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ (N : ℕ) [NeZero N], N = cond E →
    ∀ f : Newform N 2, f.χ = 1 →
      (∀ n : ℕ, 0 < n → (qExpansion 1 f.toCuspForm).coeff n = ((E.LFunction n : ℤ) : ℂ)) →
      ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) →
        F 1 = 0 → deriv F 1 ≠ 0 → ∃ P : E.toAffine.Point, ¬ IsOfFinAddOrder P

/-- **PRINT**, Gross–Zagier, Invent. Math. 84 (1986), Theorem (7.3), clause 1), in the form
proved in Chapter V, §2, pp. 309–312: a newform of weight 2 and *any* level `N`, the level of
the newform. This is a proposition; nothing here asserts it.

Verbatim printed text. Setting, p. 310, ll. 6–11: "[...] and by Faltings' isogeny theorem any
elliptic curve with `L(E, s) = L(f, s)` is isogenous to `E₀` and hence admits a covering map
`π : X₀(N) → E` (`N` = level of `f`) defined over `ℚ` and sending the cusp `∞` to `0 ∈ E(ℚ)`.
For the rest of this section we suppose given a newform `f` of weight 2 and level `N` and an
elliptic curve `E` over `ℚ` related in this way." Restatement, p. 310, ll. 12–15: "The
assertion of Theorem (7.3) of Chap. I was that, if `L(E, 1)` vanishes, the quotient of
`L′(E, 1)` by the real period of a regular differential of `E/ℚ` is a non-zero rational multiple
of the height of some point in `E(ℚ)`. This implied in particular that `rk E(ℚ) > 0` if
`L′(E, 1) ≠ 0` [...]". Proof, p. 312, ll. 11–15 (table rows counted; the paragraph beginning
"We now show"): "We now show how these results concerning the Birch–Swinnerton-Dyer conjecture
over `K` can be used to prove the statements concerning the same conjecture over `ℚ` stated in
Theorem (7.3) of Chap. I. This theorem is trivial if `L′(E, 1) = 0` (take `P = 0`), so we can
assume `ord_{s=1} L(E, s) = 1`. [...]" and its last sentence: "If we take
`P = P_K + P̄_K ∈ E(ℚ)`, and combine Theorem (2.1) and the last two formulas, we obtain the
desired formula `L′(E, 1) = αΩĥ(P)` with `α ∈ ℚ^×`." Theorem (7.3), p. 231, as quoted for
`GZThm73NonTorsionAtConductor`.

Formalized: clause 1) of (7.3), in the setting of p. 310. Dictionary: (i) "a newform `f` of
weight 2 and level `N`" is a Tau Ceti `Newform N 2` with trivial nebentypus `χ = 1` (a newform
on `Γ₀(N)`; the setting is on `X₀(N)`, p. 310, l. 8). The `χ = 1` of p. 310, ll. 18–19 ("the
trivial character `χ = 1`") is the class-group character of §1, not the nebentypus. `N` is
arbitrary and is the level of `f`; nothing ties it to the conductor. (ii) "related in this way",
`L(E, s) = L(f, s)` (p. 310, l. 7), is read as `a_n(f) = a_n(E)` (`E.LFunction n`) for every
`n ≥ 1`, which is equivalent to equality of the two Dirichlet series on a right half-plane
(uniqueness of Dirichlet coefficients). (iii) The L-series dictionary: `L(E, s)` and its
coefficients are Mathlib's `E.LSeries` and `E.LFunction`. `L(E, 1) = 0` and `L′(E, 1) ≠ 0` are
read through an entire function `F` equal to `E.LSeries` on `Re s > 3/2`. `F` is unique by the
identity theorem; it exists in this setting because `L(E, s) = L(f, s)`. (iv) The conclusion is
the clause-1) consequence, "`E(ℚ)` contains elements of infinite order" (p. 231; "`rk E(ℚ) > 0`
if `L′(E, 1) ≠ 0`", p. 310, l. 15), as a point of `E.toAffine.Point` not of finite additive
order. The main formula of (7.3) and clause 2) are not stated.

It implies `GZThm73NonTorsionAtConductor cond` for every `cond`
(`gzThm73NonTorsionAtConductor_of_atLevel`). -/
def GZThm73NonTorsionAtLevel : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ (N : ℕ) [NeZero N] (f : Newform N 2), f.χ = 1 →
    (∀ n : ℕ, 0 < n → (qExpansion 1 f.toCuspForm).coeff n = ((E.LFunction n : ℤ) : ℂ)) →
    ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) →
      F 1 = 0 → deriv F 1 ≠ 0 → ∃ P : E.toAffine.Point, ¬ IsOfFinAddOrder P

/-- **PROVED**: the any-level form specialises to the conductor form, for every `cond`. -/
theorem gzThm73NonTorsionAtConductor_of_atLevel (h : GZThm73NonTorsionAtLevel)
    (cond : WeierstrassCurve ℚ → ℕ) : GZThm73NonTorsionAtConductor cond :=
  fun E hE N _ _ f hχ hc F hF hL h1 hd => h E hE N f hχ hc F hF hL h1 hd

/-- **PRINT**, Atkin–Lehner, Math. Ann. 185 (1970), Theorem 6, the converse sentence, p. 157,
with the definitions of `R_q` (p. 155, (6.5)) and Lemma 33 (p. 156). This is a proposition;
nothing here asserts it.

Verbatim printed text, p. 157: "**Theorem 6.** *Let `q` be an odd prime, and `f(τ)` a newform
on `Γ₀(m)`, where `q² ∣ m`, and write `f*(τ) = f | R_q`.* [(i)–(iii)] *Conversely, if `g(τ)` is
any newform on `Γ₀(m/q²)` or `Γ₀(m/q)`, where `q² ∥ m`, then `g | R_q` is a newform on `Γ₀(m)`,
with eigenvalues derivable from those of `g(τ)` by Lemma 33 for `T_p` and `U_{q′}` and `W_{q′}`
with `(q, q′) = 1` and `(g | R_q) | U_q = 0`, `(g | R_q) | W_q = (−1/q)(g | R_q)`.*"
Definition, p. 155: "`f | R_q = ∑ (n/q) a(n) xⁿ` (`q` an odd prime)". Lemma 33, p. 156: "*If
`f(τ)` is on `Γ₀(m)`, then `f | R_q`, [...] are also on `Γ₀(m)` provided that `q² ∣ m`, [...]. If
`(p, m) = 1` and `Q′ = q′^{α′} ∥ m`, then for any of these `R_φ` we have (i)
`(f | R_φ) | T_p = φ(p)·(f | T_p) | R_φ`, (ii) `(f | R_φ) | U_{q′} = φ(q′)·(f | U_{q′}) | R_φ`,
(iii) `(f | R_φ) | W_{q′} = φ(Q′)·(f | W_{q′}) | R_φ`, (`φ(Q′) ≠ 0`).*" Here `φ(n) = (n/q)`.

Formalized, for every Atkin–Lehner weight `k ≥ 1` (classical weight `2k`) and both disjuncts
(level `M = m/q²` or `M = m/q`): there is a newform `h` of level `m`, `χ = 1`, with
`a_n(h) = (n/q) a_n(g)` for all `n` (C1, "`g | R_q` is a newform on `Γ₀(m)`"), and
* C2 (Lemma 33 (i)): for every prime `p ∤ m`, `T_p g = c g` implies `T_p h = (p/q) c h`;
* C3 (Lemma 33 (ii)): for every prime `q′ ∣ m`, `q′ ≠ q`, `U_{q′} g = c g` implies
  `U_{q′} h = (q′/q) c h`;
* C4 (Lemma 33 (iii)): for every prime `q′ ∣ m`, `q′ ≠ q`, with `Q′ = q′^{v_{q′}(m)}`: if `g` is
  multiplied by `c` under every `W_{Q′}` of level `m`, then `h` is multiplied by `(Q′/q) c`;
* C5: `U_q h = 0`;
* C6: `h | W_q = (−1/q) h` for every `W_{q²}` of level `m`.

Dictionary: (i) newform on `Γ₀(·)` = Tau Ceti `Newform · (2 * k)` with `χ = 1`; the printed
newform (p. 145, "any one of the forms `F_i(τ)`" of an eigenbasis of `C⁺(m)`, normalised by
(4.1), p. 146, `a(1) = 1`) agrees with it through the identification of `C⁺(m)` with the `χ = 1`
part of the Petersson complement of the `Γ₁` old space; (ii) `T_p`, `U_{q′}` as in the module
header, both with the printed normalisation (3.1); (iii) the slash: printed
`f | L = (ad − bc)^k (cτ + d)^{−2k} f(Lτ)` (p. 135), Mathlib's weight-`2k` slash is
`det^{2k−1} (cτ + d)^{−2k} f(Lτ)`, so a printed `W_Q`-eigenvalue `ε` is the Mathlib eigenvalue
`Q^{k−1} ε`: C6 carries the factor `(q²)^{k−1}`; in C4 the factor `Q′^{k−1}` occurs on both
sides and cancels; (iv) the binder `q′ ∣ M` in C3 follows from `q′ ∣ m` and `q′ ≠ q`, and is
present only to form `U_{q′}` at level `M`.

**Level-transfer item (C4).** Lemma 33 takes a form "on `Γ₀(m)`" and the operator `W_{q′}` of
level `m`; `g` is a newform on `Γ₀(M)` and enters as a form on `Γ₀(m)`. C4 therefore states the
hypothesis on `g` with the level-`m` matrices. A reader comparing it with `g`'s own Atkin–Lehner
eigenvalue (level `M`) needs: `v_{q′}(M) = v_{q′}(m)` (as `q′ ≠ q`), and every level-`m` matrix
`(Q′x, y; mz, Q′w)` is a level-`M` one, with `z` replaced by `(m/M) z`. This transfer is not
proved here. -/
def ALThm6Converse : Prop :=
  ∀ (k : ℤ), 1 ≤ k → ∀ (q : ℕ) (hq : q.Prime), q ≠ 2 →
    ∀ (m : ℕ) [NeZero m] (hq2 : q ^ 2 ∣ m), ¬ q ^ 3 ∣ m →
    ∀ (M : ℕ) [NeZero M], (M * q ^ 2 = m ∨ M * q = m) →
    ∀ g : Newform M (2 * k), g.χ = 1 →
    ∃ h : Newform m (2 * k), h.χ = 1 ∧
      -- C1: `g | R_q` is the newform `h` on `Γ₀(m)`
      (∀ n : ℕ, (qExpansion 1 h.toCuspForm).coeff n =
        ((jacobiSym n q : ℤ) : ℂ) * (qExpansion 1 g.toCuspForm).coeff n) ∧
      -- C2: Lemma 33 (i), `T_p` for `p ∤ m`
      (∀ (p : ℕ) (hp : p.Prime), p.Coprime m → ∀ c : ℂ,
        heckeTCuspNat (2 * k) p (_hn := ⟨hp.ne_zero⟩) g.toCuspForm = c • g.toCuspForm →
        heckeTCuspNat (2 * k) p (_hn := ⟨hp.ne_zero⟩) h.toCuspForm =
          (((jacobiSym p q : ℤ) : ℂ) * c) • h.toCuspForm) ∧
      -- C3: Lemma 33 (ii), `U_{q′}` for `q′ ∣ m`, `q′ ≠ q`
      (∀ (q' : ℕ) (hq' : q'.Prime) (hq'm : q' ∣ m) (hq'M : q' ∣ M), q' ≠ q → ∀ c : ℂ,
        heckeUCuspNat (2 * k) q' hq' hq'M g.toCuspForm = c • g.toCuspForm →
        heckeUCuspNat (2 * k) q' hq' hq'm h.toCuspForm =
          (((jacobiSym q' q : ℤ) : ℂ) * c) • h.toCuspForm) ∧
      -- C4: Lemma 33 (iii), `W_{q′}` for `q′ ∣ m`, `q′ ≠ q`, `Q′ = q′^{v_{q′}(m)}`
      (∀ q' : ℕ, q'.Prime → q' ∣ m → q' ≠ q → ∀ c : ℂ,
        (∀ γ : GL (Fin 2) ℝ, IsALWMatrix m (q' ^ m.factorization q') γ →
          ⇑g.toCuspForm ∣[2 * k] γ = c • ⇑g.toCuspForm) →
        ∀ γ : GL (Fin 2) ℝ, IsALWMatrix m (q' ^ m.factorization q') γ →
          ⇑h.toCuspForm ∣[2 * k] γ =
            (((jacobiSym ((q' ^ m.factorization q' : ℕ) : ℤ) q : ℤ) : ℂ) * c) •
              ⇑h.toCuspForm) ∧
      -- C5: `(g | R_q) | U_q = 0`
      heckeUCuspNat (2 * k) q hq ((dvd_pow_self q two_ne_zero).trans hq2) h.toCuspForm = 0 ∧
      -- C6: `(g | R_q) | W_q = (−1/q)(g | R_q)`, Mathlib slash normalisation
      (∀ γ : GL (Fin 2) ℝ, IsALWMatrix m (q ^ 2) γ →
        ⇑h.toCuspForm ∣[2 * k] γ =
          ((((q ^ 2 : ℕ) : ℂ) ^ (k - 1)) * ((jacobiSym (-1) q : ℤ) : ℂ)) • ⇑h.toCuspForm)

/-- **PRINT**, Atkin–Lehner, Math. Ann. 185 (1970), Theorem 4, p. 150. This is a proposition;
nothing here asserts it.

Verbatim printed text, p. 150: "**Theorem 4.** *If `g₁(τ)` is a newform on `Γ₀(m₁)`, and
`g₂(τ)` is a newform on `Γ₀(m₂)`, then `g₁(τ)` and `g₂(τ)` have distinct eigenvalues with respect
to an infinity of the operators `T_p` for `(p, m₁m₂) = 1`, or else `g₁(τ) ≡ g₂(τ)` and
`m₁ = m₂`.*"

Formalized, for every Atkin–Lehner weight `k ≥ 1` (classical weight `2k`, the same for both
forms, as fixed once for all on p. 135) and arbitrary levels `m₁`, `m₂`: either the set of
primes `p` with `(p, m₁m₂) = 1` at which the `T_p`-eigenvalues of `g₁` and `g₂` differ is
infinite, or `m₁ = m₂` and `g₁`, `g₂` are the same function on the upper half-plane. Nothing
assumes `m₁ = m₂` or agreement at all primes. Dictionary: (i) newform on `Γ₀(mᵢ)` = Tau Ceti
`Newform mᵢ (2 * k)` with `χ = 1` (as for `ALThm6Converse`); (ii) "distinct eigenvalues with
respect to `T_p`" is read as: whenever `T_p g₁ = c₁ g₁` and `T_p g₂ = c₂ g₂`, `c₁ ≠ c₂`, with
`T_p = heckeTCuspNat` at the level of each form (the printed `T_p` is level-free on
`q`-expansions, (3.1) and the note on p. 145; each newform is a `T_p`-eigenvector,
`EigenformAwayFromLevel.heckeTCuspNat_eq_eigenvalue_smul`); (iii) `g₁ ≡ g₂` is equality of the
underlying functions. -/
def ALThm4 : Prop :=
  ∀ (k : ℤ), 1 ≤ k → ∀ (m₁ : ℕ) [NeZero m₁] (m₂ : ℕ) [NeZero m₂]
    (g₁ : Newform m₁ (2 * k)) (g₂ : Newform m₂ (2 * k)), g₁.χ = 1 → g₂.χ = 1 →
    {p : ℕ | ∃ hp : p.Prime, p.Coprime (m₁ * m₂) ∧ ∀ c₁ c₂ : ℂ,
        heckeTCuspNat (2 * k) p (_hn := ⟨hp.ne_zero⟩) g₁.toCuspForm = c₁ • g₁.toCuspForm →
        heckeTCuspNat (2 * k) p (_hn := ⟨hp.ne_zero⟩) g₂.toCuspForm = c₂ • g₂.toCuspForm →
        c₁ ≠ c₂}.Infinite ∨
      (m₁ = m₂ ∧ ⇑g₁.toCuspForm = ⇑g₂.toCuspForm)

end ZInQ.Manuscript.PoleS12.HRankTwist
