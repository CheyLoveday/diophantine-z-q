import ZInQKernel.Contrib.OneProof.Ms7E19.Arith
import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Prints

/-!
# The negative case of BFH clause (ii): the two printed leaves

The tree's `Nonvanishing.BFHNonvanishing` is clause (ii) of the Theorem of Bump–Friedberg–Hoffstein
(Invent. Math. 102 (1990), pp. 543–544) for a modular elliptic curve. The print proves it only
for sign `ε = +1` (§§1–9, pp. 545–617; §9 assumes the sign is `+1`, p. 614); the case `ε = -1` is
the one-sentence reduction of p. 544, "In the proof of the Theorem we may assume that `ε = +1`",
which twists by an odd quadratic character and cites Atkin–Li without a locator. This file states
the two printed inputs of that reduction.

* `BFHNonvanishingPos` (PRINT): `BFHNonvanishing` restricted to root number `w = +1`, in the
  same vocabulary and with the same quantifiers (the restriction is
  `bfhNonvanishingPos_of_bfhNonvanishing`).
* `LiNewformTwist` (PRINT): W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212
  (1975), 285–315, **Theorems 7 and 8** (pp. 301–306), at weight `2`, trivial character, and the
  primitive quadratic character `χ_D` of conductor `|D|` prime to the level `N`: the twist
  `f_χ = ∑ χ_D(n) a_n(f) qⁿ` of a newform `f` of level `N` is a newform of level `D² N` (trivial
  character, since `χ_D² = 1`), and the sign of its functional equation is
  `w(f_χ) = w(f) χ_D(-N)`. Over Tau Ceti's newforms, in the vocabulary of the analytic prints
  (`nfCoeff`, `twistCoeff`, `newformSign`, `kronecker`, `kroneckerNegOne`).
* `LiTwistNewformSign` (PRINT, composite): the same theorem for the newform of a modular elliptic
  curve `A` with `L(A, s)` of level `N` and sign `w`, over the curve vocabulary the consumer uses:
  the twist `A^{(D)}` has a newform of level `D² N`, and `L(A^{(D)}, s)` has the functional
  equation of level `D² N` and sign `w χ_D(-N)`. The newform-to-curve step (the newform of `A^{(D)}`
  is `f ⊗ χ_D`; the level and sign of `L(A, s)` are those of `f`) is folded in, as in the tree's
  other curve forms; it is PROVED from `LiNewformTwist`, `ModularNewform` and
  `HasseConvergence` in `Adapter.lean` (`liTwistNewformSign_of_print`).
* `BFHNonvanishingNeg`: `BFHNonvanishing` restricted to `w = -1`, the only case the final path
  uses (`CompanionUnit.exists_negative_reference` applies it at `A = E_ℓ`, `w = -1`).

Printed forms are hypotheses here, never proved.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms7E19

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Nonvanishing
  HeckeRing.GL2

/-- **Bump–Friedberg–Hoffstein, clause (ii), sign `+1`** (PRINT; Invent. Math. 102 (1990),
Theorem, pp. 543–544, proved in §§1–9, pp. 545–617). `BFHNonvanishing` with `w = 1`: for a modular
elliptic curve `A/ℚ` of root number `+1` and a finite set `S` of primes containing every prime at
which the model is not good, some fundamental discriminant `D > 0` has every prime of `S` split in
`ℚ(√D)` and `L(A^{(D)}, 1) ≠ 0`. The print: "(ii) There exists a quadratic field `ℚ(√D)` with `D` a
fundamental discriminant, and `εD > 0`, such that every prime in `S` splits in `ℚ(√D)`, and
`L(k/2, f, χ_D) ≠ 0`", at `ε = +1`. -/
def BFHNonvanishingPos : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → IsModular A → RootNumber A 1 →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p : ℕ, p.Prime → ¬ GoodAt A p → p ∈ S) →
      ∃ D : ℤ, IsFundamentalDiscriminant D ∧ 0 < 1 * D ∧ (∀ p ∈ S, SplitsIn D p) ∧
        CentralNonzero (qtwist A D)

/-- `BFHNonvanishing` restricted to root number `-1`: the case used on the final path. -/
def BFHNonvanishingNeg : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → IsModular A → RootNumber A (-1) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p : ℕ, p.Prime → ¬ GoodAt A p → p ∈ S) →
      ∃ D : ℤ, IsFundamentalDiscriminant D ∧ 0 < -1 * D ∧ (∀ p ∈ S, SplitsIn D p) ∧
        CentralNonzero (qtwist A D)

/-- `BFHNonvanishingPos` is the restriction of `BFHNonvanishing` to `w = 1` (PROVED). -/
theorem bfhNonvanishingPos_of_bfhNonvanishing (h : BFHNonvanishing) : BFHNonvanishingPos :=
  fun A hA hM => h A hA hM 1

/-- `BFHNonvanishingNeg` is the restriction of `BFHNonvanishing` to `w = -1` (PROVED). -/
theorem bfhNonvanishingNeg_of_bfhNonvanishing (h : BFHNonvanishing) : BFHNonvanishingNeg :=
  fun A hA hM => h A hA hM (-1)

/-- **Li, Theorems 7 and 8, at weight `2`, trivial character, quadratic `χ_D`** (PRINT; Math.
Ann. 212 (1975), 285–315, pp. 301–306). Let `f` be a newform of level `N`, weight `2` and trivial
character, and `D` a fundamental discriminant prime to `N`, so that `χ_D(n) = (D/n)` is the
primitive quadratic character of conductor `|D|`. Then there is a newform `g` of level `D² N` with
trivial character and `a_n(g) = χ_D(n) a_n(f)` for every `n ≥ 1` (Theorem 7: `f_χ` is a newform of
level `N m²`, character `ψχ² = 1`), and the sign of its functional equation is
`w(g) = w(f) χ_D(-N)` with `χ_D(-N) = sgn(D) χ_D(N)` (Theorem 8, the constant of the functional
equation of `f_χ`; for quadratic `χ` the Gauss-sum quotient `g(χ)/g(χ̄)` is `1`). -/
def LiNewformTwist : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2) (hχ : f.χ = 1) (D : ℤ),
    PrintsAnalytic.IsFundamentalDiscriminant D → IsCoprime D (N : ℤ) →
      ∃ (_ : NeZero (D.natAbs ^ 2 * N)) (g : Newform (D.natAbs ^ 2 * N) 2) (hg : g.χ = 1),
        (∀ n : ℕ, 0 < n →
          PrintsAnalytic.nfCoeff g n = PrintsAnalytic.twistCoeff (PrintsAnalytic.nfCoeff f) D n) ∧
        PrintsAnalytic.newformSign g hg = PrintsAnalytic.newformSign f hχ *
          ((PrintsAnalytic.kroneckerNegOne D * PrintsAnalytic.kronecker D N : ℤ) : ℂ)

/-- **Li, Theorems 7 and 8, for the newform of a modular elliptic curve** (PRINT, composite; Math.
Ann. 212 (1975), pp. 301–306, with the newform-to-curve step folded in). Let `A/ℚ` be a modular
elliptic curve whose `L`-function has the functional equation of level `N` and sign `w` (so `N` is
the level of the newform `f` of `A` and `w` its sign), and `D` a fundamental discriminant prime to
`N`. Then the twist `A^{(D)}` has a newform of level `D² N` (namely `f ⊗ χ_D`, Theorem 7), and
`L(A^{(D)}, s)` has the functional equation of level `D² N` and sign `w χ_D(-N)` (Theorem 8). -/
def LiTwistNewformSign : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → IsModular A →
    ∀ (N : ℕ) (w : ℤ), PrintsAnalytic.RootNumberAt A N w →
    ∀ D : ℤ, PrintsAnalytic.IsFundamentalDiscriminant D → IsCoprime D (N : ℤ) →
      (∃ (_ : NeZero (D.natAbs ^ 2 * N)) (g : Newform (D.natAbs ^ 2 * N) 2),
        PrintsAnalytic.IsNewformOf (qtwist A D) g) ∧
      PrintsAnalytic.RootNumberAt (qtwist A D) (D.natAbs ^ 2 * N)
        (w * (PrintsAnalytic.kroneckerNegOne D * PrintsAnalytic.kronecker D N))

end ZInQ.Manuscript.RC.Ms7E19
