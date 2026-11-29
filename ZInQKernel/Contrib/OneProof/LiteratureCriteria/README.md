# LiteratureCriteria: Diamond–Shurman 9.6.5 at primes of the algebraic integers

Diamond–Shurman, *A First Course in Modular Forms*, GTM 228, Theorem 9.6.5, states its unramified
and Frobenius clauses through maximal ideals of `ℤ̄` (§9.3). The row `DSCoeffExt.DSThm965Printed`
(`ZInQKernel/Contrib/OneProof/DSCoeffExt.lean`) states them through places of `ℚ̄` given as
valuation subrings, with `ZInQ.Contrib.G9.PkgI4.IsArithFrob` for Frobenius and `inertiaSubgroup`
for inertia. This directory states the theorem in the book's convention, as the Prop
`DS965Places.DiamondShurman965AtPrimes`, and proves that it implies `DSThm965Printed`. The chain
uses it in `ZInQKernel/OneProof/H/TailZ101.lean`: the field `dsThm965AtPrimes` of
`HDec.HSyn.OpenResearchLeaves75` has this type, and `openResearchLeaves74_of_OpenResearchLeaves75`
fills the field `dsThm965Printed` of `OpenResearchLeaves74` with
`DS965Places.dsThm965Printed_of_atPrimes`. The bundles `OpenResearchLeaves76`
(`ZInQKernel/OneProof/H/TailZ102.lean`) and `OpenResearchLeaves77`
(`ZInQKernel/OneProof/H/TailZ103.lean`) carry the same field.

All declarations are in namespace `DS965Places`. `Qbar` is `AlgebraicClosure ℚ` and `GQ` the group
`Qbar ≃ₐ[ℚ] Qbar`. Both are abbreviations, taken from `ZInQ.Contrib.ChebFD.HSyn`
(`ZInQKernel/Contrib/Chebotarev/FrobeniusDenseOfExists.lean`) in `DS965Places.lean` and
`DS965ResidueAction.lean`, and from `ZInQ.Contrib.G9.PkgI4` (`ZInQKernel/Contrib/G9/I4Layer.lean`)
in `DiamondShurman965.lean`. `Zbar` is `ZInQ.Contrib.ChebFD.C10.Zbar`, the integral closure of `ℤ`
in `Qbar`, and `gZ σ` is `ZInQ.Contrib.ChebFD.HSyn.gZ σ`, the action of `σ` on `Zbar`; both are in
`FrobeniusDenseOfExists.lean`. `IsArithFrob` and `LiesOver` below are
`ZInQ.Contrib.G9.PkgI4.IsArithFrob` and `ZInQ.Contrib.G9.PkgI4.LiesOver`, the ones
`DSThm965Printed` uses; `LiesOver v p` is `(p : Qbar) ∈ v.nonunits`.

## Main results

* `DS965Places.dsThm965Printed_of_atPrimes` (`DiamondShurman965.lean`):
  `DiamondShurman965AtPrimes → DSCoeffExt.DSThm965Printed`. The Frobenius conclusion of
  `DSThm965Printed` is a disjunction (characteristic polynomial, or the matrix is a root of the
  polynomial); the proof gives the characteristic-polynomial disjunct, through
  `DSCoeffExt.dsThm965Printed_of_charpoly`, with the same `ρ`: no change of representation, choice
  of basis or inversion of Frobenius.
* `placeIdeal v` (`DS965Places.lean`): for a valuation subring `v` of `Qbar`, the prime of `Zbar`
  cut out by the maximal ideal of `v`. `int_mem`: every algebraic integer lies in `v`.
  `mem_placeIdeal`: `x ∈ placeIdeal v` iff `x` is a nonunit of `v`. For a prime `p` with
  `(p : Qbar)` a nonunit of `v` (that is, `LiesOver v p`): `placeIdeal_under` proves
  `(placeIdeal v).under ℤ = Ideal.span {(p : ℤ)}`, `placeIdeal_isMaximal` that `placeIdeal v` is
  maximal, and `place_eq_zbarLoc` that `v` equals `ZInQ.Contrib.ChebFD.HSyn.zbarLoc` of
  `placeIdeal v`, the localization of `Zbar` at that prime as a valuation subring of `Qbar`.
* `inertia_congr` (`DS965ResidueAction.lean`): for `σ : v.decompositionSubgroup ℚ` with
  `σ ∈ v.inertiaSubgroup ℚ`, `σ` acts trivially on `Zbar` modulo the contracted prime:
  `gZ σ.val x - x ∈ placeIdeal v` for every `x`.
* `frobenius_congr`: if `IsArithFrob σ v p`, then `gZ σ x - x ^ p ∈ placeIdeal v` for every `x`.
* `stabilizes_of_congr`: for a prime `P` of `Zbar`, `n ≠ 0` and `σ` with `gZ σ x - x ^ n ∈ P` for
  every `x`, `σ` maps `P` to itself: `gZ σ x ∈ P ↔ x ∈ P`. With `n = 1` and `n = p` this supplies
  the stabilizer hypothesis of the two clauses of `DiamondShurman965AtPrimes`.

## The statement `DiamondShurman965AtPrimes`

Let `N` satisfy `NeZero N`, `k : ℤ` with `2 ≤ k`, `χ` a Dirichlet character mod `N`, and
`f : CF N k` (`ZInQ.Contrib.G9.PkgI4.CF`) a cusp form on `Γ₁(N)` that is a normalized eigenform in
Diamond–Shurman's sense (`DSCoeffExt.IsNormalizedEigenformDS f χ`, Def. 5.8.1) and whose
coefficient field `DSCoeffExt.coeffField f` is a number field. Let `ℓ` be a prime and `lam` a
`HeightOneSpectrum (𝓞 (coeffField f))` containing `ℓ`. Then there is a continuous
`ρ : GQ →* GL (Fin 2) (lam.adicCompletion (coeffField f))` such that for every prime `p ∤ N ℓ` and
every maximal ideal `P` of `Zbar` with `P.under ℤ = (p)`:

1. every `σ` that stabilizes `P` and acts trivially on `Zbar` modulo `P` has `ρ σ = 1`;
2. for every `b ∈ coeffField f` equal to `χ(p) p^(k-1)` in `ℂ`, every `σ` that stabilizes `P` and
   acts as `x ↦ x ^ p` modulo `P` has characteristic polynomial `X² - a_p(f) X + b`, with `a_p(f)`
   and `b` mapped into `lam.adicCompletion (coeffField f)`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `DS965Places.lean` | `Contrib.Chebotarev.FrobeniusDenseOfExists` | `int_mem`, `toVal`, `placeIdeal`, `mem_placeIdeal`, `placeIdeal_under`, `placeIdeal_isMaximal`, `place_eq_zbarLoc` |
| `DS965ResidueAction.lean` | `DS965Places`, `Contrib.OneProof.DSCoeffExt` | `inertia_congr`, `frobenius_congr`, `stabilizes_of_congr` |
| `DiamondShurman965.lean` | `DS965ResidueAction` | `DiamondShurman965AtPrimes`, `dsThm965Printed_of_atPrimes` |

The directory has no umbrella module.

## What is assumed or left open

* `DiamondShurman965AtPrimes` is a hypothesis, a statement from the literature; nothing here proves
  it. Its docstring cites Theorem 9.6.5, p. 404 of the corrected fourth printing (2016), Def. 5.8.1
  for normalized eigenforms and §9.3 for reduction at primes of the algebraic integers. The locator
  is the row `dsThm965AtPrimes` of `docs/research/locators.md`.
* Differences from the print: the weight bound `2 ≤ k` is the project's restriction (the print has
  none) and the irreducibility conclusion is omitted, as the docstring states; the constant term is
  written as any `b ∈ K_f` equal to `χ(p) p^(k-1)`, mapped into `K_{f,λ}`. The print's "with number
  field `K_f`" is the instance argument `NumberField (coeffField f)`; in `DSCoeffExt` that
  finiteness is the separate Prop `DSCoeffExt.EigenformCoeffFieldFinite`.
* Reading: `Qbar` is `AlgebraicClosure ℚ`, where the book uses `ℚ̄ ⊂ ℂ`.
  `docs/research/coeff-ext.md` (§5) records this convention for `DSThm965Printed`, together with
  places as valuation subrings. This directory replaces the valuation subrings by maximal ideals of
  `Zbar`; the choice of algebraic closure stays a reading.
* Only the implication to `DSThm965Printed` is proved. The converse is not stated, and
  `place_eq_zbarLoc` is not used by `dsThm965Printed_of_atPrimes`.
* `HDec.HSyn.OpenResearchLeaves78` in `ZInQKernel/OneProof/H/TailZ105.lean` has no field
  `dsThm965AtPrimes`. That module's docstring states that the field's readers on the live route
  are served by `modularHTCoeff` and `dsThm966Printed` through the copy chain in the directory
  DS965Reroute.
* `ZInQKernel/Contrib/OneProof/ModularFrobeniusPrimes.lean` imports `DS965Places`, but its theorem
  `ModularFrobeniusDual.arithmetic_atPrime_and_geometric_trace` uses `zbarLoc` and
  `liesOver_and_isArithFrob` from `ZInQ.Contrib.ChebFD.HSyn`, not a declaration of this directory.
