import ZInQKernel.Contrib.OneProof.Ms7Mx.E26.Coefficients
import ZInQKernel.Contrib.OneProof.Ms7Mx.E26.Composite
import ZInQKernel.Contrib.OneProof.Ms7Mx.E26.Satisfiability

/-!
# `a_p ∈ {0, ±1}` at the primes of the level by comparison of Euler factors, and the Waldspurger
composite without Li's Theorem 3

* `Coefficients.lean`: `lfunction_prime_sq_or_bad` (Mathlib's local polynomial at a prime),
  `nfCoeff_bad_of_isNewformOf`, `newformBadCoefficient_of_comparison` (PROVED).
* `Composite.lean`: the dictionary's chain with the curve-level statement, and
  `bfhNonvanishingPos_of_dictionaryE26 : WaldspurgerThm5 → PiOfNewform → ModularNewform →
  HasseConvergence → BFHNonvanishingPos` (PROVED).
* `Satisfiability.lean`: checks at `N = 11` (`E₁₁` and `11a1`) and `N = 37` (`37a1`) (PROVED).
-/
