# rcleaves-scan-1128: manuscript verdict (ERRORS AT ONCE)

Verdict: **error** (a false sentence; the proof survives under a reading the text supports).

## The claim

- tex 2360–2366 (proof of Proposition `ex:sec7-rough-companion`): "Prepare an even symbol for every
  possible total type at the finite fixed support. There are finitely many. [...] A least nonempty unit
  seed has no dependence on internal edge bits [...] The negative-discriminant parity at two makes the
  total label nonzero, so this seed is nonempty."
- tex 10131–10132 (proof of Proposition `ex:app-rough-companion`): "Prepare these sources and nonempty
  seeds for every total type at the fixed support. There are finitely many."

Both sentences assert a source (a nonzero normalized even coefficient system) and a unit seed (a
compatible typed graph with symbol one, Definition `ex:sec7-seed-partition`, tex 2177–2178) at **every**
negative total type.

## What is wrong

At a negative total type whose filter has root number −1 there is no unit seed and no source.

1. The type fixes the unit squareclasses at the support, including the class mod 8 (tex 2016–2021). The
   source's sign σ = −1 is fixed (tex 2043–2045). The support contains 2, 3 and the bad primes
   (tex 1974–1975). So a total type is a signed unit filter in the sense of tex 1972–1979, and its
   parity is constant on the filter. The manuscript itself separates filters with even root number
   from filters with odd root number ("If its root number is even ... In an odd filter there is a
   simple-zero parameter", tex 1976–1979).
2. Both parities occur among the negative types used here. Twist formula (tex 8586–8588):
   w(E^{(d)}) = w(E) χ_d(−N) for (d, N) = 1. For E_ℓ : y² = x(x−ℓ)(x+3ℓ), c₄ = 208ℓ² and
   Δ = 2304ℓ⁶ (tex 1763–1765; recomputed from b₂ = 8ℓ, b₄ = −6ℓ², b₈ = −9ℓ⁴). Since 3 ∤ c₄ and
   3 | Δ, the reduction at 3 is multiplicative, so v₃(N) = 1. For d = −D with D ≡ 7 (mod 8), changing
   the unit squareclass of d at 3 (a type coordinate, independent of the class mod 8 by CRT) changes
   χ_d(3)^{v₃(N)} = (d/3) and leaves the other factors unchanged. So half of these negative total types have
   w(E^{(d)}) = −1 for every d in the filter.
3. At such a type L(E^{(d)}, 1) = 0, so L_*(d) = 0, for every parameter d. By (E.11) (tex 8141–8143,
   with the reference condition L_*(σD₀) ≠ 0 of Proposition `ex:app-even-phase`) no source with a
   nonzero reference exists at that type. Any symbol read from a zero coefficient system is identically
   zero (Definition `ex:sec7-symbol`, tex 2068–2079: A(D) = 1 requires v₂ a(D) = δ + ω(D) < ∞). So no
   unit seed exists, and "this seed is nonempty" (2366) has no seed to refer to.

## Why the argument survives

The proof uses a seed only "for the actual resulting total type" (tex 2384–2385) and "for the total type
that actually occurs" (tex 10139). That type is the type of hk' with L_*(hk') ≠ 0 (tex 2349–2352,
10064–10066), so its filter has even parity and contains a nonzero central value. The finitely many
types whose filter contains some nonzero central value are fixed before h. Restricting both
sentences to those types (the text's own "a nonzero reference coefficient", tex 10083–10084) repairs
the step. The Lean already uses this repair: `PreparedType` (RC/Wiring/AuxFactor3.lean:64) for the
seed clause of `AuxFactorInputs` (:95), and `HasReference` (RC/AuxInputs/Source.lean:20) in the
source-family route (`symbolFamily`, RC/AuxInputs/Assembly.lean:91, zero at types with no reference).

Suggested correction to the manuscript (both places): "Prepare these sources and nonempty seeds for
every total type at the fixed support whose filter contains a parameter with nonzero central value."
