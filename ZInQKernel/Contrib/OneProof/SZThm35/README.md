# SZThm35: Raynaud's criterion from the semistable reduction theorem

This directory proves Raynaud's criterion in the form `SZRaynaud.SilverbergZarhinThm35`
(Silverberg–Zarhin, *Semistable reduction and torsion subgroups of abelian varieties*, Thm. 3.5)
from Grothendieck's semistable reduction theorem in the form `SilverbergZarhinThm34` (their
Thm. 3.4), using `silverbergZarhinThm33_proof` (`SZThm33/SemistableCriterion.lean`), which proves
the Galois criterion `SilverbergZarhinThm33` (their Thm. 3.3). The chain uses it in
`ZInQKernel/OneProof/H/TailZ102.lean`, which imports `Thm35.lean`: the structure
`HDec.HSyn.OpenResearchLeaves76` has the leaf field `silverbergZarhinThm34` in place of the field
`silverbergZarhinThm35` of `HDec.HSyn.OpenResearchLeaves75`, and
`HDec.HSyn.openResearchLeaves75_of_OpenResearchLeaves76` fills that field with
`SZRaynaud.silverbergZarhinThm35_of_sz34`. `ZInQKernel/OneProof/H/TailZ117.lean` also reaches the
directory, through `Contrib/OneProof/SZ34Printed.lean`, which imports `Thm35.lean` and uses
`isSemistableResT_of_hasSemistableReductionSZ`, `isIso_neronModelComparison_of_neron` and
`isDiscreteValuationRing_of_finite_separable`. Every declaration of the directory is in the
namespace `SZRaynaud`; no file of the directory contains `sorry`.

## Main results

* `SilverbergZarhinThm34` (`Thm35.lean`, a `Prop`): for every field `K`, discrete valuation ring
  `O ⊆ K` and abelian variety `A` over `K`, there is a finite Galois extension `E` of `K` inside
  `AlgebraicClosure K` such that `A.baseChange E` has `HasSemistableReductionSZ` at every valuation
  subring `V` of `E` with `V ∩ K = O`.
* `silverbergZarhinThm35_of_sz34` (`Thm35.lean`): `SilverbergZarhinThm34 → SilverbergZarhinThm35`.
  `SilverbergZarhinThm35` (`SZRaynaud.lean`) says: for a discrete valuation ring `O ⊆ K` and an
  abelian variety `A` over `K`, if `m ≥ 3`, `m` is a unit in `O`, and every point of `A(K̄)` killed
  by `m` comes from `A(K)`, then every Néron model of `A` over `O` is semistable over the residue
  field (`DictModels.RaynaudOr.IsSemistableResT`).
* `silverbergZarhinThm35_of_sz33_of_potential_semistability` (`Thm35.lean`): `SilverbergZarhinThm35`
  from `SilverbergZarhinThm33` and a hypothesis `hPotential`: for every `K`, `O`, valuation `w` of
  `AlgebraicClosure K` over `O` and `A`, either `HasSemistableReductionSZ A O`, or some finite
  separable `E` has `w ∩ E` a DVR at which `A.baseChange E` has `HasSemistableReductionSZ`.
* `hasSemistableReductionSZ_of_sz33_of_rational_torsion` (`SemistabilityCriterion.lean`): for a
  discrete valuation ring `O`, one `A` and one `w` over `O`, `SilverbergZarhinThm33`, the same
  potential semistability disjunction for `A` and `w`, and `m ≥ 3` a unit in `O` such that every
  point of `A(K̄)` killed by `m` comes from `A(K)`, give `HasSemistableReductionSZ A O`.
* `exists_levelTwo_of_rational_torsion_of_finite_index` (`SemistabilityCriterion.lean`): for a field
  `Ω ⊇ K`, a valuation subring `w` of `Ω` and a finite intermediate field `E`, if `m ≥ 3` is a unit
  in `O`, every point of `A(Ω)` killed by `m` comes from `A(K)`, and the two-factor inertia
  condition `τ(σx - x) = σx - x` holds on `V_ℓ(A_E)` for inertia over `E` at every prime `ℓ`
  invertible in `O`, then some prime `ℓ` invertible in `O` has the same condition on `V_ℓ(A)` for
  inertia over `K`.
* `levelTwo_of_fixed_primePower_torsion_of_finite_index` (`RationalTorsionInertia.lean`): for a
  prime `ℓ` and a finite intermediate field `E`, if `ℓ^k ≥ 3`, inertia over `K` fixes
  `A(Ω)[ℓ^k]`, and the two-factor condition holds on `V_ℓ(A_E)` for inertia over `E`, then it holds
  on `V_ℓ(A)` for inertia over `K`.
* `sub_sq_eq_zero_of_quasiUnipotent` (`SerreUnipotence.lean`): for a prime `ℓ`, an endomorphism `g`
  of the Tate module `T_ℓ(M)` with `g y - y ∈ ℓ^k T_ℓ(M)` for all `y`, `ℓ^k ≥ 3`, and
  `(g^n - 1)^2 = 0` for some `n > 0` satisfies `(g - 1)^2 = 0`.
* `isSemistableResT_of_hasSemistableReductionSZ` (`NeronModelSemistability.lean`):
  `HasSemistableReductionSZ A O` gives `IsSemistableResT N` for every Néron model `N`, through
  `isIso_neronModelComparison_of_neron` (the comparison between two Néron models is an iso).
* `isDiscreteValuationRing_of_finite_separable` and
  `isDiscreteValuationRing_intermediate_of_finite_separable` (`FiniteSeparableDVR.lean`): a
  valuation ring of a finite separable extension lying over a DVR is a DVR.
* `exists_finiteGalois_forall_prolongation_embedding` (`GaloisProlongations.lean`): for a finite
  separable `E/K` and a valuation subring `W` of `E` over `O`, there is a finite Galois `F/K`
  inside `AlgebraicClosure K` such that every valuation subring `V` of `F` over `O` pulls back to
  `W` along some `K`-embedding `i : E → F` (`V.comap i = W`). The proof takes `F` to be the normal
  closure of `E`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `SerreUnipotence.lean` | `ZInQKernel.Contrib.CloudR2CM.SerreTate.SerreLemmaTateProof` | square-zero unipotence from a power, for `g ≡ 1 mod ℓ^k`, `ℓ^k ≥ 3` |
| `RationalTorsionInertia.lean` | `ZInQKernel.Contrib.OneProof.SZThm35.SerreUnipotence`, `ZInQKernel.Contrib.CloudR2CM.SerreTate.RigidityProof`, `ZInQKernel.Contrib.OneProof.SZThm33.FiniteInertiaFixed`, `ZInQKernel.Contrib.OneProof.SZThm33.RationalFixedTate` | prime-power divisor `≥ 3`; two-factor inertia condition descends from a finite extension |
| `SemistabilityCriterion.lean` | `ZInQKernel.Contrib.OneProof.SZThm35.RationalTorsionInertia`, `ZInQKernel.OneProof.H.TailZ7` | Thm. 3.3 plus potential semistability and rational torsion give `HasSemistableReductionSZ A O` |
| `NeronModelSemistability.lean` | `ZInQKernel.Contrib.OneProof.DirectWeil.NeronModelComparison`, `ZInQKernel.Contrib.OneProof.SZRaynaud` | the comparison of two Néron models is an iso; semistability passes to every Néron model |
| `PotentialSemistability/FiniteSeparableDVR.lean` | `ZInQKernel.Contrib.CloudR2NOS.Valuation.IntegralClosure` | extensions of a DVR to finite separable fields are DVRs |
| `PotentialSemistability/GaloisProlongations.lean` | `ZInQKernel.Contrib.CloudR2NOS.Valuation.Conjugacy`, `ZInQKernel.HDecomp.A6.Extend` | one finite Galois field covers every prolongation |
| `Thm35.lean` | `ZInQKernel.Contrib.OneProof.SZThm33.SemistableCriterion`, `ZInQKernel.Contrib.OneProof.SZThm35.SemistabilityCriterion`, `ZInQKernel.Contrib.OneProof.SZThm35.NeronModelSemistability`, `ZInQKernel.Contrib.OneProof.SZThm35.PotentialSemistability.FiniteSeparableDVR`, `ZInQKernel.HDecomp.A6.Extend` | `SilverbergZarhinThm34`, `silverbergZarhinThm35_of_sz33_of_potential_semistability`, `silverbergZarhinThm35_of_sz34` |

The directory has no umbrella module. `GaloisProlongations.lean`
is not imported by any file of the directory; outside the directory only
`ZInQKernel/Contrib/AllContrib.lean` imports it.

## What is assumed or left open

* **Leaf `SilverbergZarhinThm34`.** `silverbergZarhinThm35_of_sz34` takes it as its only
  hypothesis. Since `HasSemistableReductionSZ` is existential (some Néron model with
  `IsSemistableResT`), the leaf also asserts that a Néron model exists over each prolongation; the
  docstring cites Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.4, Thm. 3, locator unverified.
  On the chain it is no longer a field: `TailZ117.lean` replaces it by
  `silverbergZarhinThm34Printed` (SGA 7 I, Exp. IX, Th. 3.6, with the Néron model given) and
  derives it with `ZInQ.OneProof.SZ34Printed.silverbergZarhinThm34_of_printed`, which proves that
  the Néron models exist (`NeronDVR.neronSchemeExtensionDedekind_proof`).
* **Why Thm. 3.4 is needed.** `SilverbergZarhinThm33` takes the potential semistability disjunction
  as a hypothesis of its whole equivalence; the docstring of `silverbergZarhinThm33_proof` says the
  reverse implication uses it. `silverbergZarhinThm35_of_sz34` supplies it from Thm. 3.4: the Galois
  field `E` is separable, and `isDiscreteValuationRing_intermediate_of_finite_separable` makes
  `w ∩ E` a DVR.
* **Readings carried by the statements.** `SilverbergZarhinThm35` is a specialization of the
  printed Thm. 3.5: the unramified extension is `K` itself (all of `A(K̄)[m]` is `K`-rational), and
  the conclusion is stated for every Néron model (`SZRaynaud.lean`). `SilverbergZarhinThm33` reads
  "semistable at `w`" for the infinite extension `K̄/K` as semistable at the restriction of `w` to
  some finite separable subextension, or at `O` itself (`SZThm33.lean`).
* **The SGA 7 proof of Thm. 3.4 is not formalized here.** `GaloisProlongations.lean` is one step of
  the proof of SGA 7 I, Exp. IX, Th. 3.6 (locator unverified in its docstring). Nothing in the
  directory derives `SilverbergZarhinThm34` from it.
* The target statement `SilverbergZarhinThm35`, its source and its reading are discussed in
  `docs/research/sz-raynaud.md`. That note is about `SZRaynaud.lean`, not this directory, and does
  not discuss Silverberg–Zarhin Thm. 3.4.
