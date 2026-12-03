# PoleS12: the matrix construction and the dimension-three count of the pole descent

The manuscript's proof of Theorem 5.2 (pole completeness, `diophantine_zq.tex` lines 1019–1121)
delegates the simultaneous construction (lines 1033–1074) to its supplementary files S11–S12.
S12 (`parity-frozen-4eaee875.tex`) carries out both of its steps: the choice of auxiliary primes
that realize the matrix conditions (`par:simultaneous-matrices`, S12 lines 543–683) and the count
of the explicit 2-Selmer group (`par:descent`, S12 lines 300–454).
`ZInQKernel/Contrib/PoleRC/Matrix.lean` states the two steps as `MatrixRealization` and
`DimThreeCount`. This directory proves `MatrixRealization` outright, and `DimThreeCount` from
`LocalGoodUnram`, which it also proves. `Leaves.lean` states the manuscript's Lemma 5.4 and the
leaves of its Lemma 5.5 as Props over genuine definitions (Mathlib's `L`-function of `E`, the
2-Selmer group `selmerAt E 1`).

At 72e9b78a8 the chain uses the three proofs: `Contrib/OneProof/PoleCompletenessFromRCGenuine.lean`
imports `Realization.lean`, `CountS12.lean`, `GoodUnram.lean` and `Leaves.lean`, and there
`ZInQ.Manuscript.PoleS12.simultaneousConstruction` is
`simultaneousConstruction_of matrixRealization dimThreeCount`, with
`dimThreeCount := dimThreeCount_S12 localGoodUnram`.
`PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_casselsIV`
(`Contrib/OneProof/CasselsIV/RowsFold.lean`) passes it to `PoleRC.poleCompleteness_of_crm`, and at
72e9b78a8 `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) obtains pole completeness
from that theorem through `PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`, which applies
it by way of `HRankV1.poleCompleteness_of_allN_casselsIV` (both
`Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean`). Earlier routes passed it the same way: from
7b09daa23 until 8fa746089 through `SilvermanRank.poleCompleteness_of_rankOne`
(`Contrib/OneProof/SilvermanRankOne.lean`), and from 8fa746089 until the Cassels IV re-root
(f8f806da7) through `HRankV1.poleCompleteness_of_rows` (`Contrib/OneProof/HRankV1/Assembly.lean`),
which applies `SilvermanRank.poleCompleteness_of_pointHyp`
(`Contrib/OneProof/SilvermanPointHyp.lean`). After that re-root, `frozenTarget` reached
`poleCompleteness_of_pointHyp_casselsIV` through `HRankV1.poleCompleteness_of_rows_casselsIV`
(`Contrib/OneProof/CasselsIV/RowsFold.lean`) until the route C re-root (0674ca289), and through
`HRankV1.poleCompleteness_of_rows_casselsIV_es24` (`Contrib/OneProof/HRankV1/RouteC/Fold.lean`)
until the route C+ re-root (0d68861f8).

Notation, all from `ZInQ.Manuscript.PoleRC`: `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)`; `LocM K ℓ a b`
says that the class of `(a, b)` in `(K*/K*²)²` is in the Kummer image of `E_ℓ(K)` in the
coordinates `(x + 3ℓ, x − ℓ)`, written in x-form: `a` and `b` are squares, or some `x ∈ K`
makes `(x + 3ℓ)/a`, `(x − ℓ)/b` and `x/(ab)` squares; `SelM ℓ` is the set of pairs of
squarefree integers with `LocM` at `ℝ` and at every `ℚ_p`; `Kmat ℓ` is the manuscript's
`𝔽₂`-matrix `K` of Legendre symbols on the primes of `ℓ`; `MatrixConditions ℓ β` is
`ker K = ⟨1, 1_β⟩` (two-dimensional) and `λ ∉ im K`. The declarations here are in
`ZInQ.Manuscript.PoleS12` (`GoodF/` in `ZInQ.Manuscript.PoleS12.GoodF`).

## Main results

* `matrixRealization : MatrixRealization` (`Realization.lean`). For coprime squarefree `β`,
  `θ` with `β ≡ 17` and `θ ≡ 1 (mod 24)`, `β` a square modulo every prime of `θ` and `θ` a
  square modulo every prime of `β`, there is `n > 0` with `n ≡ 11 (mod 12)`, `β ∣ n`, `nθ`
  squarefree, `MatrixConditions n β` and `MatrixConditions (n * θ) β`. The proof takes
  `n = q₀ β ∏ g b`: auxiliary primes `g b ≡ 1 (mod 12)` for `b` in the primes of `β` but
  one, and `q₀ ≡ 7 (mod 12)` with prescribed Legendre symbols.
* `dimThreeCount_S12 (hG : LocalGoodUnram) : DimThreeCount` (`CountS12.lean`). For
  positive squarefree `ℓ ≡ 11 (mod 12)` and `β ∣ ℓ` with `β ≡ 1 (mod 8)`,
  `MatrixConditions ℓ β` gives `(SelM ℓ).ncard = 8` and `(β, 1) ∈ SelM ℓ`.
* `localGoodUnram : LocalGoodUnram` (`GoodUnram.lean`). `LocalGoodUnram` (`Suff.lean`): for
  squarefree `ℓ`, a prime `p ∤ 6ℓ` and integers `a`, `b` prime to `p`, `LocM ℚ_[p] ℓ a b`.
  It rests on `GoodF.locM_finite` (`GoodF/DescentF.lean`): over a finite field `F` with
  `ringChar F ≠ 2`, `2, 3 ≠ 0` and `ℓ ≠ 0`, every pair of nonzero elements satisfies `LocM`.
* `necAt_S12 (hsf : Squarefree ℓ) (h12 : ℓ % 12 = 11) : NecAt ℓ` (`NecS12.lean`). Every
  class `(a, b)` of `SelM ℓ` has `a` odd, `b ≡ 1 (mod 4)`, `b ≡ 1 (mod 3)`, no prime
  `p ∤ 6ℓ` dividing `a` or `b`, and at each prime `q ∣ ℓ` the square classes of `a` and `b`
  are those of `ℓ^{e₁} 3^{e₂}` and `(−ℓ)^{e₂}` for some `e₁, e₂ ∈ 𝔽₂`. The condition at `2`
  is `locM_two_even` (`TwoAdic.lean`): for `ℓ ≡ 3 (mod 4)` and nonzero `A`, `B ∈ ℚ₂` with
  `LocM ℚ_[2] ℓ A B`, both valuations are even; `two_adic_odd` reads it for squarefree
  integers. The congruence `b ≡ 1 (mod 4)` follows from the conditions at the primes of `ℓ`
  (`e3_of_e2`, `mod4_of_e3`).
* `cand_mem_S12 (hG : LocalGoodUnram)` (`Suff.lean`). For squarefree `ℓ ≡ 11 (mod 12)`,
  `c ∣ ℓ` with `Kmat ℓ *ᵥ ind ℓ c = 0` and `c` congruent to `1` or to `ℓ` modulo squares in
  `ℚ₂`, the pairs `(c, 1)` and `(3c, −ℓ)` are in `SelM ℓ`.
* The `𝔽₂` linear algebra (`SharpAlg.lean`), on vectors `ℕ → 𝔽₂` read on a finite
  support: `sharp_targets` (if `K1_B = 0`, `aᵗ1 = 0`, `aᵗ1_B = 1` and `ker K♯ = ⟨1⟩` for
  `K♯ = K + λaᵗ`, then `ker K = ⟨1, 1_B⟩` and `λ ∉ im K`), `sharp_ker_of_deleted`
  (`ker K♯ = ⟨1⟩` from `aᵗ1 = 0` and the matrix with the `q₀` row and column deleted),
  `exists_toggle_injOn` (a matrix nonsingular on `U₀` is nonsingular on `U₀ ∪ T` after some
  diagonal toggle supported on `T`, for `T` disjoint from `U₀`) and `block_injOn` (the
  deleted block `[[A, C], [Cᵗ, 0]]` is nonsingular under S12's conditions on the symbols,
  the hypotheses `h1` to `h4`, `h6` and `h7`).
* `exists_prime_lsym` (`Primes.lean`): for `r` prime to `12`, a finite set `Q` of primes
  other than `2`, `3`, prescribed symbols `e` and a finite set `F`, some prime `p ∉ F` has
  `p ≡ r (mod 12)` and `[p/q] = e q` for `q ∈ Q` (CRT and Mathlib's Dirichlet theorem).
  `exists_aux_primes` builds the auxiliary primes; `mc_of_choice` (`Choice.lean`) derives
  `MatrixConditions (∏ S) β` from the symbol pattern and a nonsingular deleted matrix.
* `Leaves.lean`: the definitions `IsModular`, `BCDTThmA`, `KolyvaginThm1`, `FullTwoTorsion`,
  `Lemma54` and `KummerSelmerM`;
  `kolyvaginRankOne_of_printed (hB : BCDTThmA) (hK : KolyvaginThm1) : KolyvaginRankOne`;
  `lemma54At_of_printed (h54 : Lemma54) (hKum : KummerSelmerM) : Lemma54At SelmerCorankOne`;
  `selM_support` (for `ℓ > 0`, the absolute values of both coordinates of a class of `SelM ℓ`
  divide `6ℓ`) and `selM_finite` (for `ℓ > 0`, `SelM ℓ` is finite, so `ncard = 8` is a real
  count).

## Files

Module paths in the imports column are relative to `ZInQKernel.Contrib.OneProof.PoleS12` for the
directory's own files (written without a prefix) and to `ZInQKernel.Contrib` otherwise, except
`RouteK.Selmer.Two`, which is `ZInQKernel.RouteK.Selmer.Two`.

| File | Imports inside the tree | Content |
|---|---|---|
| `SharpAlg.lean` | none (Mathlib only) | `KS`, `KSharp`, `sharp_targets`, `sharp_ker_of_deleted`, `exists_toggle_injOn`, `block_injOn` |
| `Convert.lean` | `SharpAlg`, `PoleRC.QClass` | `kmat_mulVec_eq` (`Kmat ℓ` as `KS` on `ℓ.primeFactors`), `matrixConditions_of_KS`, residue-class parities, `lsym_prod` |
| `Primes.lean` | `Convert` | `Odd3`, `exists_prime_lsym`, `exists_aux_primes`, `lsym_recip_one` |
| `Choice.lean` | `Primes` | `lamS`, `mc_of_choice` |
| `Realization.lean` | `Choice` | `matrixRealization` |
| `TwoAdic.lean` | `PoleRC.LocalP`, `RouteK.Selmer.Two` | `no_mod_eight`, `locM_two_even`, `two_adic_odd` |
| `NecS12.lean` | `TwoAdic` | `one_vecMul_kmat`, `e3_of_e2`, `mod4_of_e3`, `necAt_S12` |
| `Suff.lean` | `NecS12`, `Convert` | `locM_cand`, `sqClass_at_bad`, `sqClass_three`, `LocalGoodUnram`, `cand_mem_S12` |
| `CountS12.lean` | `Suff` | `dimThreeCount_S12` |
| `GoodF/KummerF.lean` | `PoleRC.KummerM` | `curveF` (`E_ℓ` over a field `F`), the Kummer maps `kum` and their additivity `kum_add`, for `2, 3 ≠ 0` in `F` |
| `GoodF/DescentF.lean` | `GoodF.KummerF` | `deltaM`, `deltaM_eq_one_imp` (`ker δ ⊆ 2E`), `locM_of_deltaM`, `card_ker_two_nsmul_eq_four_F`, `locM_finite` |
| `GoodUnram.lean` | `GoodF.DescentF`, `Suff` | `lift_isSquare`, `localGoodUnram` |
| `Leaves.lean` | `OneProof.SelmerTwoPower`, `PoleRC.CRM`, `PoleRC.LocalP`, `PoleRC.DescentM` | `IsModular`, `BCDTThmA`, `KolyvaginThm1`, `FullTwoTorsion`, `Lemma54`, `KummerSelmerM`, `kolyvaginRankOne_of_printed`, `lemma54At_of_printed`, `selM_support`, `selM_finite` |

## What the results assume

The directory's sources contain no `sorry` and declare no `axiom`. `dimThreeCount_S12` and
`cand_mem_S12` take `LocalGoodUnram` as a hypothesis, which `localGoodUnram` proves, so
`dimThreeCount` and `simultaneousConstruction` in `PoleCompletenessFromRCGenuine.lean` take
none. Two proofs follow a different route from S12: `exists_toggle_injOn` argues on kernels by
induction on the toggled set, where S12 expands a determinant as a multilinear polynomial in
the toggles; `localGoodUnram` reduces to `𝔽_p` (the Kummer map of the reduced curve has kernel
`2E(𝔽_p)`, so its image has order `#E(𝔽_p)[2] = 4` and it is onto) and lifts only the
`x`-coordinate by Hensel's lemma, where S12 uses a formal subgroup of `E(ℚ_p)`.

`Leaves.lean` states, and does not prove, these Props:

* `Lemma54`: for an elliptic curve `E/ℚ` with `FullTwoTorsion E` and `#Sel₂(E/ℚ) = 8`
  (`Nat.card (selmerAt E 1) = 8`), `SelmerCorankOne E`. It is a lemma of the manuscript,
  which proves it from the Kummer sequence and the Cassels–Tate pairing. Outside the
  directory, `SelmerTwoPower.lemma54_of_leaves` (`Contrib/OneProof/SelmerTwoPowerLemma54.lean`)
  derives it from the Props `MazurRubinParityTwo`, `SelmerCofinite` and `KummerSelmerRelation`,
  and `PoleS12.lemma54_of_casselsTatePairing` (`Contrib/OneProof/CasselsTatePairing.lean`)
  from `PoleRC.MordellWeil` and the pairing on every elliptic curve.
* `BCDTThmA`: every elliptic curve over `ℚ` is `IsModular`, which asks for a weight-2 cusp
  form on `Γ₀(N)`, for some `N`, whose `q`-expansion coefficients are those of Mathlib's
  `E.LFunction`. It fixes no level and no eigenform; its docstring derives it from condition (2)
  of Breuil–Conrad–Diamond–Taylor, Theorem A. `BCDTPrint.bcdtThmA_of_printed`
  (`Contrib/RC53Assist/BCDTPrint/Descent.lean`) proves it from `BCDTThmAPrinted`, and
  `PrintsAnalytic.bcdtThmA_of_modularNewform` (`Contrib/OneProof/RC/PrintsAnalytic/Bridges.lean`)
  from `ModularNewform`.
* `KolyvaginThm1`: a modular `E/ℚ` with analytic rank one has rank one and finite `Ш`. Its
  premise `IsModular` is not Kolyvagin's weak Weil parametrization at the conductor; its
  docstring calls it a consequence of BCDT Theorem A and Kolyvagin's Theorem 1 together.
* `KummerSelmerM`: `#Sel₂(E_ℓ/ℚ) = #SelM ℓ` for positive squarefree `ℓ` (Silverman,
  Prop. X.1.4). It is proved outside the directory: `PoleS12.kummerSelmerM`
  (`Contrib/OneProof/PoleCompletenessFromRCGenuineFinal.lean`), from
  `PoleRC.kummerSelmerM_proof`. `lemma54At_of_casselsTate`
  (`Contrib/OneProof/Lemma54FromCasselsTate.lean`) uses it. At 72e9b78a8 the chain reaches it
  through `PoleS12.lemma54At_of_casselsTatePairingPS` (`Contrib/OneProof/CasselsTatePS/Basic.lean`),
  which `SilvermanRank.poleCompleteness_of_pointHyp_casselsIV`
  (`Contrib/OneProof/CasselsIV/RowsFold.lean`) takes for Lemma 5.4 at the curves `E_ℓ`; the routes
  from 7b09daa23 until the Cassels IV re-root (f8f806da7) take
  `PoleS12.lemma54At_of_casselsTatePairing` (`Contrib/OneProof/CasselsTatePairing.lean`).

At 72e9b78a8, `frozenTarget` takes none of `Lemma54`, `BCDTThmA` and `KolyvaginThm1` as a
hypothesis; its pole inputs are `hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`,
`hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic` and three printed inputs:
`es24 : PoleS12.HRankV1.ES24`,
`gzThm73NonTorsionAtLevel : PoleS12.HRankTwist.GZThm73NonTorsionAtLevel` and
`atkinLiTwistNewform : PoleS12.HRankV1.RouteC.AtkinLiTwistNewform`
(`ZInQKernel/OneProof/Main.lean`); `poleCompleteness_of_rows_casselsIV_cplus` takes no
`carayolThmAFrob`. Commit 8fa746089 put eight printed inputs in place of
`SilvermanRank.SilvermanAEC_C_16_5_5_RankOne`, commit ed275e0e6 derived one of them
(`serre1972Sec41Rem2Trace`) from another (`tate1974Thm2`), and the Cassels IV re-root (f8f806da7)
replaced `CasselsTatePairingCurves` by `CasselsIVThm11Elliptic`; at ee1636b8c the pole inputs were
`RestrictedConverseGenuine`, `SelmerTwoPower.CasselsIVThm11Elliptic` and seven printed inputs, read
with the research bundle's `carayolThmAFrob`. The route C re-root (0674ca289) replaced
`bcdtThmAPrinted` by `es24`, Ligozat's newform of level 24, and the route C+ re-root (0d68861f8)
replaced `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3` and `tate1974Thm2` by
`atkinLiTwistNewform`, Atkin and Li's theorem on twists of newforms.

`docs/research/pc-s12.md` checks each step of the manuscript's lines 1019–1121 and of S12
against the Lean names of this directory and lists the remaining issues of the source text.
`docs/research/audit-pole-hypotheses.md` reads `IsModular`, `BCDTThmA` and `KolyvaginThm1`
against their sources.
