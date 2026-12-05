# Imaginary quadratic class numbers and the canonical Fowler row

This directory proves the open hypothesis `HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical`
(Fowler's Proposition 2.7 at the canonical order of each discriminant, for every `n`): the theorem is
`ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof` in `FowlerRow.lean`. The proof uses an
explicit lower bound for the class numbers of imaginary quadratic fields that is taken, with the files
it imports, from the Apache-2.0 sources listed below.

## Files original to this project

| File | Content |
| --- | --- |
| `ZeroGapBound.lean` | `classNumber_gt_general`: an imaginary quadratic field `K` with `log \|d_K\| ≥ 35.0131 + 2N` has class number greater than `N`, for every natural number `N`. It extends the vendored zero-gap certificate `B4.Cert.zero_gap_for_h2000` to every threshold `T ≥ 35.0131` and applies `B4.h_bound_of_gap` and `B4.ClassNumber.classNumber_gt_of`. |
| `OrderBounds.lean` | `classNumber_le_card_pic` (the class number of `K` is at most the order of the Picard group of any order of `K`) and `index_le_of_card_pic_le` (an imaginary quadratic order whose Picard group has at most `n` elements has index at most `72 n²`), from the ray class groups of the repository's Tau Ceti copy. |
| `FowlerRow.lean` | The assembly at the row's exact type, for every `n`, and the theorem `fowlerProp27PrintCanonical_proof`. |

`scratch/imq-classnumber/HeldCheck.lean` (outside the library, compiled with `lake env lean`, since it
runs an environment query when compiled) checks that the proof uses no held material: no constant of a
held module in the constant closure of the theorem, no held module in the closure of the vendored files,
and no held module reached by the bridge that `ZInQKernel.Contrib.OneProof.FowlerUnique` does not
already reach.

Only `ZeroGapBound.lean` imports the vendored files. The vendored files keep their own instances; the
three files above declare no instances and run no code at build time.

## Vendored sources

| Directory | Upstream | Revision | Files | Licence |
| --- | --- | --- | --- | --- |
| `Vendor/ClnImq2k/` | iwaokimura/cln-imq-2k, `lean/B4*.lean` (the closure of `B4ClassNumber`) | `ebe695355f8e8d519264040819309fb6152030fd` | 19 | Apache-2.0 |
| `Vendor/OpenAIMath/` | openai/math, `lean/OAI/NumberTheory/SiegelZeros`, received as `lean/vendor/openai-math` in cln-imq-2k at the revision above (unchanged there) | `301488868beec11bfd897168433b0a64f5258559` | 254 | Apache-2.0 |
| `Vendor/PrimeNumberTheoremAnd/` | AlexKontorovich/PrimeNumberTheoremAnd with the compatibility patch of openai/math (`lean/patches/PrimeNumberTheoremAnd-lean4341.patch` at the openai/math revision above), received as `lean/vendor/PrimeNumberTheoremAnd` in cln-imq-2k | `c39a751132c88b6e8080b74c74023fd95b3d8be0` | 21 | Apache-2.0 |
| `Vendor/AINTLIB/` | CBirkbeck/AINTLIB, `projects/FltRegularBernoulli`, received as `lean/vendor/AINTLIB` in cln-imq-2k (which applies the openai/math compatibility patch `lean/patches/AINTLIB-lean4341.patch` to its copy; the two files vendored here are not changed by it: their git blob SHA-1s equal those at the revision) | `160e446617a2168c34c95bbe7a76c4105b392434` | 2 | Apache-2.0 |
| `Vendor/LeanCert/` | alerad/leancert, tag `v4.35.0`: the import closure of `LeanCert.Tactic` | `d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e` | 140 | Apache-2.0 |
| `Vendor/LeanArchitect/` | hanwenzhu/LeanArchitect, tag `v4.35.0`: the `blueprint` attribute used by three PrimeNumberTheoremAnd files | `9f3bb53916b9d6fa05b7777389e1844f82b1c9a6` | 9 | Apache-2.0 |

cln-imq-2k builds with Lean v4.34.1 and depends on LeanCert at commit
`7f91b6eb3567437f6cfac03ed279706603ee22f4` and LeanArchitect at commit
`468e8f58fb4ad6e6ad672a08da6d0d0531e95a97`; the tags vendored here are the releases of the same
projects for Lean v4.35.0 and pin this repository's Mathlib. cln-imq-2k also vendors 51 Tau Ceti files of
commit `3bed7e37f3c504a99e8c07e9f309540812a7aa90`; they are not copied. The vendored files import the
repository's Tau Ceti copy (commit `5a01f5fe3621126cccf9ba22e700493cbc7b7156`) instead, to which the 42
further modules of that commit that they need are added (`ThirdParty/TauCeti/NOTICE`).

Each `Vendor/<upstream>/` directory holds the upstream `LICENSE` byte for byte and a
`SOURCE_MANIFEST.json`. For every file the manifest gives the upstream module and path, the git blob
SHA-1, size and SHA-256 of the upstream file, the URL at the pinned revision, the local module and path,
the SHA-256 of the local file, and, for a modified file, the patch note. For the three directories received
through cln-imq-2k the upstream path is the path in cln-imq-2k, whose `lean/vendor/check.sh` re-creates
its copies from the origins named in the table. `Vendor/PrimeNumberTheoremAnd/PrimeNumberTheoremAnd/SiegelZeros/NOTICE.md`
is the copyright notice that the openai/math patch adds in that directory.

## Changes to the vendored files

Every vendored file carries a provenance block comment in front of the upstream text, and the module
names on its import lines are moved below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`
(imports of Tau Ceti modules go to `ZInQKernel.Contrib.TauCeti`). Nothing else in a file is changed unless
its block comment has a line "Modified for the Z-in-Q kernel (Lean v4.35.0, Mathlib v4.35.0): …" (Apache
License 2.0, section 4(b)). The modified files, all changed only for this repository's toolchain, are
(paths relative to `Vendor/`):

- `ClnImq2k/B4QuadZeta.lean`: the auxiliary lemma `B4.CNF.isFD` is restated with `Int.IsFundamentalDiscr`
  and `isFundamentalDiscr_fundamentalDiscriminant` of the repository's Tau Ceti, which replace
  `TauCeti.Multiquadratic.IsFundamentalDiscriminant` and its lemma of the Tau Ceti commit upstream uses
  (2 lines).
- `OpenAIMath/OAI/NumberTheory/SiegelZeros/LocalAlgebra/LocalQuotientEquiv.lean` and
  `…/LocalAlgebra/ResidueTensorQuotientAlgEquiv.lean`: the element of a singleton set written as a
  multi-line application in braces is parenthesized, since Lean v4.35.0 parses it as set-builder notation
  (2 sites each).
- `…/Structure/FieldAutomorphisms.lean` and `…/Structure/ConcreteArchimedean.lean`: the simp lemma
  `QuadraticAlgebra.mk_zero_eq_C`, new in Mathlib v4.35.0, rewrites the parameter `⟨2, 0⟩` inside the type
  `Biquad d`; it is removed from the simp set of these files (`attribute [-simp]`, scoped to their
  namespaces; 2 lines and 1 line).
- `…/LocalAlgebra/RegularParameterSelectionLemmas.lean`: `simp` now closes the first side condition of
  `ShortComplex.quasiIso_iff_of_zeros'`, so its trailing `rfl` is removed (1 site).
- `…/Differentials/SelectedCotangent.lean`: `IsLocalization.AtPrime.equivQuotMaximalIdeal` is an
  `AlgEquiv` in Mathlib v4.35.0; the definition composes its underlying `RingEquiv` (1 site).
- `…/Structure/FinrankDegreePiecePosPrimeVariableNotMem.lean`: the type-class search for
  `Module.IsTorsionFree K (degreePiece I n)` exceeds the default budget, which is raised for this one
  theorem (1 line).
- `PrimeNumberTheoremAnd/PrimeNumberTheoremAnd/EulerMaclaurin.lean`,
  `…/ResidueCalcOnRectangles.lean` and `…/IEANTN/Mertens.lean`: the changes that PrimeNumberTheoremAnd
  itself made for Lean v4.35.0 (tag `v4.35.0`, commit `127b50e33f6033e2147921167a117af96d9ba4ea`): an import of
  `Mathlib.MeasureTheory.Function.Floor`; `additive_combination`, whose module needs the module
  `Mathlib.Tactic.LinearCombinationPrime` absent from Mathlib v4.35.0, replaced by
  `linear_combination (norm := abel)`; the import of the absent module
  `Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic` replaced by
  `Mathlib.Analysis.SpecialFunctions.Integrability.Log`, and `measurableSet_Ici.nullMeasurableSet` passed
  to `MeasureTheory.integrableOn_indicator_iff` (1, 2 and 2 lines).
- `AINTLIB/BernoulliRegular/NumberFieldEulerProduct.lean`: `Mathlib.Algebra.BigOperators.Ring.Nat`, which
  declares `Finset.card_preimage_eq_sum_card_image_eq`, is imported, since the module no longer reaches
  it through its other imports (1 line).

Apart from the auxiliary lemma `B4.CNF.isFD`, which is restated with the repository's Tau Ceti predicate
for fundamental discriminants, no statement of a vendored declaration is changed; the statements of the
final theorems used by the proof of the row (`B4.ClassNumber.classNumber_gt_of`,
`B4.Cert.zero_gap_for_h2000`, `B4.h_bound_of_gap`, `B4.ClassCert.main_2000`, `B4.ClassCert.eps_lt_2000`)
are those of upstream. `PrimeNumberTheoremAnd/Tactic/AdditiveCombination.lean`
of the upstream copy is not vendored: after the change to `ResidueCalcOnRectangles.lean` nothing imports it.

Lean options: the upstream libraries set `autoImplicit false` (cln-imq-2k's vendored libraries and
openai/math) and, for AINTLIB, `relaxedAutoImplicit false` and `maxSynthPendingDepth 3`. The files are
compiled here with the repository's default options; they compile unchanged under them apart from the
changes above.
