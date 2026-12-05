# Third-party sources and dependencies

The original material of this fork is licensed under the Apache License, Version 2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). That licence applies only to original project material. It does not relicense the upstream software, papers, source excerpts, or theory files referenced or preserved by this project, and it does not cover material whose history begins in the upstream repository, which states no licence. Keep any notices supplied with those materials.

## Mathematical sources

- Sohail Farhangi with ChatGPT 6, [*A conditional Diophantine definition of Z in Q from four arithmetic inputs*](October%2011%20Manuscript/ZIsDiophantineInQBySohailsGPT-6.pdf), October 11, 2026. The 10/11 manuscript is preserved without modification alongside [comparison notes](October%2011%20Manuscript/README.md).
- OpenAI, [*Hilbert's tenth problem over the rational numbers*](https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/main.pdf), October 6, 2026. This is a mathematical input cited in both the 10/11 and 11/5 manuscripts, not a proof produced by this repository.
- Jonas Bayer, Marco David, Benedikt Stock, Abhik Pal, Yuri Matiyasevich, and Dierk Schleicher, [*Diophantine Equations and the DPRM Theorem*](https://isa-afp.org/entries/DPRM_Theorem.html), Archive of Formal Proofs, June 6, 2022. The entry is distributed under the BSD license linked on its page. The alpha-sequence and exponentiation constructions are credited in the relevant project sources. The curated construction directory does not vendor the Isabelle development.
- Other mathematical sources for the 11/5 manuscript are identified in its bibliography and source-application appendices. The 10/11 manuscript has its own bibliography. Historical review reports preserve their particular citations and scope.

## Build and proof dependencies

| Dependency | License/source of terms | How it is used |
| --- | --- | --- |
| Lean 4 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.35.0/LICENSE) | Compiler and proof kernel; installed separately |
| Mathlib 4 and its dependencies | [Mathlib license](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/LICENSE), plus each dependency's notices | Imported by Lean; exact repositories and revisions are in `lean/lake-manifest.json` |
| Tectonic | [Upstream licenses](https://github.com/tectonic-typesetting/tectonic/tree/tectonic%400.17.0) | Downloaded, hash-checked paper compiler; not committed here |
| TeX packages and fonts | Notices in the pinned Tectonic/TeX bundle and the respective package sources | Downloaded build inputs; not committed here |
| GitHub Actions | Each pinned action's upstream license | CI orchestration; referenced by commit hash |

The curated Lean files retain their original comments and attributions. A clean checkout fetches dependencies from their declared upstream repositories; it does not substitute a private dependency tree.

## Historical research archive

The research handoff is a provenance archive with a broader scope than the curated source tree. It includes third-party PDF references, Isabelle theory files, and source excerpts. Those files retain their own authorship and terms.

[Archive reference inventory](docs/archive-reference-inventory.json) groups the saved PDF references and Isabelle theory files by content hash and records their original paths. It is not a complete license audit of every excerpt in the archive. The 11/5 manuscript's bibliography, archive source manifests, and original documents should be used to resolve attribution and redistribution terms.

Before making the historical archive public, complete the per-source rights review. Where redistribution is not permitted or remains unresolved, distribute a reference and source URL instead of a copy. Do not apply the project's original-work license to the entire archive as a single undifferentiated work.

## Vendored Lean code

- `ThirdParty/GreenTao/`: a complete Lean proof of the Green–Tao theorem (`Submission.green_tao`), copied from
  Vilin97/Autoformalization, directory `green-tao/`, commit `0dc67d87416c19690dd641a178ada32cca95c651`, under the
  Apache License 2.0 (`ThirdParty/GreenTao/LICENSE`). Produced with GPT-5.6 Sol in Codex under the direction of
  Vasily Ilin as a lean-eval benchmark submission. Ported to Lean 4.35.0 / Mathlib v4.35.0 with local proof edits;
  provenance and the list of modifications are in `ThirdParty/GreenTao/NOTICE.md`. Used by
  `ZInQKernel/External/GreenTaoPrimes.lean`.
- `ZInQKernel/Contrib/TauCeti/`: modules of Tau Ceti, a Lean library downstream of Mathlib (the Chebotarev density
  theorem, Hilbert's different formula, local and global class field theory, the Kronecker–Weber theorem), copied
  from TauCetiProject/TauCeti, commit `5a01f5fe3621126cccf9ba22e700493cbc7b7156` (later additions from commit
  `97a5b23586f9c42610765c701daedc7522a93c26`), under the Apache License 2.0 (`ThirdParty/TauCeti/LICENSE`).
  Copyright 2026 The Tau Ceti contributors. Module paths are moved under `ZInQKernel.Contrib.TauCeti`; names and
  namespaces are unchanged. A few files were edited for this repository's Mathlib revision and say so in a comment
  line; provenance and the list of modified files are in `ThirdParty/TauCeti/NOTICE`. Used by the textbook-leaf proofs
  in `ZInQKernel/Contrib/Chebotarev/`, `ZInQKernel/Contrib/Different/`, `ZInQKernel/Contrib/LocalKW/` and
  `ZInQKernel/Contrib/KroneckerWeber/`, and by the vendored class-number files in
  `ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/ClnImq2k/`.
- `ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/`: the Lean proof of explicit lower bounds for the class
  numbers of imaginary quadratic fields in iwaokimura/cln-imq-2k (commit `ebe695355f8e8d519264040819309fb6152030fd`,
  files `lean/B4*.lean`), with the files it imports, as cln-imq-2k vendors them: openai/math
  `lean/OAI/NumberTheory/SiegelZeros` (revision `301488868beec11bfd897168433b0a64f5258559`), PrimeNumberTheoremAnd
  (commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, with the compatibility patch of openai/math) and AINTLIB
  `projects/FltRegularBernoulli` (commit `160e446617a2168c34c95bbe7a76c4105b392434`); and LeanCert (alerad/leancert,
  tag `v4.35.0`, commit `d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e`) and LeanArchitect (hanwenzhu/LeanArchitect, tag
  `v4.35.0`, commit `9f3bb53916b9d6fa05b7777389e1844f82b1c9a6`). All are under the Apache License 2.0; each
  `Vendor/<upstream>/` directory holds its upstream `LICENSE` byte for byte. Module paths are moved under
  `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`; names and namespaces are unchanged. Every file carries a
  provenance block comment; a few files have small edits for Lean v4.35.0 and Mathlib v4.35.0, each named in a
  "Modified for the Z-in-Q kernel" line of that comment. Provenance, per-file hashes and the list of modified files
  are in `ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/NOTICE.md` and the `SOURCE_MANIFEST.json` files there.
  Used by `ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/FowlerRow.lean`.

### Other vendored code under `ZInQKernel/Contrib` (index)

Each directory below carries code taken from another project and keeps its own notice files; those files, not
this index, are the authoritative record of revisions and changes. The index was compiled from the local notices
by an AI audit on 2026-11-17 ([#68](https://github.com/Deicyde/diophantine-z-q/issues/68)) and has not been
checked against the upstream repositories. Paths are relative to `ZInQKernel/Contrib/`.

| Upstream, as the local notices state it | Licence | Directories |
| --- | --- | --- |
| anthropics/fermats-last-theorem (commit `6e837e75355538c7f80bab5b956861e86c4eacc2` where a notice names one), Copyright 2026 Anthropic, PBC; it includes material from ImperialCollegeLondon/FLT and leanprover-community/flt-regular | Apache-2.0 | `CloudB2X0Transitive/Vendor/AnthropicFLT`, `CloudW02Connectedness/Vendor/AnthropicFLT`, `CloudB3W16Torsion/Vendor/AnthropicFLT`, `CloudW03NeronSurj`, `CloudB3W11AxCompletion`, `CloudB3W11AxEstimate`, `CloudB3W11Cyclotomic`, `CloudB3W11TateTrace`, `CloudB3W11TwistDescent`, `CloudR2NeronExistence`, `CloudR2NOS` |
| AxiomMath/Stacks, commit `c496df0d9beea9deaeabcea8492605f9a0a2313b` | Apache-2.0 | `CloudW01Spread`, `CloudB3W16Cartier`, `CloudB3W16Connected`, `CloudB3W16Dimension`, `CloudB3W16FiniteGroup`, `CloudB3W17bReduced`, `MulEtale`, `OneProof/EGAProperLimit`, `CloudW06PoincareRigidity/AdjoinFinset.lean`, and three files in `OneProof/HeightModelM` (`GenericFieldFibre.lean`, `HypersurfaceModel.lean`, `NoetherianFibreComponents.lean`) |
| AxiomMath/Mordell, commit `82a30cb7857f6e3cfdb1be91f5533c0ccb57d493` | Apache-2.0 | `CloudW06PoincareRigidity/Rigidity.lean` (adapted) |
| frenzymath/Jacobian-Challenge, Copyright 2026 Axel Delaval, Jie Xu and Shitan Xu | Apache-2.0 | `CloudW07JacobiansCurves` |
| Paul-Lez/HodgeConjecture, commit `2ead713179628a3c738197d5996f51c8a9c886ac`, Copyright 2026 The Formal Conjectures Authors | Apache-2.0 | `CloudB3W17Hodge` |
| chrisflav/oka, commit `9a9fc315498d58484ac1abc9668548212eb7c1ff` | Apache-2.0 | `CloudB3W17bOka`; files with Oka copyright headers also sit in `CloudB3W17bGraphScoutReverseIdeal` |
| facebookresearch/atlas-lean, commit `8860f7b55276b96e51df600021845dd5eb48f5ab` | see the local notices | `OneProof/LegendreThreeSquares`, `OneProof/JonesPall` |
| openai/math, revision `4eaee87548250b2682affda7d05d947c05554bae` | Apache-2.0 | `OneProof/MilneQuasiInverse` |

Notes on the local files, at the time of the index:

- `CloudB3W16Torsion` and `CloudW02Connectedness` keep the licence text inside `Vendor/AnthropicFLT/`, not beside
  their own `NOTICE.md`.
- `OneProof/JonesPall` keeps the licence of its dependency as `Mathlib.LICENSE`.
- `CloudB3W16FiniteGroup`, `CloudB3W17ProperCompact`, `CloudB3W17bGraphScoutReverseIdeal` and
  `CloudB3W17bOkaComparison` have a `LICENSE` and no notice file. Where they use outside code (AxiomMath/Stacks in
  the first, chrisflav/oka in the third), the file headers or `VERIFICATION.md` name the source and revision.

## Vendored viewer code

- `docs/companion/manuscript/pdf-overlay/`: the PDF overlay viewer that mathlib-initiative/formal-companion 0.2.0
  generates (commit `7c58ed8dcbf815aa108f92160aff43ba851e8f91`, Apache License 2.0). It vendors PDF.js 6.2.108
  (Apache License 2.0), Literature Links 1.0.1 (Apache License 2.0) and KaTeX 0.19.1 (MIT License). The authoritative
  record, with digests, is `docs/companion/manuscript/pdf-overlay/THIRD_PARTY.md`. The files are unmodified.

## NOTICE: vendored Selberg sieve (PrimeNumberTheoremAnd)

The files `ZInQKernel/Sieve/AuxResults.lean`, `ZInQKernel/Sieve/Basic.lean`,
`ZInQKernel/Sieve/Selberg.lean` and `ZInQKernel/Sieve/SelbergBounds.lean` are copies of
`PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/{AuxResults,Basic,Selberg,SelbergBounds}.lean` from

- source repository: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
- tag `v4.35.0`, commit `127b50e33f6033e2147921167a117af96d9ba4ea` (it pins Mathlib `v4.35.0`, the
  revision this repository uses)
- license: Apache License 2.0; the upstream license text is copied to `ZInQKernel/Sieve/LICENSE`.
  Copyright (c) 2023 Arend Mellendijk (per the file headers, which are kept unchanged).

Change made: only the `import PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.X` lines were replaced by
`import ZInQKernel.Sieve.X`. No other line was modified. The module `ZInQKernel/SieveVendor.lean`
(original to this project) imports the four files.

Adapted lemma: `ZInQ.Density.GaussSieve.prod_factors_sum_pow_mult` in
`ZInQKernel/Density/GaussSieve/SelbergSum.lean` is a copy of `Sieve.prod_factors_sum_pow_compMult` from
the same upstream file `SelbergBounds.lean` (same tag, commit and license). Change made: the name, and
the hypothesis "completely multiplicative" is weakened to "multiplicative" (one line of the proof,
`hf.isMultiplicative.map_prod`, becomes `hf.map_prod`). The file header records the origin.
