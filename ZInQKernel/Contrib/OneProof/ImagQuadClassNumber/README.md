# Imaginary quadratic class numbers: Fowler's Proposition 2·7 proved

## Status

This directory proves `HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical`, Fowler's Proposition
2·7 at the canonical order of each discriminant: if `Δ < 0` with `Δ ≡ 0, 1 mod 4` and the proper
class number `hDelta Δ` is at most `n > 0`, then `|Δ|^{1/2} ≤ 2 n² e^{21000 n²}`. The theorem is
`ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof` (`FowlerRow.lean`). It holds for every
`n`, takes no hypotheses, and uses only the standard axioms.

At 1cb22c448 it fills a field of the main proof. The imq fold
(`ZInQKernel/OneProof/H/TailZ120.lean`) defines `HDec.HSyn.OpenResearchLeaves91`, the research
bundle without `fowlerProp27PrintCanonical`, and `openResearchLeaves90_of_OpenResearchLeaves91`
fills that field with the theorem above. `ZInQ.OneProof.frozenTarget`
(`ZInQKernel/OneProof/Main.lean`) now takes `OpenResearchLeaves91` and calls the new top
`HDec.HSyn.sixContactMin_of_open113`, so its open hypotheses (bundle fields plus root arguments,
as counted in `docs/one-proof/OPEN.md`) fall from 32 to 31. The fold is recorded in
`docs/research/leaf-fold-imq-1203.md`.

## The proof

`fowlerProp27PrintCanonical_of` derives the row from three statements, each over Mathlib and Tau
Ceti notions only, and `fowlerProp27PrintCanonical_proof` applies it to their proofs:

| Statement | Proof | Content |
| --- | --- | --- |
| `G1Statement` | `classNumber_gt_general` (`ZeroGapBound.lean`) | An imaginary quadratic field `K` with `log \|d_K\| ≥ 35.0131 + 2N` has class number greater than `N`, for every `N`. It moves cln-imq-2k's certified zero gap (`B4.Cert.zero_gap_for_h2000`, from `log q ≥ 35.0131`) and its h > 2000 inequalities (`B4.ClassCert.main_2000`, `B4.ClassCert.eps_lt_2000`) to the threshold `35.0131 + 2N`, and applies `B4.h_bound_of_gap` and `B4.ClassNumber.classNumber_gt_of`. |
| `G2Statement` | `classNumber_le_card_pic` (`OrderBounds.lean`) | The class number of `K` is at most the order of the Picard group of any order of `K`. |
| `G3Statement` | `index_le_of_card_pic_le` (`OrderBounds.lean`) | An imaginary quadratic order whose Picard group has at most `n` elements has index at most `72 n²`. |

`OrderBounds.lean` works through the ray class groups of the repository's Tau Ceti copy. The
numerical step, `72 n² e^{35.0131/2 + n} ≤ 2 n² e^{21000 n²}` for `n ≥ 1`, is `numeric`
(`FowlerRow.lean`).

## Vendored code

Outside `Vendor/`, only `ZeroGapBound.lean` imports it. The certified zero gap and the
class-number bounds up to h > 2000 come from iwaokimura/cln-imq-2k; `classNumber_gt_general`,
which extends them to every `N`, is original. cln-imq-2k is vendored with what it imports:
openai/math's Siegel-zero files, 21 PrimeNumberTheoremAnd files, two AINTLIB files, and the
v4.35.0 releases of LeanCert (the closure of `LeanCert.Tactic`) and LeanArchitect, all
Apache-2.0. Its Tau Ceti imports go to the repository's Tau Ceti copy instead. `NOTICE.md` gives
the upstream revisions, file counts and changes, and each `Vendor/<upstream>/SOURCE_MANIFEST.json`
gives per-file provenance.

`scratch/imq-classnumber/HeldCheck.lean` checks that the proof uses no held constant, that the
vendored files import no held module, and that the imports of `FowlerRow.lean` reach no held
module beyond the one that `FowlerUnique.lean`, which states the row, already reaches through its
own imports.

## What remains

Nothing in this directory is assumed. Before the fold, `fowlerProp27PrintCanonical` was a
published row rated GLUE in the headline count (LEAF in the strict column): the proof of
Fowler's Proposition 2·6 uses Oesterlé's constant `C = 7000`, whose proof Oesterlé refers to
forthcoming work. The Lean proof does not use Fowler's argument, so that rating no longer matters.
