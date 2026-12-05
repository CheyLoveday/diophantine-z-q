# Torsion density: a special case of Milne's Theorem 12.5 proved

## Status

This directory proves `Y3Buzzard.MilneThm125Pts`, the row `milneThm125Pts`: Milne, *Abelian
varieties* (Arithmetic Geometry, 1986), Theorem 12.5, on points, for false elliptic curves over an
algebraically closed field. For a false elliptic curve `A` over `Spec k` with `k` algebraically
closed (`Y3Buzzard.FEC`), a prime `ℓ` invertible in `k`, and monoid endomorphisms `f`, `g` of `A`
that agree on every `ℓ`-power torsion point over `k`, `f = g`. The theorem is
`ZInQ.Contrib.TorsionDensity.milneThm125Pts_proof` (`MilneThm125.lean`). It takes no hypotheses and
uses only the standard axioms.

At 9c553e609 it fills a field of the main proof. The vendored files landed in fork PR #530, the
proof in fork PR #531 and the fold in fork PR #532. The Thm125 fold
(`ZInQKernel/OneProof/H/TailZ123.lean`) defines `HDec.HSyn.OpenResearchLeaves94`, the research
bundle without `milneThm125Pts`, and `openResearchLeaves93_of_OpenResearchLeaves94` fills that field
with the theorem above. `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) now takes
`OpenResearchLeaves94` and calls the new top `HDec.HSyn.sixContactMin_of_open116`, so its open
hypotheses (bundle fields plus root arguments, as counted in `docs/one-proof/OPEN.md`) fall from 27
to 26. The fold is recorded in `docs/research/leaf-fold-thm125-1205.md`.

## The proof

| File | Main results | Content |
| --- | --- | --- |
| `Bridges.lean` | `isAbelianVariety`, `eqLocus`, `isClosed_agreeSet`, `comp_eq_iff_mem_agreeSet` | `A` is an abelian variety over `k`, so the vendored good-reduction library's group law and `k`-points apply. The `k`-points on which `f` and `g` agree form a subgroup `eqLocus f g`, cut out on `k`-points by the closed set `agreeSet f g`, the preimage of the diagonal. |
| `MilneThm125.lean` | `comp_eq_of_forall_torsion`, `isDominant_allPoints`, `eq_of_forall_torsion`, `milneThm125Pts_proof` | The vendored density theorem `GoodReductionJacobian.AbelianSchemePropertyBundle.forall_mem_of_isClosed_of_forall_torsion_mem` gives that `eqLocus f g` is every `k`-point. The `k`-points are dense, since they contain the closed points and `A` is Jacobson, so `f = g` by Mathlib's `ext_of_isDominant_of_isSeparated`. |

The route uses the `k`-points and the Jacobson property, not the upstream companion theorem over
arbitrary bases, whose import closure carries noetherian approximation.

## Vendored code

Both files import vendored code directly. `Bridges.lean` imports one definition from
`Vendor/AnthropicFLT/` here and two theorems from the copy under `CloudB3W16Torsion`;
`MilneThm125.lean` imports one theorem from here and three from that copy. `Vendor/AnthropicFLT/`
holds 38 files of anthropics/fermats-last-theorem at commit 6e837e75, under Apache-2.0, with 24
import shims to copies already in the repository. Its README lists each file, and its
`SOURCE_MANIFEST.json` gives the upstream revision and per-file provenance, hashes and port patches.

Under the held list revised on 2026-12-04, the proof reaches six held constants, among them
`AlgebraicGeometry.GrpObj.isSeparated_hom` and two residue-trace names. `frozenTarget` reached each
of them before the fold, so the fold adds no held use, and no held print is taken as a hypothesis.
The fold note lists the six and the rulings that accept them.

## What remains

Nothing in this directory is assumed. Before the fold, `milneThm125Pts` was a published row, LEAF in
both the headline and the strict count, and one of the seven printed rows of the abelian-projective
route (`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`). Five of those seven are now
proved in Lean; `buzzardXDV15Lit` and `buzzardLemma22Full5` stay open.
