# Zero-preserving morphisms are homomorphisms: a special case of Milne's Corollary 20.2(a) proved

## Status

This directory proves `Y3Buzzard.ZeroPreservingIsHomLN`, the row `milneZeroPreservingHomLN`:
Milne, *Abelian varieties* (Arithmetic Geometry, 1986), Corollary 20.2(a), over locally noetherian
bases and in relative dimension 2. Over a locally noetherian scheme `S`, a morphism
`f : A.F ⟶ A'.F` of two false elliptic curves with `f(1) = 1` is a monoid homomorphism. A false
elliptic curve (`Y3Buzzard.FEC`) is a proper group object over `S`, smooth of relative dimension 2
with geometrically connected fibres, with an action of the maximal order `O`. The theorem is
`Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof` (`Pushforward.lean`). It takes no
hypotheses and uses only the standard axioms.

At d824401eb it fills a field of the main proof. The proof landed in fork PR #522, on the vendored
files of fork PR #521. The zero-preserving fold (`ZInQKernel/OneProof/H/TailZ122.lean`) defines
`HDec.HSyn.OpenResearchLeaves93`, the research bundle without `milneZeroPreservingHomLN`, and
`openResearchLeaves92_of_OpenResearchLeaves93` fills that field with the theorem above.
`ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) now takes `OpenResearchLeaves93` and
calls the new top `HDec.HSyn.sixContactMin_of_open115`, so its open hypotheses (bundle fields plus
root arguments, as counted in `docs/one-proof/OPEN.md`) fall from 28 to 27. The fold is recorded in
`docs/research/leaf-fold-zeropres-1204.md`.

## The proof

| File | Main result | Content |
| --- | --- | --- |
| `OfPushforward.lean` | `zeroPreservingIsHomLN_of_pushforward` | The row from `ZInQ.Contrib.MumfordRigidity.PushforwardStructureSheaf`. The kernel's `ZInQ.Contrib.MumfordRigidity.isMonHom_of_pushforward` proves it for an endomorphism of one group object; for `f : A.F ⟶ A'.F` it is applied to `g = (fst, fst ≫ f)` on the fibre product `A.F ⊗ A'.F`, which fixes the identity, and `f = (𝟙, 1) ≫ g ≫ snd`. |
| `Pushforward.lean` | `pushforwardStructureSheaf` | `𝒪_S ≅ p_*𝒪_X` for `p` proper, smooth and geometrically connected over a locally noetherian `S`: reduce to affine opens, then to the localizations at maximal ideals, then to the closed fibre, then to `H⁰` over a field, each step by a vendored theorem. |

The fibre product is proper and smooth over `S`, and geometrically connected by Mathlib's
`GeometricallyConnected.comp`: it is a base change of `A'.F → S` followed by `A.F → S`, both smooth
and so universally open. Its field fibres are geometrically integral by Tau Ceti's
`TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral`. Over a field, geometric reducedness comes
from smoothness by the kernel's `PicDict.geometricallyReduced_of_smooth`.

## Vendored code

This directory has no `Vendor/` of its own. `Pushforward.lean` imports five theorems from
`ZInQKernel/Contrib/ProperPushforward/Vendor/AnthropicFLT/`, which holds 17 files of
anthropics/fermats-last-theorem at commit 6e837e75, under Apache-2.0, with two import shims into the
`CloudW02Connectedness` copy. That directory's README lists each file with its hashes and the
upstream lakefile options the files carry, and its `SOURCE_MANIFEST.json` gives per-file provenance
and patches.

Under the held list revised on 2026-12-04, the proof reaches one held constant,
`AlgebraicGeometry.GrpObj.isSeparated_hom`, only through instance search inside the kernel's proved
rigidity lemma `fibre_point_of_field`. `frozenTarget` reached it before the fold, so the fold adds
no held use, and no held print is taken as a hypothesis. The fold note records the ruling that
accepts this use.

## What remains

Nothing in this directory is assumed. Before the fold, `milneZeroPreservingHomLN` was a published
row, LEAF in both the headline and the strict count, and one of the seven printed rows of the
abelian-projective route (`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`). Four of
those seven are now proved in Lean; `buzzardXDV15Lit`, `buzzardLemma22Full5` and `milneThm125Pts`
stay open.
