# leaf-fold-zeropres-1204: the zero-preserving fold (`milneZeroPreservingHomLN`)

Fold zeropres-fold, 2026-12-04. Base: fork main b994cec6. The fold was made in a world built at 66d9b333, and
b994cec6 changes no Lean file in `Main`'s import closure (§4). The fold adds three things: the vendored files of
`ZInQKernel/Contrib/ProperPushforward/` (vendor PR), the two proof modules of
`ZInQKernel/Contrib/OneProof/ZeroPreservingLN/` (proof PR), and this fold. This is model work; no person has reviewed
it.

Marks: **VERIFIED** means compiled, or read in a named file.

## 1. Result

**One research field leaves `ZInQ.OneProof.frozenTarget`, because Lean proves it. No new leaf enters.**

- `milneZeroPreservingHomLN`: Milne, Abelian varieties (1986), Corollary 20.2(a), over locally noetherian bases and in
  relative dimension 2. Over a locally noetherian `S`, a morphism `f : A.F ⟶ A'.F` of FECs with `f(1) = 1` is a monoid
  homomorphism (`Y3Buzzard.ZeroPreservingIsHomLN`).
- `Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof`
  (`ZInQKernel/Contrib/OneProof/ZeroPreservingLN/Pushforward.lean`) proves it, with the standard axioms only.
- The count falls from 28 to 27 open hypotheses.

| | top | research bundle | open | headline (H / outside) | strict (H / outside) |
| --- | --- | --- | --- | --- | --- |
| base | `sixContactMin_of_open114` (TailZ121) | `OpenResearchLeaves92` (20 fields) | 28 | 12 LEAF / 16 GLUE (9/14, 3/2) | 20 / 8 (16/7, 4/1) |
| fold | `sixContactMin_of_open115` (TailZ122) | `OpenResearchLeaves93` (19 fields) | 27 | 11 LEAF / 16 GLUE (8/14, 3/2) | 19 / 8 (15/7, 4/1) |

The removed row is published, and LEAF in both the headline and the strict count. It was one of the seven printed rows
of the abelian-projective route (`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`). Three of them, the
milne fold's, are already proved. Of the other three, `buzzardXDV15Lit`, `buzzardLemma22Full5` and `milneThm125Pts`
stay open. The textbook bundle, the added bundle and the binders outside the H part are unchanged.

## 2. The route

**Product reduction** (`OfPushforward.lean`).
- The kernel's `ZInQ.Contrib.MumfordRigidity.isMonHom_of_pushforward` proves the statement for endomorphisms `g` of a
  group object `F` over `S`. It needs `F → S` to be proper, smooth and geometrically connected, with geometrically
  integral field fibres, and it takes `PushforwardStructureSheaf` as an input.
- For `f : A.F ⟶ A'.F`, take `F = A.F ⊗ A'.F` (the fibre product over `S`) and `g = (fst, fst ≫ f)`.
  - `g` fixes the identity.
  - `F → S` is proper and smooth. It is geometrically connected by Mathlib's `GeometricallyConnected.comp`: it is a
    base change of `A'.F → S` followed by `A.F → S`, both smooth, hence universally open (`UniversallyOpen.of_flat`).
  - Its field fibres are geometrically integral by Tau Ceti's `TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral`.
- Then `f = (𝟙, 1) ≫ g ≫ snd`, a composite of monoid homomorphisms (Mathlib's instances for `lift`, `snd` and
  composition).

**`𝒪_S ≅ p_*𝒪_X`** (`Pushforward.lean`). The statement: `PushforwardStructureSheaf`, for `p : X → S` proper, smooth
and geometrically connected over a locally noetherian `S`.
- **Reduction to affine opens:** `bijective_app_of_forall_isAffineOpen`.
- **Then to the restriction `p⁻¹U → U`:** `bijective_app_of_bijective_appTop_morphismRestrict`, composed with
  `U ≅ Spec Γ(S, U)` (geometric connectedness is unchanged by composing with an isomorphism). `Γ(S, U)` is noetherian.
- **Over `Spec R`, `R` noetherian:** reduce to the localizations at maximal ideals (`bijective_appTop_of_forall_isMaximal`).
- **Over a noetherian local ring, `p` proper and flat:** reduce to the closed fibre
  (`bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing`).
- **Over a field:** `H⁰` of a universally closed, geometrically reduced and geometrically connected scheme is the field
  (`bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected`). Geometric reducedness
  comes from smoothness, by the kernel's `PicDict.geometricallyReduced_of_smooth`.

The five theorems are vendored from Anthropic's FLT project at 6e837e75 (vendor PR: 17 files, 2,043 upstream lines,
two import shims to the W02 vendor, one port patch; `ZInQKernel/Contrib/ProperPushforward/Vendor/AnthropicFLT/`).

## 3. The fold: a direct discharge

**Census.** An environment census of the closure of `frozenTarget` (`scratch/milne-zeropres/FoldCensus.lean`, output
`census.txt`, run at the base). The walk goes through types and values and stops at held constants, which it neither
enters nor classifies: 338,877 constants, 794 held stops.

- **Carrying bundles (6):**
  - `OpenResearchLeaves83CMJ_vk_ab`, `OpenResearchLeaves87_vk_h_ab` and `OpenResearchLeaves88_vk_h_ab`
    (`OneProof/H/AbProjChain.lean`);
  - `OpenResearchLeaves90` (TailZ119), `OpenResearchLeaves91` (TailZ120) and `OpenResearchLeaves92` (TailZ121).
- **Conversions and reader:** 5 conversions pass the field through. The one reader is
  `openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab` (AbProjChain). Its target `OpenResearchLeaves80CMJ_vk` does
  not have the field; it hands the field to `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`.
- **Other uses:** apart from the carriers and the reader, 13 declarations use `Y3Buzzard.ZeroPreservingIsHomLN`, all in
  the moduli chain (`AbelianProjective/`, `SerreRigidityZ30/`, `SmoothNormal/ChainFSA.lean`, `Y3FullThreeRepZ30/`). Each
  takes the proposition as a hypothesis, and nothing in the closure produces the field.

The field is read in one place and the proof has the field's exact type, so it is filled at the top, and no copy chain
is needed.

**Generation.** The proof has exactly the field's type, so the field is filled at the top and nothing is copied: the
shape autofold.py writes (precedents: the imq fold, TailZ120, and the milne fold, TailZ121).
`ZInQKernel/OneProof/H/TailZ122.lean` has three declarations:
- `OpenResearchLeaves93`: `OpenResearchLeaves92` without the field. It has 19 fields, with their docstrings verbatim.
- `openResearchLeaves92_of_OpenResearchLeaves93`: fills `milneZeroPreservingHomLN` with the proof and passes the other
  fields through, in structure order.
- `sixContactMin_of_open115`: the new top. It hands over to `sixContactMin_of_open114`.

`ZInQKernel/OneProof/Main.lean` changes in three places, plus a docstring paragraph:
- the import `TailZ121` becomes `TailZ122`;
- the binder `(r : HDec.HSyn.OpenResearchLeaves92)` becomes `OpenResearchLeaves93`;
- the call `sixContactMin_of_open114` becomes `sixContactMin_of_open115`.

`frozenTarget` keeps its binders in the same order.

**Generator.** `scratch/milne-zeropres/gen_zeropres_fold.py` writes the fold.
- It reads only four named files: `ZInQKernel/OneProof/H/TailZ121.lean`, `ZInQKernel/OneProof/Main.lean`,
  `docs/one-proof/kinds.tsv` and `docs/one-proof/claims.tsv`.
- Every drop and substitution asserts its exact count.
- The new conversion's field list is asserted to equal the existing conversion's pass-through list.
- claims.tsv is asserted to have no row for the field.

The record edits come from `scratch/milne-zeropres/records_zeropres_fold.py`, also with asserted substitutions on named
files.

## 4. Checks (VERIFIED; outputs in `scratch/milne-zeropres/`)

- **Build:** `lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges` succeeds at the base and after the
  fold, with no error. The fold adds `TailZ122`, which imports the proof module, and rebuilds `Main`. `TailZ122`
  compiles with `-DwarningAsError=true -DautoImplicit=false`, printing only its axioms line, as do the two proof modules
  (no output).
- **Axioms:** `#print axioms ZInQ.OneProof.frozenTarget` is `[propext, Classical.choice, Quot.sound]`. Its type, as
  `DumpCompact.lean` prints it, takes `r : HDec.HSyn.OpenResearchLeaves93`. The new top, the conversion and the proof
  have the same axioms (`FoldCheck-output.txt`).
- **Hash guard** (`scratch/one-proof/DumpCompact.lean`, then `cmp_hashes.py`; output `cmp_hashes.txt`):
  - before 25,798 constants, after 25,825;
  - only before 0; only after 27, all in `ZInQKernel.OneProof.H.TailZ122`;
  - exactly one constant changed: `ZInQ.OneProof.frozenTarget`.
- **Closure** (`FoldCheck.lean`, against the base walk `BaseWalk.lean`; both walk through types and values and stop at
  held constants before any lookup):
  - at the base, 338,877 constants and 794 held stops; after, 339,125 and 794;
  - every held stop after the fold is a held stop of the base;
  - the kinds rows after the fold (27, from `openHyps`) are the base's 28 without `Y3Buzzard.ZeroPreservingIsHomLN`;
  - the print-row statements reached after the fold (44) are all reached at the base.
- **New constants:** 248 constants reached after the fold are not reached at the base. They come from 27 modules: the
  two proof modules, the 17 vendored modules, `TailZ122`, `MumfordRigidity`, `PicDictionary` and five Mathlib modules.
  The statements among them are:
  - the new generation `OpenResearchLeaves93`, whose fields are base kinds rows;
  - six auxiliary type definitions inside the vendored solution namespaces;
  - `ZInQ.Contrib.MumfordRigidity.PushforwardStructureSheaf`, now proved.

  None is a hypothesis of `frozenTarget`.
- **OpenStatements:** 28 before, 27 after. The base regeneration of `open-statements.json` is byte-identical to the
  committed file.
- **render_open:** `render_open.py`, then `render_open.py --check`, both with a site hygiene file. The check reports
  "ok: 27 open hypotheses, all classified; 4 generated files up to date". Its two notes are about legacy AI-READ rows of
  `pazukiCor13Upper` and `hRC`, which this fold does not touch. The regenerated count block reads "11 LEAF / 16 GLUE of
  the 27 open hypotheses (8/14 in the H part, 3/2 outside it)", with strict 19 / 8 (15/7, 4/1).
- **`#discharges`** (`scratch/contrib-kit/DischargesTest.lean`, before and after):
  - The base output is byte-identical to the committed `DischargesTest-output.txt`: 28 open hypotheses, 59,699
    theorems checked, 611 discharge one.
  - After: 27, 59,705 and 603. The 6 more theorems checked are the glue theorems the fold adds to `Main`'s closure.
  - With the bundle label `OpenResearchLeaves92` read as `OpenResearchLeaves93`, the only differences are the summary
    line and the 8 DISCHARGES entries of the removed field (`DischargesTest-normalized.diff`). Seven of them are
    self-matches of its carrying bundles; the eighth is the existing reduction `Y3Buzzard.zeroPreservingIsHomLN_of`.
- **Generated files:** no `sorry` or `native_decide`. The word "admits" occurs in a copied docstring.
- **Drift:** the world was built at 66d9b333, and the fold's base is b994cec6. The blob ids
  (`git cat-file --batch-check`) of all 11,907 `ZInQKernel` modules in `Main`'s import closure agree at the two
  commits. Of the fold's named inputs, only `docs/research/README.md` differs, outside the passage the fold touches.

## 5. Size

| file | lines | kind |
| --- | --- | --- |
| `ZInQKernel/Contrib/OneProof/ZeroPreservingLN/OfPushforward.lean` | 71 | product reduction (proof PR) |
| `ZInQKernel/Contrib/OneProof/ZeroPreservingLN/Pushforward.lean` | 76 | `𝒪_S ≅ p_*𝒪_X` and the proof (proof PR) |
| `ZInQKernel/Contrib/ProperPushforward/Vendor/AnthropicFLT/` | 17 files (2,043 upstream lines), 2 shims, metadata | vendor PR |
| `ZInQKernel/OneProof/H/TailZ122.lean` | 178 | generated: new generation, conversion, top |
| `ZInQKernel/OneProof/Main.lean` | +11 / −3 | generated substitutions and paragraph |
| `docs/one-proof/kinds.tsv` | −1 row | generated |
| `scratch/milne-zeropres/` | scripts, checks and outputs | replay |

The glue adds no global instance: one `attribute [local instance] Y3Buzzard.FEC.grp`. It contains no `sorry`, `admit`,
`native_decide` or `set_option`, and compiles with `-DwarningAsError=true -DautoImplicit=false` with no output.

## 6. Held material

- **Vendored code:** the vendor PR adds 17 files of Anthropic's FLT project at 6e837e75 (Apache-2.0), with the notices
  and manifest of the repository's AFLT vendors (`ZInQKernel/Contrib/ProperPushforward/Vendor/AnthropicFLT/`). Each
  file is byte-identical to upstream apart from the relocation, plus one two-line port patch. Their only instance is
  the Prop-valued `AdicCompletion.instIsLocalRingMaximalIdeal`. Their option lines are the upstream lakefile's four
  options; `backward.isDefEq.respectTransparency.types false` among them is an upstream elaborator option, not
  soundness-affecting. They are proved Lean code with no hypotheses of `frozenTarget`, and none of it is counted as
  literature.
- **Held material** (`scratch/milne-zeropres/ProofCheck.lean`, output `ProofCheck-output.txt`, run at the base). The
  held test is the authoritative held list revised on 2026-12-04:
  - by defining module: `CloudB3RC53.Prints` and below, any module name containing `PrintsArith`, `Transgression`,
    `KatoBridge` or `HeckePin`, and the `CloudW07JacobiansCurves` component;
  - then by name: the `ZInQ.Contrib.CloudB3RC53.CST` prefix, residue-trace names, `coreStringLength`, `KatoBridge` and
    `HeckePin`.

  The walk goes through types, values and the constructors of inductives, and stops at each held constant before any
  lookup.
  - **From the glue theorems:** 62,187 constants and **one held constant, `AlgebraicGeometry.GrpObj.isSeparated_hom`**
    (defining module `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Group.Separated`).
    - Its only path runs `zeroPreservingIsHomLN_of_pushforward → MumfordRigidity.isMonHom_of_pushforward →
      defect_eq_one_of_pushforward → fibre_point_of_field → GrpObj.isSeparated_hom`. Instance search inside the
      kernel's proved `fibre_point_of_field` picks it up for the separatedness that field-level rigidity needs.
    - `frozenTarget`'s closure at the base reaches it too, so the held delta is 0, and no held print is taken as a
      hypothesis.
    - **Ruling:** the integrating AI agent, under the maintainer's delegation, ruled this use acceptable on 2026-12-04
      (inherited through an existing proved consumer).
  - **Watch list** (silent pickups, by defining module): from the glue, only `GrpObj.isSeparated_hom`.
    `IsRegularLocalRing.isDomain` (vendored Jacobian library) is reached by `frozenTarget`'s closure before and after
    the fold, through the milne fold's torsion count, and not from the glue. The two `PrintsArith` instances are not
    reached.
  - **Held look-alikes:** the vendored Jacobian library also declares `AlgebraicGeometry.Smooth.geometricallyReduced`
    and `AlgebraicGeometry.Smooth.geometricallyIntegral`, both held. The glue does not use them; it names the
    non-held `PicDict.geometricallyReduced_of_smooth` and `TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral` in
    full.

## 7. Records

- `docs/one-proof/kinds.tsv`: row `milneZeroPreservingHomLN` removed.
- `docs/one-proof/claims.tsv`: no row named the field; unchanged.
- `docs/one-proof/reviews.tsv`: the field's AI-READ row (adversarial reading of 2026-11-26, unit U5) moved to
  `reviews-retired.tsv`. render_open requires reviews rows to name open hypotheses.
- `docs/one-proof/credits.tsv`: one row, fold `zeropres-fold`. Its url column is to name this fold's pull request, and
  its commit column the fold commit.
- Regenerated by `render_open.py`:
  - `docs/one-proof/OPEN.md`;
  - `pages-wanted.md`;
  - the worked example of `docs/one-proof/CONTRIBUTING.md`;
  - the count block of `STATUS.md`: headline 11 LEAF / 16 GLUE of 27 (8/14, 3/2), and the H-part line and the strict
    column.

  `open-statements.json` is regenerated by `OpenStatements.lean`.
- `STATUS.md`:
  - the H-part counts (23 → 22) and the statement count (28 → 27);
  - the top theorem and the bundle name;
  - the Shimura-curve area: 8 → 7 statements, and its sentence on the integral model (three printed statements; the
    route's four other statements of Milne, now including Corollary 20.2(a), proved in Lean).
- `README.md`: the open count (28 → 27) and the H-part count (23 → 22).
- `docs/research/README.md`: this note's entry under Audits and reviews (59 → 60).
- The PR body carries the line `Removes-rows: milneZeroPreservingHomLN`.
