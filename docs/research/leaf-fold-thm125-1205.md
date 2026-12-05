# leaf-fold-thm125-1205: the Thm125 fold (`milneThm125Pts`)

Fold thm125-fold, 2026-12-05. Base: fork main dee29f9a. The fold was made in a world built at 0f52317a, applied at
main 1d9d17f0 and replayed at dee29f9a; neither commit changes a Lean file in `Main`'s import closure (§4). The fold
adds three things: the vendored files of
`ZInQKernel/Contrib/TorsionDensity/Vendor/AnthropicFLT/` (vendor PR), the two proof modules
`ZInQKernel/Contrib/TorsionDensity/Bridges.lean` and `MilneThm125.lean` (proof PR), and this fold. This is model work;
no person has reviewed it.

Marks: **VERIFIED** means compiled, or read in a named file.

## 1. Result

**One research field leaves `ZInQ.OneProof.frozenTarget`, because Lean proves it. No new leaf enters.**

- `milneThm125Pts`: Milne, Abelian varieties (1986), Theorem 12.5, on points. For a false elliptic curve `A` over
  `Spec k`, `k` algebraically closed, a prime `ℓ` invertible in `k`, and monoid endomorphisms `f`, `g` of `A` that agree
  on every `ℓ`-power torsion point over `k`, `f = g` (`Y3Buzzard.MilneThm125Pts`).
- `ZInQ.Contrib.TorsionDensity.milneThm125Pts_proof` (`ZInQKernel/Contrib/TorsionDensity/MilneThm125.lean`) proves it,
  with the standard axioms only.
- The count falls from 27 to 26 open hypotheses.

| | top | research bundle | open | headline (H / outside) | strict (H / outside) |
| --- | --- | --- | --- | --- | --- |
| base | `sixContactMin_of_open115` (TailZ122) | `OpenResearchLeaves93` (19 fields) | 27 | 11 LEAF / 16 GLUE (8/14, 3/2) | 19 / 8 (15/7, 4/1) |
| fold | `sixContactMin_of_open116` (TailZ123) | `OpenResearchLeaves94` (18 fields) | 26 | 10 LEAF / 16 GLUE (7/14, 3/2) | 18 / 8 (14/7, 4/1) |

The removed row is published, and LEAF in both the headline and the strict count. It was one of the seven printed rows
of the abelian-projective route (`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`). Four of them, the
milne fold's three and the zero-preserving fold's, are already proved; of the other two, `buzzardXDV15Lit` and
`buzzardLemma22Full5` stay open. The textbook bundle, the added bundle and the binders outside the H part are
unchanged.

## 2. The route

**Bridges** (`Bridges.lean`). With `A.F` made a group object by the local instance `Y3Buzzard.FEC.grp`:
- `isAbelianVariety`: the fibre `A.F` over `Spec k` is an abelian variety (proper, smooth, geometrically integral:
  integral by the vendored good-reduction library's `isIntegral_of_smooth_of_geometricallyConnected`), so the
  good-reduction library's relative group law applies (`law`, `law_commutative`).
- `Pts A`: the `k`-points in the vendored `AlgPoints` form, with `toOverHom` (additive, injective) to the points
  `Over.mk t₀ ⟶ A.F`, `t₀ = Spec.map (algebraMap k k)`.
- `eqLocus f g`: the points on which `f` and `g` agree, an additive subgroup; `agreeSet f g`: the preimage of the
  diagonal under `(f, g)`, closed since `A.F` is separated over `k`; `comp_eq_iff_mem_agreeSet`: a `k`-point `x` has
  `x ≫ f = x ≫ g` exactly when the image of the closed point lies in `agreeSet f g` (Mathlib's
  `ext_of_apply_closedPoint_eq`).

**Density** (`MilneThm125.lean`).
- `comp_eq_of_forall_torsion`: the vendored density theorem
  `GoodReductionJacobian.AbelianSchemePropertyBundle.forall_mem_of_isClosed_of_forall_torsion_mem` (a subgroup of the
  `k`-points that is cut out by a closed set and contains the `ℓ`-power torsion contains every `k`-point) applied to
  `eqLocus f g` and `agreeSet f g`, with the fibre dimension from the good-reduction library's
  `topologicalKrullDim_preimage_singleton_eq`.
- `isDominant_allPoints`: the coproduct of all `k`-points is dominant. Every closed point of `A.F` is a `k`-point
  (`exists_over_hom_base_closedPoint_eq_of_isClosed_singleton`), and the closed points are dense, `A.F` being locally
  of finite type over a field, hence Jacobson (`jacobsonSpace_of_locallyOfFiniteType`, Mathlib's
  `closure_closedPoints`).
- `eq_of_forall_torsion`: as `A.F` is reduced and separated over `k`, morphisms over `k` that agree after a dominant
  map are equal (Mathlib's `ext_of_isDominant_of_isSeparated`).

The density theorem is vendored from Anthropic's FLT project at 6e837e75 (vendor PR: 38 files, 6,538 upstream lines,
24 import shims to existing copies, four kinds of port patch; `ZInQKernel/Contrib/TorsionDensity/Vendor/AnthropicFLT/`).
The route does not use the companion theorem over arbitrary bases, whose closure carries noetherian approximation; it
uses the `k`-points and the Jacobson property instead.

## 3. The fold: a direct discharge

**Census.** An environment census of the closure of `frozenTarget` (`scratch/milne-thm125/FoldCensus.lean`, output
`census.txt`, run at the base). The walk follows walk rule 24 (types and values, inductives to their constructors,
`all` and recursor, constructors to their inductive, recursors to `all`) and stops at held constants, which it neither
enters nor classifies: 341,409 constants, 794 held stops.

- **Carrying bundles (7):**
  - `OpenResearchLeaves83CMJ_vk_ab`, `OpenResearchLeaves87_vk_h_ab` and `OpenResearchLeaves88_vk_h_ab`
    (`OneProof/H/AbProjChain.lean`);
  - `OpenResearchLeaves90` (TailZ119), `OpenResearchLeaves91` (TailZ120), `OpenResearchLeaves92` (TailZ121) and
    `OpenResearchLeaves93` (TailZ122).
- **Conversions and reader:** 6 conversions pass the field through. The one reader is
  `openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab` (AbProjChain). Its target `OpenResearchLeaves80CMJ_vk` does
  not have the field; it hands the field to `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`.
- **Other uses:** apart from the carriers and the reader, 6 declarations use `Y3Buzzard.MilneThm125Pts`, all in the
  moduli chain (`AbelianProjective/Interfaces`, `AbelianProjective/Assembly`, `SerreRigidityZ30`,
  `SerreRigidityZ30/Rigidity`, and two in `SmoothNormal/ChainFSA`). Each takes the proposition as a hypothesis, and
  nothing in the closure produces the field.

The field is read in one place and the proof has the field's exact type, so it is filled at the top, and no copy chain
is needed.

**Generation.** The shape autofold.py writes (precedents: the imq fold, TailZ120, the milne fold, TailZ121, and the
zero-preserving fold, TailZ122). `ZInQKernel/OneProof/H/TailZ123.lean` has three declarations:
- `OpenResearchLeaves94`: `OpenResearchLeaves93` without the field. It has 18 fields, with their docstrings verbatim.
- `openResearchLeaves93_of_OpenResearchLeaves94`: fills `milneThm125Pts` with the proof and passes the other fields
  through, in structure order.
- `sixContactMin_of_open116`: the new top. It hands over to `sixContactMin_of_open115`.

`ZInQKernel/OneProof/Main.lean` changes in three places, plus a docstring paragraph:
- the import `TailZ122` becomes `TailZ123`;
- the binder `(r : HDec.HSyn.OpenResearchLeaves93)` becomes `OpenResearchLeaves94`;
- the call `sixContactMin_of_open115` becomes `sixContactMin_of_open116`.

`frozenTarget` keeps its binders in the same order.

**Generator.** `scratch/milne-thm125/gen_thm125_fold.py` writes the fold.
- It reads only four named files: `ZInQKernel/OneProof/H/TailZ122.lean`, `ZInQKernel/OneProof/Main.lean`,
  `docs/one-proof/kinds.tsv` and `docs/one-proof/claims.tsv`.
- Every drop and substitution asserts its exact count.
- The new conversion's field list is asserted to equal the existing conversion's pass-through list.
- claims.tsv is asserted to have no row for the field.

The record edits come from `scratch/milne-thm125/records_thm125_fold.py`, also with asserted substitutions on named
files.

## 4. Checks (VERIFIED; outputs in `scratch/milne-thm125/`)

- **Build:** `lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges` succeeds at the base and after the
  fold, with no error. The fold adds `TailZ123`, which imports the proof module, and rebuilds `Main`. `TailZ123`
  compiles with `-DwarningAsError=true -DautoImplicit=false`, printing only its axioms line, as do the two proof modules
  (no output); every build and strict compile is listed in `build-summary.md` (exit code and error count only).
- **Axioms:** `#print axioms ZInQ.OneProof.frozenTarget` is `[propext, Classical.choice, Quot.sound]`. Its type, as
  `DumpCompact.lean` prints it, takes `r : HDec.HSyn.OpenResearchLeaves94`. The new top, the conversion and the proof
  have the same axioms (`FoldCheck-output.txt`).
- **Fidelity:** the type of `milneThm125Pts_proof` is `Expr ==` to the codomain of the field projection
  `HDec.HSyn.OpenResearchLeaves93.milneThm125Pts` that the conversion fills: `true` (`FoldCheck-output.txt`; also
  `ProofCheck-output.txt`, item 7, at the base).
- **Hash guard** (`scratch/one-proof/DumpCompact.lean`, then `cmp_hashes.py`; output `cmp_hashes.txt`):
  - before 25,825 constants, after 25,851;
  - only before 0; only after 26, all in `ZInQKernel.OneProof.H.TailZ123`;
  - exactly one constant changed: `ZInQ.OneProof.frozenTarget`.
- **Closure** (`FoldCheck.lean`, against the base walk `BaseWalk.lean`; both follow walk rule 24 and stop at held
  constants before any lookup):
  - at the base, 341,409 constants, 794 held stops and 2 watch-list hits; after, 342,078, 794 and the same 2;
  - every held stop after the fold is a held stop of the base, and every watch-list hit a hit of the base;
  - the kinds rows after the fold (26, from `openHyps`) are the base's 27 without `Y3Buzzard.MilneThm125Pts`;
  - the print-row statements reached after the fold (43) are all reached at the base.
- **New constants:** 669 constants reached after the fold are not reached at the base. They come from 39 modules: the
  two proof modules, 33 vendored modules, three modules of the vendored good-reduction library (W16) and `TailZ123`.
  The statements among them (types ending in a sort) are:
  - the new generation `OpenResearchLeaves94`, whose fields are base kinds rows;
  - `ZInQ.Contrib.TorsionDensity.Pts` and `KPt` (the `k`-points, two type definitions of the glue);
  - three type definitions of the vendored files: `GoodReductionJacobian.RelativeGroupLaw.AlgPoints`,
    `AlgebraicGeometry.RiemannForm.Pt` and an auxiliary type inside a vendored solution namespace.

  None is a hypothesis of `frozenTarget`.
- **OpenStatements:** 27 before, 26 after. The base regeneration of `open-statements.json` is byte-identical to the
  committed file.
- **render_open:** `render_open.py`, then `render_open.py --check`, both with a site hygiene file. The check reports
  "ok: 26 open hypotheses, all classified; 4 generated files up to date". Its two notes are about legacy AI-READ rows of
  `pazukiCor13Upper` and `hRC`, which this fold does not touch. The regenerated count block reads "10 LEAF / 16 GLUE of
  the 26 open hypotheses (7/14 in the H part, 3/2 outside it)", with strict 18 / 8 (14/7, 4/1).
- **`#discharges`** (`scratch/contrib-kit/DischargesTest.lean`, before and after):
  - The base output is byte-identical to the committed `DischargesTest-output.txt`: 27 open hypotheses, 59,705
    theorems checked, 603 discharge one.
  - After: 26, 59,705 and 596. The glue theorems lie outside the namespaces the kit checks, so the count of theorems
    checked is unchanged.
  - With the bundle label `OpenResearchLeaves93` read as `OpenResearchLeaves94`, the only differences are the summary
    line and the 7 DISCHARGES entries of the removed field, all self-matches of its older carrying bundles
    (`DischargesTest-normalized.diff`).
- **Generated files:** no `sorry` or `native_decide`. The word "admits" occurs in a copied docstring.
- **Drift:** the world was built at 0f52317a; the fold was applied at 1d9d17f0 and replayed at dee29f9a, its base. The
  blob ids (`git cat-file --batch-check`) of all `ZInQKernel` modules of the after-fold closure agree at the three
  commits, apart from the 64 modules this work adds, and the replay rebuilt nothing. Of the fold's named inputs, only
  `docs/one-proof/kinds.tsv` (the `hRC` row) and `docs/research/README.md` differ between 0f52317a and dee29f9a, outside
  the passages the fold touches; `docs/one-proof/OPEN.md` is regenerated. At dee29f9a the generator and the records
  script, unmodified, write the same `TailZ123.lean` and `Main.lean` byte for byte and the same edits to `kinds.tsv`
  and `docs/research/README.md`; `STATUS.md`, `README.md`, the reviews, credits and `CONTRIBUTING.md` files,
  `open-statements.json` and the `#discharges` output are byte-identical to those of the 1d9d17f0 run, and `OPEN.md`
  differs from it only by the upstream `hRC` row and its render stamp.

## 5. Size

| file | lines | kind |
| --- | --- | --- |
| `ZInQKernel/Contrib/TorsionDensity/Bridges.lean` | 168 | FEC to relative group law, `k`-points, agreement set (proof PR) |
| `ZInQKernel/Contrib/TorsionDensity/MilneThm125.lean` | 130 | density, Jacobson step and the proof (proof PR) |
| `ZInQKernel/Contrib/TorsionDensity/Vendor/AnthropicFLT/` | 38 files (6,538 upstream lines), 24 shims, metadata | vendor PR |
| `ZInQKernel/OneProof/H/TailZ123.lean` | 166 | generated: new generation, conversion, top |
| `ZInQKernel/OneProof/Main.lean` | +10 / −3 | generated substitutions and paragraph |
| `docs/one-proof/kinds.tsv` | −1 row | generated |
| `scratch/milne-thm125/` | scripts, checks and outputs | replay |

The glue adds no global instance: `attribute [local instance] Y3Buzzard.FEC.grp` and the local instance
`isAbelianVariety`. It contains no `sorry`, `admit`, `native_decide` or `set_option`, and compiles with
`-DwarningAsError=true -DautoImplicit=false` with no output.

## 6. Held material

- **Vendored code:** the vendor PR adds 38 files of Anthropic's FLT project at 6e837e75 (Apache-2.0), with the notices
  and manifest of the repository's AFLT vendors (`ZInQKernel/Contrib/TorsionDensity/Vendor/AnthropicFLT/`), and 24
  import shims to copies already in the repository (the good-reduction library W16, and the B2X0, W02, CharPolyPort and
  CuspFormIntegralBasis vendors). Each file is byte-identical to upstream apart from the relocation, plus the port
  patches listed per file in `SOURCE_MANIFEST.json`: two references renamed to the repository's copies of two upstream
  theorems, which carry the suffix `FLT`; one line removed from `Def_EllipticCurve_TateModule` (on the target Mathlib
  `convert` already closes the goal); and 17 entries of upstream `attribute [-instance]` / `[-simp]` lines in four
  files removed, each naming a constant absent from that file's own import closure, so the removal changes no
  behaviour. Their 16 instances are all on vendored types (`GaloisRepAdic.V`, `ResidualGaloisRep.V`, `AlgPoints`, the
  `TateModule` subgroup) or automatic `SizeOf` instances; none is a data instance on a type from outside the vendor.
  Their option lines are the upstream lakefile's four options. They are proved Lean code with no hypotheses of
  `frozenTarget`, and none of it is counted as literature.
- **Held material.** The held test is the authoritative held list revised on 2026-12-04, applied by the kit gate:
  - by defining module: `CloudB3RC53.Prints` and below, any module name containing `PrintsArith` or `Transgression`,
    the `CloudW07JacobiansCurves` component, and module names containing `KatoBridge`, `HeckePin` or a residue trace;
  - then by name: the `ZInQ.Contrib.CloudB3RC53.CST` component or prefix, residue-trace names, `coreStringLength`,
    `KatoBridge` and `HeckePin`.

  Every walk follows walk rule 24 and stops at each held constant before any lookup. The vendored Jacobian library and
  the vendored good-reduction library declare some names twice (among those reached here, `IsRegularLocalRing.isDomain`
  and `topologicalKrullDim.eq_1`); an environment attributes such a name to the module imported first
  (`ModAttr.lean`, output `ModAttr-output.txt`), so the held classification of these names depends on the import order.
  The authoritative walks are therefore made in `Main`'s environment after the fold, where the glue and the vendored
  files are imported as they will land:
  - **From the glue (31 constants; `GlueHeldMain.lean`, output `GlueHeldMain-output.txt`):** 115,384 constants and
    **six held constants**, all held stops of `frozenTarget`'s closure at the base and after the fold, so the held delta
    is 0, and no held print is taken as a hypothesis:
    - `AlgebraicCurve.residueTraceCompletionCommute` and
      `ModularCurve.KwF4R1V391a.KwF4R1V391aResidueTraceCompletionCommute` (the vendored good-reduction library; held by
      name);
    - `AlgebraicGeometry.GrpObj.isSeparated_hom`, `AlgebraicGeometry.Scheme.Hom.finrank_eq_zero_of_isEmpty`,
      `IsRegularLocalRing.isDomain` and `topologicalKrullDim.eq_1` (attributed to the vendored Jacobian library
      `CloudW07JacobiansCurves`; the last three also have copies in the good-reduction library).
    - **Rulings:** the integrating AI agent, under the maintainer's delegation, ruled all six acceptable earlier: the
      residue-trace name, `finrank_eq_zero_of_isEmpty`, `IsRegularLocalRing.isDomain` and `topologicalKrullDim.eq_1`
      for the milne fold (2026-12-03), the second residue-trace name with the revised held list (2026-12-04), and
      `GrpObj.isSeparated_hom` for the zero-preserving fold (2026-12-04), each as inherited through existing proved
      consumers.
  - **From the vendored files (800 constants of the 38 modules; `VendorHeld.lean`, output `VendorHeld-output.txt`):**
    118,424 constants and five held constants: the six above without `GrpObj.isSeparated_hom`, which only the glue
    reaches.
  - **Watch list** (silent pickups, by defining module): from the glue, `GrpObj.isSeparated_hom` and
    `IsRegularLocalRing.isDomain`; both are reached by `frozenTarget`'s closure before the fold. The two `PrintsArith`
    instances are not reached. The walkers here flag the watch list by comparing a constant's name with the names as
    listed in walk rule 23, together with its defining module; the reviewer's corrected full-name matcher supersedes that
    test for this receipt. Independently of the matcher, every watch-list item has a held defining module, so a reached
    item is recorded by its full name among the held stops: the glue's six held stops and the vendored files' five
    contain no `PrintsArith` constant, and the held stops of `frozenTarget`'s closure are the same 794 before and after
    the fold.
  - **The proof check's environment** (`ProofCheck.lean`, which imports the glue before `Main`): there the two shared
    names `IsRegularLocalRing.isDomain` and `topologicalKrullDim.eq_1` are attributed to the good-reduction library and
    are not held, so the glue walk enters that library's `IsRegularLocalRing.isDomain` and stops at
    `IsRegularLocalRing.isDomain_of_spanFinrank_eq` (vendored Jacobian library) instead: five held stops, all among the
    793 held stops that `frozenTarget`'s walk finds in that environment (held delta 0 there as well). The integrating
    agent ruled that name acceptable on 2026-12-05, as `frozenTarget` already reaches it.

## 7. Records

- `docs/one-proof/kinds.tsv`: row `milneThm125Pts` removed.
- `docs/one-proof/claims.tsv`: no row named the field; unchanged.
- `docs/one-proof/reviews.tsv`: the field's AI-READ row (adversarial reading of 2026-11-26, unit U10) moved to
  `reviews-retired.tsv`. render_open requires reviews rows to name open hypotheses.
- `docs/one-proof/credits.tsv`: one row, fold `thm125-fold`. Its url column is to name this fold's pull request, and
  its commit column the fold commit.
- Regenerated by `render_open.py`:
  - `docs/one-proof/OPEN.md`;
  - the worked example of `docs/one-proof/CONTRIBUTING.md`;
  - the count block of `STATUS.md`: headline 10 LEAF / 16 GLUE of 26 (7/14, 3/2), and the H-part line and the strict
    column.

  `pages-wanted.md` is unchanged. `open-statements.json` is regenerated by `OpenStatements.lean`.
- `STATUS.md`:
  - the H-part counts (22 → 21) and the statement count (27 → 26);
  - the top theorem and the bundle name;
  - the Shimura-curve area: 7 → 6 statements, and its sentence on the integral model (two printed statements of
    Buzzard; the route's five statements of Milne, now including Theorem 12.5 on points, proved in Lean).
- `README.md`: the open count (27 → 26) and the H-part count (22 → 21).
- `docs/research/README.md`: this note's entry under Audits and reviews (60 → 61).
- The PR body carries the line `Removes-rows: milneThm125Pts`.
