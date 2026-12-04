# leaf-fold-milne-1203: the milne fold (`milneTorsionCount`, `milneProp207At3`, `milneProp207At5`)

Fold milne-fold, 2026-12-03. Base: fork main 68768547, with the two proof modules added. The fold was first made on
1cb22c44 and replayed on 1a4f2f51, 1591f22a, f1f1d001 and 68768547, none of which changes a Lean file in `Main`'s import closure
(§4). This is model work; no person has reviewed it.

Marks: **VERIFIED** means compiled, or read in a named file.

## 1. Result

**Three research fields leave `ZInQ.OneProof.frozenTarget`, because Lean proves them. No new leaf enters.**

- `milneTorsionCount`: Milne, Abelian varieties (1986), Remark 8.4 with Theorem 8.2, at g = 2, on the geometric
  fibres of a false elliptic curve over a Z[1/30]-scheme (`Y3Buzzard.MilneRem84`).
  `Y3Buzzard.Rem84.milneRem84_proof` (`ZInQKernel/Contrib/OneProof/MilneRem84.lean`) proves it.
- `milneProp207At3` and `milneProp207At5`: Milne, Proposition 20.7, at g = 2 and n = 3 and n = 5: multiplication by n
  on a false elliptic curve over a Z[1/30]-scheme is finite and étale (`Y3Buzzard.MilneProp207 3`, `… 5`).
  `Y3Buzzard.Prop207.milneProp207_three` and `Y3Buzzard.Prop207.milneProp207_five`
  (`ZInQKernel/Contrib/OneProof/MilneProp207.lean`) prove them.
- All three proofs use the standard axioms only. The count falls from 31 to 28 open hypotheses.

| | top | research bundle | open | headline (H / outside) | strict (H / outside) |
| --- | --- | --- | --- | --- | --- |
| base | `sixContactMin_of_open113` (TailZ120) | `OpenResearchLeaves91` (23 fields) | 31 | 15 LEAF / 16 GLUE (12/14, 3/2) | 23 / 8 (19/7, 4/1) |
| fold | `sixContactMin_of_open114` (TailZ121) | `OpenResearchLeaves92` (20 fields) | 28 | 12 LEAF / 16 GLUE (9/14, 3/2) | 20 / 8 (16/7, 4/1) |

The three rows removed are published, LEAF in the headline count and LEAF in the strict count. They were three of the
seven printed rows of the abelian-projective route (`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`);
the other four (`buzzardXDV15Lit`, `buzzardLemma22Full5`, `milneThm125Pts`, `milneZeroPreservingHomLN`) stay open.

The textbook bundle, the added bundle and the binders outside the H part are unchanged.

## 2. The routes

**`milneTorsionCount`.** Let `s : Spec k ⟶ S` be a geometric point, `k` algebraically closed, and `n` with
`(n : k) ≠ 0`.

- The base change `A.pullback s` (`Y3FullThreeRepZ30/FECPullback.lean`) is a false elliptic curve over `Spec k`.
  With its group law it is an abelian variety over `k` in the sense of `PkgI2.IsAbelianVariety`: it is proper and
  smooth, and it is geometrically integral because it is smooth, geometrically connected and has the unit section,
  over an algebraically closed field (`AlgebraicGeometry.isIntegral_of_smooth_of_geometricallyConnected` and
  `AlgebraicGeometry.geometricallyIntegral_of_isAlgClosed`, both from the vendored good-reduction library).
- Its `n`-torsion has `n ^ (2 * 2)` points: the vendored theorem
  `GoodReductionJacobian.RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero` at g = 2, read through
  main's bridges `ZInQ.Contrib.CloudB3W16Torsion.relativeLaw`, `relativeLaw_commutative` and
  `abelianSchemePropertyBundle`; the torsion points of the group object and of the relative group law correspond
  under `pointOverEquiv`, which carries powers to multiples (`pointOverEquiv_pow`).
- The `n`-torsion of the fibre over the identity is the `n`-torsion of `A` over `s`: `Y3Buzzard.fibreMap` along the
  cartesian square of the base change (`Y3FullThreeRepZ30/FibreTransfer.lean`), which respects powers and the unit.

**`milneProp207At3`, `milneProp207At5`.** Multiplication by `n` on `A` is `A.iota ↑n` (`iotaHom_natCast`).

- Over each chart `Spec R` of the affine open cover of `S`, the base change `A.pullback` with its group law is an
  abelian scheme in the sense of `PkgI2.IsAbelianScheme`, and `n` is a unit of `R` (3 and 5 divide 30, a unit of
  `Z[1/30]`, and `R` is a `Z[1/30]`-algebra). `H101DirectFieldRoute.multiplication_etale`
  (`ZInQKernel/Contrib/MulEtale/Direct/AllBase.lean`) makes multiplication by `n` étale there.
- The base change of `A.iota ↑n` along the chart is `(A.pullback _).iota ↑n`, through a cartesian square
  (`IsPullback.of_bot` with `pullback_iota_fst`). Étaleness is local on the target
  (`IsZariskiLocalAtTarget.of_openCover`, with `HasRingHomProperty.instIsZariskiLocalAtTarget`), so `A.iota ↑n` is
  étale.
- It is proper, as a morphism between proper schemes over `S` (`IsProper.of_comp`), and étale morphisms are locally
  quasi-finite (proved in the file from `Algebra.Etale`), so it is finite (`IsFinite.of_isProper_of_locallyQuasiFinite`).

No AFLT file is vendored by this fold: the torsion count uses main's copy of the good-reduction library, and the
étale step uses main's multiplication-étale module.

## 3. The fold: a direct discharge

**Census.** An environment census of the closure of `frozenTarget` (`scratch/milne-fold/FoldCensus.lean`, output
`census.txt`, run at the base). The walk goes through types and values and stops at held constants, which it neither
enters nor classifies: 338,829 constants, 792 held stops.

- **Carrying bundles (5, the same for each of the three fields):** `OpenResearchLeaves83CMJ_vk_ab`,
  `OpenResearchLeaves87_vk_h_ab` and `OpenResearchLeaves88_vk_h_ab` (`OneProof/H/AbProjChain.lean`),
  `OpenResearchLeaves90` (TailZ119) and `OpenResearchLeaves91` (TailZ120).
- **Conversions and reader:** 4 conversions pass each field through. The one reader is
  `openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab` (AbProjChain), whose target `OpenResearchLeaves80CMJ_vk` has
  none of the three fields; it hands them to `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`.
- **Other uses:** apart from the carriers and the reader, `Y3Buzzard.MilneRem84` is used by 11 declarations and
  `Y3Buzzard.MilneProp207` by 30, all in the moduli chain (`AbelianProjective/`, `BuzzardFrameRepTorsor5/`,
  `BuzzardXDV15/`, `SerreRigidityZ30/`, `SmoothNormal/ChainFSA.lean`, `Y3FullThreeRepZ30/`); each takes the
  proposition as a hypothesis. Nothing in the closure produces the fields.

The fields are read in one place, and the proofs have the fields' exact types. So they are filled at the top, and no
copy chain is needed.

**Generation.** The proofs have exactly the fields' types, so the fields are filled at the top and nothing is copied.
This is the shape autofold.py writes (precedent: the imq fold, TailZ120). `ZInQKernel/OneProof/H/TailZ121.lean` has
three declarations:

- `OpenResearchLeaves92`: `OpenResearchLeaves91` without the three fields. It has 20 fields, with their docstrings
  verbatim.
- `openResearchLeaves91_of_OpenResearchLeaves92`: fills `milneProp207At3`, `milneTorsionCount` and `milneProp207At5`
  with the three proofs and passes the other fields through, in structure order.
- `sixContactMin_of_open114`: the new top. It hands over to `sixContactMin_of_open113`.

`ZInQKernel/OneProof/Main.lean` changes in three places, plus a docstring paragraph:

- the import `TailZ120` becomes `TailZ121`;
- the binder `(r : HDec.HSyn.OpenResearchLeaves91)` becomes `OpenResearchLeaves92`;
- the call `sixContactMin_of_open113` becomes `sixContactMin_of_open114`.

`frozenTarget` keeps its binders in the same order.

**Generator.** The generator is `scratch/milne-fold/gen_milne_fold.py`; autofold.py is not used.

- It reads only four named files: `ZInQKernel/OneProof/H/TailZ120.lean`, `ZInQKernel/OneProof/Main.lean`,
  `docs/one-proof/kinds.tsv` and `docs/one-proof/claims.tsv`. It uses no glob and lists no directory.
- Each block it touches is located by its exact header line, and each header is asserted to be unique.
- Every drop and substitution asserts its exact count: each field group (with its expected type), each Main.lean
  substitution and each kinds row. claims.tsv is asserted to have no row for the three fields, and is not written.
- The new conversion's field list is asserted to equal the existing conversion's pass-through list, in the same
  order.

The record edits are made by `scratch/milne-fold/records_milne_fold.py`, also with asserted substitutions on named
files.

## 4. Checks (VERIFIED; outputs in `scratch/milne-fold/`)

- **Build:** `lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges` succeeds at the base and after the
  fold, with no error; the fold adds `TailZ121` (which imports the two proof modules) and rebuilds `Main`. The two
  proof modules also build by name, and compile with `-DwarningAsError=true` with no output, as does `TailZ121`.
- **Axioms:** `#print axioms ZInQ.OneProof.frozenTarget` is `[propext, Classical.choice, Quot.sound]`. Its type, as
  `DumpCompact.lean` prints it, takes `r : HDec.HSyn.OpenResearchLeaves92`. The three proofs have the same axioms
  (`HeldCheck-output.txt`).
- **Hash guard** (`scratch/one-proof/DumpCompact.lean`, then `cmp_hashes.py`):
  - before 25,770 constants, after 25,798;
  - only before 0; only after 28, all in `ZInQKernel.OneProof.H.TailZ121` (`cmp_hashes-detail.txt` lists them);
  - exactly one constant changed: `ZInQ.OneProof.frozenTarget`.

  DumpCompact hashes the constants of the `ZInQKernel.OneProof` modules. The proof modules are new files under
  `ZInQKernel/Contrib/OneProof/`, and no existing Lean file other than `Main.lean` changes.
- **Closure** (`FoldCheck.lean`):
  - `OpenResearchLeaves92` has 20 fields, exactly the fields of `OpenResearchLeaves91` without these three;
  - `frozenTarget` takes it and not `OpenResearchLeaves91`;
  - the closure of `frozenTarget`, walked through types and values and stopping at held constants (338,877 constants
    and 792 held stops; at the base, 338,829 and 792), contains the three proofs;
  - the axioms of `frozenTarget` (`collectAxioms`) are `propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`.
- **Walks:** every walk in the check files (`FoldCensus`, `FoldCheck`, `HeldCheck`, `PrintRowCheck`) stops at each
  held constant before any lookup, so no type or value of a held constant is read; axioms are read only with
  `collectAxioms` and `#print axioms`.
- **OpenStatements:** 31 before, 28 after. The base regeneration of `open-statements.json` is byte-identical to the
  committed file.
- **render_open:** `render_open.py`, then `render_open.py --check`, both with a site hygiene file. The check reports
  "ok: 28 open hypotheses, all classified; 4 generated files up to date". Its two notes are about legacy AI-READ rows of
  `pazukiCor13Upper` and `hRC`, which this fold does not touch.
- **`#discharges`** (`scratch/contrib-kit/DischargesTest.lean`, before and after):
  - The base output is byte-identical to the committed `DischargesTest-output.txt`: 31 open hypotheses, 59,679
    theorems checked, 632 discharge one.
  - After: 28 open hypotheses, 59,699 theorems checked, 611 discharge one. The 20 more theorems checked come from the
    modules the fold adds to `Main`'s closure.
  - With the bundle label `OpenResearchLeaves91` read as `OpenResearchLeaves92`, the only differences are the summary
    line and the 21 DISCHARGES entries of the three removed fields, the self-matches of their carrying bundles
    (`DischargesTest-normalized.diff`).
- **Held material:** `scratch/milne-fold/HeldCheck.lean` passes, with the module-based held test (§6).
- **Print rows** (`scratch/milne-fold/PrintRowCheck.lean`, output `PrintRowCheck-output.txt`): the walk from the three
  proofs, the new top and `frozenTarget`, through types and values and stopping at held constants, reaches no print row
  that `frozenTarget`'s base closure does not reach. The base is `frozenTarget` before the fold, rebuilt from the
  current one by renaming `OpenResearchLeaves92` and `sixContactMin_of_open114` back, and checked against the base
  dump's hashes of its type and value. The print-row statements the proofs reach are their own rows' statements,
  `Y3Buzzard.MilneRem84` and `Y3Buzzard.MilneProp207`, which the base reaches. Of the constants the roots reach, 49 are
  not reached by the base: the fold's own constants, `frozenTarget`, and one pre-existing theorem,
  `Y3Buzzard.fibreMap_bijective` (`Y3FullThreeRepZ30/FibreTransfer.lean`, not a statement). The only statement among
  them is the new generation `OpenResearchLeaves92`, whose 20 fields project to kinds rows the base reaches. The
  headlines of the hRC and App E records are outside `Main`'s import closure; no statement the base does not reach is
  reached, so no record row is either. The booked `NekovarProp788ii` is not reached. Held constants are not
  classified (no type of a held constant is read); every held stop of each root is a held stop of the base.
- **Generated files:** no `sorry` or `native_decide`. The word "admits" occurs in a copied docstring.
- **Replays on 1a4f2f51, 1591f22a, f1f1d001 and 68768547:** the generator and the records script ran unmodified on
  each and every assertion held. Of their inputs, these commits change only `kinds.tsv` (the text and the flag of the
  `hRC` row), `OPEN.md` (regenerated with it) and `docs/research/README.md` (the `appe-one-level-ratings` and
  `hrc-one-level-ratings` entries), outside the rows and passages the fold touches; the "Audits and reviews" count is
  still 58. The Lean
  files it adds are outside `Main`'s closure: the build reused every module, `TailZ121.lean` and `Main.lean` are
  byte-identical to the first run, and so are the after hash dump and the FoldCheck, `#discharges` and
  `OpenStatements` outputs.

## 5. Size

| file | lines | kind |
| --- | --- | --- |
| `ZInQKernel/Contrib/OneProof/MilneRem84.lean` | 129 | proof of `milneTorsionCount` |
| `ZInQKernel/Contrib/OneProof/MilneProp207.lean` | 127 | proofs of `milneProp207At3`, `milneProp207At5` |
| `ZInQKernel/OneProof/H/TailZ121.lean` | 191 | generated: new generation, conversion, top |
| `ZInQKernel/OneProof/Main.lean` | +12 / −3 | generated substitutions and paragraph |
| `docs/one-proof/kinds.tsv` | −3 rows | generated |
| `scratch/milne-fold/` | scripts, checks and outputs | replay |

The proofs add no global instance: each file has one `attribute [local instance] FEC.grp`, and the torsion count one
more local instance attribute for its own lemma. They contain no `sorry`, `admit`, `native_decide` or `set_option`,
and compile with `-DwarningAsError=true` with no output.

## 6. Held material

- **Vendored code:** this fold vendors no file. The torsion count uses main's copy of the good-reduction library
  (`ZInQKernel/Contrib/CloudB3W16Torsion/Vendor/`, from Anthropic's FLT project, with its notices) through main's
  bridges (`CloudB3W16Torsion/RelativeBridges.lean`), and the étale step uses
  `ZInQKernel/Contrib/MulEtale/Direct/AllBase.lean`. Both are proved Lean code with no hypotheses of `frozenTarget`;
  none of it is counted as literature.
- **Held material** (`scratch/milne-fold/HeldCheck.lean`, output `HeldCheck-output.txt`). The held test is
  module-based (lane-kit rule of 2026-12-03): a constant is held when its defining module
  (`Environment.getModuleIdxFor?`) is in the held set (module names containing `CloudW07JacobiansCurves`,
  `CloudB3RC53.Prints`, `PrintsArith`, `KatoBridge`, `HeckePin`, `ResidueTrace` or `residueTrace`, and every module
  whose last component is `Transgression`), or its name has the prefix `ZInQ.Contrib.CloudB3RC53.CST`; name
  substrings are reported separately and are not a test by themselves. The walk goes through types, values and the
  constructors of inductives, breadth-first with parent pointers, and stops at (does not enter) each held constant;
  the output prints the path to each stop. The check fails to compile if a result differs from its stated
  expectation. It imports only the proof modules and the assembly, which the fold does not change.
  - **Inherited modules.** The proofs import the modules of the existing chain that state the rows:
    `BuzzardFrameRepTorsor5.Defs` (`MilneRem84`), `Y3FullThreeRepZ30.TorsionRep` (`MilneProp207`), with
    `Y3FullThreeRepZ30.FECPullback`; the existing consumer `AbelianProjective.Assembly` imports all three. Their import
    closures already reach 716 held modules (the vendored Jacobian library `CloudW07JacobiansCurves`, Tau Ceti's
    `RepresentationTheory.Homological.ContCohomology.Transgression`, and the two good-reduction modules of the
    residue-trace completion lemma below). Each proof module reaches no held module beyond them.
  - **`milneProp207_three`, `milneProp207_five`:** 0 held constants (60,432 constants reached each); no name-marker hit;
    no watch-list constant (`IsRegularLocalRing.isDomain`, `PrintsArith` `instDecidableEqQbar`,
    `instDecidableEqPadic_zInQKernel`). They reach Tau Ceti's `TauCeti.IsRegularLocalRing.isDomain`
    (`ZInQKernel.Contrib.TauCeti.RingTheory.RegularLocalRing.Basic`, not held), a different constant.
  - **`milneRem84_proof`:** four held constants (113,089 constants reached), each reached only inside vendored proofs of
    the good-reduction library (paths in the output); of the watch list, only `IsRegularLocalRing.isDomain`:
    - `IsRegularLocalRing.isDomain`, defining module in the combined environment
      `CloudW07JacobiansCurves.Jacobian.RingTheory.RegularLocalRing.Domain`, also declared by
      `CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_IsRegularLocalRing_isDomain`; reached from
      `fibre_isAbelianVariety` through the vendored `AlgebraicGeometry.isIntegral_of_smooth_of_geometricallyConnected`;
    - `topologicalKrullDim.eq_1`, defining module `CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Curve.Dimension`,
      also declared by
      `CloudB3W16Torsion.Vendor.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le`;
    - `AlgebraicGeometry.Scheme.Hom.finrank_eq_zero_of_isEmpty`, defining module
      `CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Morphisms.FiniteRank`, also declared by
      `CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_RelEffCartierDivSum`;
    - `AlgebraicCurve.residueTraceCompletionCommute`, defining module
      `CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicCurve_residueTraceCompletionCommute` (a residue-trace
      module by name): the FLT project's residue-trace completion lemma, which the good-reduction library (and R2NOS)
      vendors.

    The first three are general lemmas whose names the good-reduction library's vendored modules also declare (checked
    in each module's own constant list). No held print is taken as a hypothesis. **Ruling:** the integrator ruled this
    use acceptable on 2026-12-03, the three duplicate names at 20:44Z (W16-vendored duplicates reached only inside
    W16's vendored proofs) and the residue-trace completion lemma at 21:14Z; the check prints this next to the walk
    output.
  - The vendored torsion-count theorem's import closure (12,954 modules) has no held module other than the two
    good-reduction modules of the residue-trace completion lemma, and the multiplication-étale module's closure
    (5,718 modules) has none.
  - **Revised held list (2026-12-04).** The authoritative held list revised on 2026-12-04 matches the residue
    trace by constant name rather than by module name, and `Transgression` in any module name. Rerun with it,
    `milneRem84_proof` reaches one more held constant,
    `ModularCurve.KwF4R1V391a.KwF4R1V391aResidueTraceCompletionCommute` (defining module
    `CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicCurve_TateResidueCurrency`, held by its name),
    reached only inside the good-reduction library's vendored proof of
    `AlgebraicCurve.residueTheoremK_of_isAlgClosed`; `frozenTarget`'s closure before the fold reaches it too, so the
    held delta stays 0, and no held print is taken as a hypothesis. The integrating AI agent, under the maintainer's
    delegation, ruled this use acceptable on 2026-12-04 on the grounds of the 2026-12-03 ruling on the residue-trace
    completion lemma. Under the revised list the two good-reduction modules of that lemma are no longer held modules
    (the lemma stays held by its name), and the multiplication rows still reach no held constant.

## 7. Records

- `docs/one-proof/kinds.tsv`: rows `milneProp207At3`, `milneProp207At5` and `milneTorsionCount` removed.
- `docs/one-proof/claims.tsv`: no row named the three fields; unchanged.
- `docs/one-proof/reviews.tsv`: the three AI-READ rows of the fields (adversarial readings of 2026-11-26, units U3 and
  U8) moved to `reviews-retired.tsv`. render_open requires reviews rows to name open hypotheses.
- `docs/one-proof/credits.tsv`: one row, fold `milne-fold`. Its url column names this fold's pull request and its commit
  column the fold commit.
- Regenerated by `render_open.py`:
  - `docs/one-proof/OPEN.md`;
  - `pages-wanted.md`;
  - the worked example of `docs/one-proof/CONTRIBUTING.md`, from the new `DischargesTest-output.txt`;
  - the count block of `STATUS.md`.

  `open-statements.json` is regenerated by `OpenStatements.lean`.
- `STATUS.md`:
  - the H-part counts (26 → 23) and the statement count (31 → 28);
  - the top theorem and the bundle name;
  - the Shimura-curve area: 11 → 8 statements, and its sentence on the integral model (four printed statements, the
    route's three other statements of Milne proved in Lean).
- `README.md`: the open count (31 → 28) and the H-part count (26 → 23).
- `docs/research/README.md`: this note's entry under Audits and reviews (58 → 59).
- The PR body carries the line `Removes-rows: milneTorsionCount, milneProp207At3, milneProp207At5`.
