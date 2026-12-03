# leaf-fold-imq-1203: the imq fold (`fowlerProp27PrintCanonical`)

Fold imq-fold, 2026-12-03. Base: fork main f6021f51, with the two PRs of the vendored class-number bound applied on
top (Tau Ceti +42 modules and notices; `ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/`). This is model work; no
person has reviewed it.

Marks: **VERIFIED** means compiled, or read in a named file.

## 1. Result

**One research field leaves `ZInQ.OneProof.frozenTarget`, because Lean proves it. No new leaf enters.**

- The field is `fowlerProp27PrintCanonical`: Fowler, Proposition 2·7, at the canonical order of each discriminant
  (`HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical`).
- `ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof` (`ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/FowlerRow.lean`)
  proves it for every `n`, with the standard axioms only.
- The count falls from 32 to 31 open hypotheses.

| | top | research bundle | open | headline (H / outside) | strict (H / outside) |
| --- | --- | --- | --- | --- | --- |
| base | `sixContactMin_of_open112` (TailZ119) | `OpenResearchLeaves90` (24 fields) | 32 | 15 LEAF / 17 GLUE (12/15, 3/2) | 24 / 8 (20/7, 4/1) |
| fold | `sixContactMin_of_open113` (TailZ120) | `OpenResearchLeaves91` (23 fields) | 31 | 15 LEAF / 16 GLUE (12/14, 3/2) | 23 / 8 (19/7, 4/1) |

The row removed is `fowlerProp27PrintCanonical`: published, headline GLUE, strict LEAF. It was GLUE under the
reading standard because Oesterlé's constant `C = 7000`, which the proof of Fowler's Proposition 2·6 uses, is
announced with its proof referred to forthcoming work.

The textbook bundle, the added bundle and the binders outside the H part are unchanged.

## 2. The route

Fowler's bound states that if `h(Δ) ≤ n`, then `|Δ|^{1/2} ≤ 2 n² e^{21000 n²}`, with `h(Δ)` the proper class number
of the order of discriminant `Δ`. It follows for every `n` from three statements. Each uses only Mathlib and Tau Ceti
notions.

- **G1, `classNumber_gt_general`** (`ZeroGapBound.lean`): an imaginary quadratic field `K` with
  `35.0131 + 2N ≤ log |d_K|` has `h(K) > N`, for every `N`.
  - It comes from the explicit lower bound for class numbers in iwaokimura/cln-imq-2k (`B4.ClassNumber.classNumber_gt_of`).
  - That bound is extended from cln-imq-2k's certified zero gap (`B4.Cert.zero_gap_for_h2000`, `B4.h_bound_of_gap`) to every threshold.
- **G2, `classNumber_le_card_pic`** (`OrderBounds.lean`): `h(K) ≤ #Pic O` for every order `O` of `K`. It comes from the
  surjections of Tau Ceti's ray class group onto `Pic O` and onto the class group, and the inclusion of their kernels.
- **G3, `index_le_of_card_pic_le`** (`OrderBounds.lean`): if `#Pic O ≤ n` for an imaginary quadratic order, then
  `[O_K : O] ≤ 72 n²`. The steps:
  - `#ker(Cl_f → Pic O) ≤ φ(f)`, from the classes of `(a)` with `a` prime to `f`;
  - `[U : U_f] ≤ 6`;
  - `φ(f)² ≤ #(O_K/f)ˣ`;
  - `f ≤ 2 φ(f)²`.
- **The fit** (`FowlerRow.lean`): `fowlerProp27Print_iff_canonical`, `properIdealClassesEquivClassGroup` and
  `discr_eq_index_sq_mul`, with the numerical step `72 n² e^{T₀/2+n} ≤ 2 n² e^{21000 n²}`.

The vendored code (pins, licences and every modification) is described in
`ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/NOTICE.md`.

## 3. The fold: a direct discharge

**Census.** An environment census of the closure of `frozenTarget` (`scratch/imq-fold/FoldCensus.lean`, output
`census.txt`, run at the base) covers 346,081 constants.

- **Carrying bundles (17):**
  - `OpenResearchLeaves68DSCMJ_vk` to `OpenResearchLeaves77DSCMJ_vk` and `OpenResearchLeaves78CMJ_vk` to
    `OpenResearchLeaves80CMJ_vk` (`Contrib/OneProof/VonKanelReroute/Chain6.lean` and `Chain7.lean`);
  - `OpenResearchLeaves83CMJ_vk_ab`, `OpenResearchLeaves87_vk_h_ab` and `OpenResearchLeaves88_vk_h_ab`
    (`OneProof/H/AbProjChain.lean`);
  - `OpenResearchLeaves90` (TailZ119).
- **Conversions and reader:** 16 conversions pass the field through. The one reader is
  `openResearchLeaves67_of_OpenResearchLeaves68_ds_cmj_vk` (Chain6), whose target `OpenResearchLeaves67DSCMJ_vk` has
  no such field.
- **Other uses:** apart from the carriers, the proposition is used only by
  `HDec.CMBranch.FowlerBridges.fowlerProp27Print_of_canonical` and `fowlerProp27_of_canonical`
  (`Contrib/OneProof/FowlerUnique.lean`). Nothing in the closure produces the field.

The field is read in one place, and the proof has the field's exact type. So it is filled at the top, and no copy
chain is needed.

**Generation.** The proof has exactly the field's type, so the field is filled at the top and nothing is copied. This is
the shape autofold.py writes. `ZInQKernel/OneProof/H/TailZ120.lean` has three declarations:

- `OpenResearchLeaves91`: `OpenResearchLeaves90` without the field. It has 23 fields, with their docstrings verbatim.
- `openResearchLeaves90_of_OpenResearchLeaves91`: fills `fowlerProp27PrintCanonical` with
  `_root_.ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof` and passes the other fields through, in
  structure order.
- `sixContactMin_of_open113`: the new top. It hands over to `sixContactMin_of_open112`.

`ZInQKernel/OneProof/Main.lean` changes in three places, plus a docstring paragraph:

- the import `TailZ119` becomes `TailZ120`;
- the binder `(r : HDec.HSyn.OpenResearchLeaves90)` becomes `OpenResearchLeaves91`;
- the call `sixContactMin_of_open112` becomes `sixContactMin_of_open113`.

`frozenTarget` keeps its binders in the same order.

**Generator.** The generator is `scratch/imq-fold/gen_imq_fold.py`; autofold.py is not used.

- It reads only four named files: `ZInQKernel/OneProof/H/TailZ119.lean`, `ZInQKernel/OneProof/Main.lean`,
  `docs/one-proof/kinds.tsv` and `docs/one-proof/claims.tsv`. It uses no glob and lists no directory.
- Each block it touches is located by its exact header line, and each header is asserted to be unique.
- Every drop and substitution asserts its exact count: the field group, each Main.lean substitution, the kinds row and
  the claims row.
- The new conversion's field list is asserted to equal the existing conversion's, in the same order.

The record edits are made by `scratch/imq-fold/records_imq_fold.py`, also with asserted substitutions on named files.

## 4. Checks (VERIFIED; outputs in `scratch/imq-fold/`)

- **Build:** `lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges` succeeds: 21,306 Lake jobs at the
  base and 21,307 after the fold, which adds `TailZ120` and rebuilds `Main`.
- **Axioms:** `#print axioms ZInQ.OneProof.frozenTarget` is `[propext, Classical.choice, Quot.sound]`. Its type, as
  `DumpCompact.lean` prints it, takes `r : HDec.HSyn.OpenResearchLeaves91`.
- **Hash guard** (`scratch/one-proof/DumpCompact.lean`, then `cmp_hashes.py`):
  - before 25,739 constants, after 25,770;
  - only before 0; only after 31, all in `ZInQKernel.OneProof.H.TailZ120` (`cmp_hashes-detail.txt` lists them);
  - exactly one constant changed: `ZInQ.OneProof.frozenTarget`.
- **Closure** (`FoldCheck.lean`):
  - `OpenResearchLeaves91` has 23 fields, exactly the fields of `OpenResearchLeaves90` without this one;
  - `frozenTarget` takes it and not `OpenResearchLeaves90`;
  - the closure of `frozenTarget` has 352,358 constants, contains
    `ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof`, and does not contain `sorryAx`.
- **OpenStatements:** 32 before, 31 after. The base regeneration of `open-statements.json` is byte-identical to the
  committed file.
- **render_open:** `render_open.py`, then `render_open.py --check`, both with a site hygiene file. The check reports
  "ok: 31 open hypotheses, all classified; 4 generated files up to date".
- **`#discharges`** (`scratch/contrib-kit/DischargesTest.lean`, before and after):
  - The base output is byte-identical to the committed `DischargesTest-output.txt`: 32 open hypotheses, 43,509
    theorems checked, 675 discharge one.
  - After: 31 open hypotheses, 59,679 theorems checked, 632 discharge one. More theorems are checked because `Main`
    now imports the vendored closure.
  - With the bundle label `OpenResearchLeaves90` read as `OpenResearchLeaves91`, the only differences are the summary
    line and the 43 DISCHARGES entries of the removed field, the self-matches of its carrying bundles
    (`DischargesTest-normalized.diff`).
  - Before this fold, with `FowlerRow` imported, `#discharges` showed the field DISCHARGED by
    `ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof`, which still assumes nothing (non-author review run).
- **Held material:** `scratch/imq-classnumber/HeldCheck.lean` gives the same output before and after the fold (§6).
- **Generated files:** no `sorry` or `native_decide`. The word "admits" occurs in a copied docstring.

## 5. Size

| file | lines | kind |
| --- | --- | --- |
| `ZInQKernel/OneProof/H/TailZ120.lean` | 219 | generated: new generation, conversion, top |
| `ZInQKernel/OneProof/Main.lean` | +10 / −3 | generated substitutions and paragraph |
| `docs/one-proof/kinds.tsv`, `claims.tsv` | −1 row each | generated |
| `scratch/imq-fold/` | scripts and check outputs | replay |

There is no hand-written Lean in the fold. The proof (802 lines of glue and 445 vendored files under
`ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/`) and the 42 Tau Ceti modules land in the two PRs before it.

## 6. Vendored code and held material

- **Vendored code:**
  - The proof uses vendored code from six Apache-2.0 upstreams: cln-imq-2k, openai/math (SiegelZeros),
    PrimeNumberTheoremAnd, AINTLIB, LeanCert and LeanArchitect.
  - It also uses 57 modules of Tau Ceti, 42 of them new.
  - The vendored code is proved Lean code with no hypotheses of `frozenTarget`, and none of it is counted as literature.
  - Its build-time code (tactics, attributes, notations, environment extensions in 52 vendored modules) and the
    owner's ruling on it are recorded in the vendor PR.
- **Held material** (`scratch/imq-classnumber/HeldCheck.lean`, output attached):
  - The bridge inherits only `ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression`,
    through the existing consumer `ZInQKernel.Contrib.OneProof.FowlerUnique`.
  - 0 held constants are used, out of 125,456 constants in the closure of the discharging term.
  - The vendored closure reaches no held module.

## 7. Records

- `docs/one-proof/kinds.tsv`: row `fowlerProp27PrintCanonical` removed.
- `docs/one-proof/claims.tsv`: the released row of #184 (a proposal that did not fold) removed, as autofold.py removes
  the claims of a discharged field.
- `docs/one-proof/reviews.tsv`: the human reading of Fowler's Proposition 2·7 (b78f2d7c, HUMAN-READ) moved to
  `reviews-retired.tsv`. render_open requires reviews rows to name open hypotheses.
- `docs/one-proof/credits.tsv`: one row, fold `imq-fold`. Its url and commit columns hold the placeholders
  `#PR-IMQ-VENDOR` and `#PR-IMQ-FOLD`, which the integrator replaces before pushing.
- Regenerated by `render_open.py`:
  - `docs/one-proof/OPEN.md`;
  - `pages-wanted.md`;
  - the worked example of `docs/one-proof/CONTRIBUTING.md`, from the new `DischargesTest-output.txt`;
  - the count block of `STATUS.md`.
  
  `open-statements.json` is regenerated by `OpenStatements.lean`.
- `STATUS.md`:
  - the H-part counts (27 → 26) and the statement count (32 → 31);
  - the top theorem and the bundle name;
  - the complex-multiplication bullet of the open areas, removed;
  - the two sentences on human readings.
- `README.md`:
  - the open count (32 → 31) and the H-part count (27 → 26);
  - the progress line;
  - the sentence on human readings.
- `docs/research/README.md`: this note's entry under Audits and reviews (57 → 58).
- The PR body carries the line `Removes-rows: fowlerProp27PrintCanonical`.
