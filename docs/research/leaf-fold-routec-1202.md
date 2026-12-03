# leaf-fold-routec-1202: the twist fold (`bcdtThmAPrinted` → `es24`)

Fold routec-fold, 2026-12-02. Base: fork main 524abe83. The base dumps were taken at cd4c3b02, whose tree differs from
524abe83 only in `STATUS.md` and `docs/`. The branch is the base plus this fold's commit. This is model work and no
person has reviewed it.

Marks: **VERIFIED** means compiled, or read in a named file.

## 1. Result

**One printed theorem leaves `ZInQ.OneProof.frozenTarget` and one printed theorem takes its place.**
- Out: `bcdtThmAPrinted`, Theorem A of Breuil, Conrad, Diamond and Taylor (J. Amer. Math. Soc. 14 (2001)), with
  condition (2) of their Introduction. It was rated GLUE in the headline count (its first-level citations are not
  read) and LEAF in the strict count.
- In: `es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24`, in the same binder position: some newform of weight 2, level 24
  and trivial character has, for every `n > 0`, the `n`-th coefficient of the L-series of `E₁ = curve 1`
  (`[0, 2, 0, −3, 0]`, Cremona's 24A1). The source is Ligozat, *Courbes modulaires de genre 1*, Mém. Soc. Math.
  France 43 (1975), Theorem 2.2.3 with tables 3.1.3 and 6.3.4. It is rated LEAF in both counts.
- The count stays at 36 open hypotheses.

| | pole completeness | open | headline (H / outside) | strict (H / outside) |
| --- | --- | --- | --- | --- |
| base | `poleCompleteness_of_rows_casselsIV` | 36 | 17 LEAF / 19 GLUE (12/15, 5/4) | 28 / 8 (20/7, 8/1) |
| fold | `poleCompleteness_of_rows_casselsIV_es24` | 36 | 18 LEAF / 18 GLUE (12/15, 6/3) | 28 / 8 (20/7, 8/1) |

The H part, the textbook and added bundles, and the other eight binders outside the H part are unchanged.

## 2. The route

The rank rows read Theorem A at one place only: the skeleton `HRankV1.hRankV1Target_of_interfaces`
(`Contrib/OneProof/HRankV1/Skeleton.lean`) takes `NewformOfBCDT`, a newform for every elliptic curve over ℚ, and
applies it once, to the curve `E_l = curve l` for squarefree `l > 0` with `l ≡ 11 (mod 12)`.
`HRankV1.NewformOfCurves` (`RouteC/ES24.lean`) is that one use as a statement: for each such `l`, a newform of weight
2 and trivial character whose coefficient at every prime outside a finite set is the L-series coefficient of `E_l`.

Route C proves `NewformOfCurves` from `ES24` (fork PR #430, `ZInQKernel/Contrib/OneProof/HRankV1/RouteC/`):
- `E_l` is the quadratic twist of `E₁` by `l` (`RouteC.curve_eq_qtwist`), and its L-series coefficients at odd `n`
  are those of `E₁` times the Jacobi symbol (`RouteC.LFunction_qtwist_ecurve_eq`, from main's
  `TwistCoeff.LFunction_qtwist_ecurve`).
- `RouteC.exists_cuspForm_twist` twists a cusp form on `Γ₀(N)` by any function `ψ` on `ℤ/m` that is invariant under
  multiplication by unit squares, giving a cusp form on `Γ₀(Nm²)` with coefficients `ψ(n)·aₙ`. The proof writes the
  twist as a combination of translates by `u/m` with the discrete Fourier transform of `ψ` as weights, and checks
  `Γ₀(Nm²)`-invariance by conjugating translations through `Γ₀(Nm²)`.
- `HRankV1.isModular_qtwist_ecurve` applies it to the newform of `ES24` with `ψ` the symbol `(ℓD/·)` on
  `ℤ/4|ℓD|` (zero at even residues), for squarefree odd `ℓD`: the even coefficients vanish on both sides
  (`RouteC.curve_one_LFunction_even`).
- `HRankV1.newformOfCurves_of_es24` takes `ℓ = 1`, `D = l` and passes the cusp form to main's
  `NewformGlueG0.exists_newform_almost_all_prime_coeff`, which gives the newform.

## 3. The fold: a copy reroute

**New file.** `ZInQKernel/Contrib/OneProof/HRankV1/RouteC/Fold.lean` (258 lines) copies three theorems, each with
`-- copied from` lines naming its source; the originals are unchanged:
- `hRankV1Target_of_interfaces_curves`: `hRankV1Target_of_interfaces` (`HRankV1/Skeleton.lean:159`) with the binder
  `(hNew : NewformOfBCDT)` replaced by `(hNew : NewformOfCurves)` and its one use read as `hNew l hl hsf h12`;
- `hRankV1Target_of_rows_es24`: `hRankV1Target_of_rows` (`HRankV1/Assembly.lean:42`) with `es24 : ES24` and
  `newformOfCurves_of_es24 es24` in place of `bcdtThmAPrinted` and `newformOfBCDT_holds`;
- `poleCompleteness_of_rows_casselsIV_es24`: `poleCompleteness_of_rows_casselsIV` (`CasselsIV/RowsFold.lean:57`)
  with `es24 : ES24` in place of `bcdtThmAPrinted`.

The statements and binder order are otherwise those of the originals; the docstrings name the new input.

**`ZInQKernel/OneProof/Main.lean`** changes in three places, plus docstrings:
- the import `ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Fold` is added;
- the binder `(bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)` becomes
  `(es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24)`, in the same position;
- the call `poleCompleteness_of_rows_casselsIV bcdtThmAPrinted …` becomes
  `poleCompleteness_of_rows_casselsIV_es24 es24 …`, with the other arguments unchanged.

The docstrings name the new input, and a paragraph on the route C re-root is added before "The hypotheses of
`frozenTarget` are therefore exactly the open statements." `frozenTarget` keeps its twelve binders in the same order.

**Generator.** `scratch/routec-fold/gen_routec_fold.py` reads and writes the one named file `Main.lean`; each of its
eight substitutions asserts exactly one occurrence, and it asserts that no `bcdtThmAPrinted` binder remains. The record
edits are made by `scratch/routec-fold/records_routec_fold.py` (the records lane's list 18), also with asserted
substitutions on named files.

## 4. Checks (VERIFIED; outputs in `scratch/routec-fold/`)

- **Build:** `lake build ZInQKernel.OneProof.Main ZInQKernel.OneProof.Discharges` succeeds.
- **Axioms:** `#print axioms ZInQ.OneProof.frozenTarget` is `[propext, Classical.choice, Quot.sound]`. Its type, as
  `DumpCompact.lean` prints it, takes `es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24` after `hCT`.
- **Hash guard** (`scratch/one-proof/DumpCompact.lean`, then `cmp_hashes.py`): before 25739 constants, after 25739;
  only before 0; only after 0; exactly one constant changed, `ZInQ.OneProof.frozenTarget`. The new file is under
  `Contrib/`, outside the dump's scope. The two dumps are kept with the fold's hand-off and not committed, and the
  tracked `hashes_before.txt` and `hashes_after.txt` are restored from the base.
- **Closure** (`FoldCheck.lean`, 346,826 constants):
  - absent: `BCDTThmAPrinted` (both declarations), `newformOfBCDT_holds`, `newformOfBCDT_of_printed`,
    `hRankV1Target_of_rows`, `poleCompleteness_of_rows_casselsIV`, `hRankV1Target_of_interfaces`, and `sorryAx`;
  - present: `ES24`, `NewformOfCurves`, `newformOfCurves_of_es24`, `isModular_qtwist_ecurve`,
    `RouteC.exists_cuspForm_twist`, the three copied theorems, and `exists_newform_almost_all_prime_coeff`.
- **OpenStatements:** 36 before, 36 after.
- **render_open:** `render_open.py`, then `render_open.py --check` with a site hygiene file: "ok: 36 open hypotheses,
  all classified; 4 generated files up to date". The headline reads 18 LEAF / 18 GLUE (12/15, 6/3).
- **`#discharges`** (`scratch/contrib-kit/DischargesTest.lean`, before and after): 36 open hypotheses before and after.
  The only difference is the summary line: 26804 → 43499 theorems checked (Main now imports the route C files and
  their closure), 675 discharge one in both. No DISCHARGES entry changes.
- **Board rows:** `scripts/guard/check_pr.py rows` against the base reports `bcdtThmAPrinted` removed and `es24` added,
  and passes with the pull request body's `Removes-rows: bcdtThmAPrinted` and `Adds-rows: es24`; without them it
  fails, as it should.
- **Held material** (`HeldCheck.lean`): the closure of the new pole theorem has 126,058 constants and that of the
  replaced one 125,783. The fold adds 377 constants and drops 102. None of the 377 comes from a module whose name
  matches the held-material patterns (§6).
- **Generated files:** no `sorry`, `admit` or `native_decide`.
- **Base note:** the committed `DischargesTest-output.txt` equals the base run.

## 5. Size

| file | lines | kind |
| --- | --- | --- |
| `ZInQKernel/Contrib/OneProof/HRankV1/RouteC/Fold.lean` | 258 | copied blocks, three theorems |
| `ZInQKernel/OneProof/Main.lean` | +17 / −8 | generated substitutions and paragraph |
| `docs/one-proof/kinds.tsv` | −1 / +1 row | records |
| `scratch/routec-fold/` | scripts and check outputs | replay |

Hand-written Lean: the adapted binder and its one use in the skeleton copy, and the substituted arguments of the other
two copies. The route itself (`ES24.lean`, `CuspTwist.lean`,
`Twists.lean`, `Bridge.lean`, `CurveOdd.lean`; 711 lines) is already on main since #430.

## 6. Held material

`RouteC/Bridge.lean` imports `RC53Assist.NewformGlueG0.HeckeBridge` for `exists_newform_almost_all_prime_coeff`.
Through that import, the import closure of the route C files contains modules of held material, by module name only:
`CloudB3RC53.Prints` (with `CST` and `Kolyvagin`), `ContCohomology.Transgression`, `MordellWeil.NaiveHeight` and the
`WeilDivisor` modules. The route uses no constant of these modules: a closure walk over the constants of the route C
files found none when #430 was reviewed, and the closure walk of `HeldCheck.lean` finds none among the constants the
fold adds. None of these modules is counted as literature.

## 7. Records

`docs/one-proof/kinds.tsv`: the `bcdtThmAPrinted` row is replaced by the `es24` row (LEAF in both columns, rated
2026-12-02 at the one-level standard: Ligozat's Theorem 2.2.3 with tables 3.1.3 and 6.3.4, read in the Numdam copy by
three lenses on three model families with a mechanical quote check). The two review rows of `bcdtThmAPrinted` move to
`docs/one-proof/reviews-retired.tsv`. `docs/one-proof/credits.tsv` gains one row (`routec-fold`, crediting #430).
`STATUS.md`, `README.md`, `docs/research/README.md`, the Appendix E record (which keeps `bcdtThmAPrinted` as its own
GLUE input until a later edition re-points it to `es24`) and the census note are updated to match.
