# leaf-fold-cplus-1202: the Atkin–Li fold (five local rows → `atkinLiTwistNewform`)

Fold cplus-fold, 2026-12-02. Base: fork main fc7c6b07, which includes route C's frozenTarget edition (routec-fold, #438)
and Appendix E's records at edition v2.20 (#441).
The branch is the base plus three commits:
1. the restricted converse's record;
2. the records;
3. this fold.

This is model work, and no person has reviewed it.

Marks: **VERIFIED** means compiled, or read in a named file.

## 1. Result

**Five printed theorems leave `ZInQ.OneProof.frozenTarget`, and one takes their place. This lowers main's count by
four.**

Out:
- `ddtProp212a`: Darmon, Diamond and Taylor, Proposition 2.12(a).
- `serre1972Sec56a`: Serre, Invent. Math. 15 (1972), §5.6 a).
- `ddtThm31ae`: Darmon, Diamond and Taylor, Theorem 3.1(a), (e).
- `alThm3`: Atkin and Lehner, Math. Ann. 185 (1970), Theorem 3.
- `tate1974Thm2`: Tate, Invent. Math. 23 (1974), Theorem 2.

`ddtThm31ae` was rated GLUE in the headline count. The other four were LEAF in both counts.

In: `atkinLiTwistNewform : ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform`, after
`gzThm73NonTorsionAtLevel`.
- **Statement:** for a newform `f` of weight 2, level 24 and trivial character, and every odd squarefree `D` prime to 3,
  there is a newform `h` of weight 2 and trivial character, at some level, with `aₙ(h) = χ_D(n)·aₙ(f)` for every `n > 0`.
  Here `χ_D` is the quadratic character of `ℚ(√D)`.
- **Source:** Atkin and Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent. Math. 48 (1978),
  Theorems 3.1(ii)(b) and 3.2 and Corollary 3.1 at the prime 2, with Li, Math. Ann. 212 (1975), Theorem 3. The twist
  coprime to the level at the odd primes is a textbook fact.
- **Rating:** LEAF in both counts.

| | pole completeness | open | headline (H / outside) | strict (H / outside) |
| --- | --- | --- | --- | --- |
| base | `poleCompleteness_of_rows_casselsIV_es24` | 36 | 18 LEAF / 18 GLUE (12/15, 6/3) | 28 / 8 (20/7, 8/1) |
| fold | `poleCompleteness_of_rows_casselsIV_cplus` | 32 | 15 LEAF / 17 GLUE (12/15, 3/2) | 24 / 8 (20/7, 4/1) |

Unchanged: the H part, the textbook and added bundles, `hRC`, `hCT`, `es24` and `gzThm73NonTorsionAtLevel`.

Pole completeness no longer uses:
- the research bundle's `carayolThmAFrob`, which stays an open statement of the H part;
- Serre's §4.1, Remarques 2), the trace clause that Lean proves from Tate's theorem.

All five rows remain inputs of Appendix E. `ddtThm31ae` and `tate1974Thm2` are also inputs of the restricted converse,
whose record counts them (45 printed inputs: 24 LEAF and 21 GLUE).

## 2. The route

The skeleton `HRankV1.hRankV1Target_of_interfaces` identifies the newform of `E_l` with `E_l` prime by prime, through:
- the local rows (Darmon–Diamond–Taylor 2.12(a) and 3.1(a), (e), Serre 1972 §5.6 a), Atkin–Lehner Theorem 3);
- the trace dictionary (Tate 1974 Theorem 2);
- `CarayolAbstract`.

All of that serves one purpose: feeding Gross–Zagier's Theorem (7.3) (`gzThm73NonTorsionAtLevel`) a newform whose
coefficients are those of `E_l` at every `n > 0`. Route C+ supplies that newform directly (#435,
`ZInQKernel/Contrib/OneProof/HRankV1/RouteC/AtkinLiRow.lean` and `FoldCplus.lean`):

- `HRankV1.allNNewformOfCurves_of_atkinLi : ES24 → RouteC.AtkinLiTwistNewform → RouteC.AllNNewformOfCurves`.
  - At `l` (`0 < l` squarefree, `l ≡ 11 (mod 12)`), the row applies at `D = l`. This is within its scope: `l` is odd, and
    `l ≡ 2 (mod 3)`, so `3 ∤ l`.
  - At odd `n`: `χ_l(n) = (l/n)`, and route C's `RouteC.LFunction_qtwist_ecurve_eq` (with `E_l = E₁^{(l)}`,
    `RouteC.curve_eq_qtwist`) gives `aₙ(E_l) = (l/n)·aₙ(E₁)`.
  - At even `n`: `RouteC.curve_one_LFunction_even` makes both sides `0`.
- `HRankV1.hRankV1Target_of_allN`: Gross–Zagier's Theorem (7.3) applied to that newform. No local row, trace dictionary
  or Carayol input is used.
- `HRankV1.poleCompleteness_of_rows_casselsIV_cplus es24 gzThm73NonTorsionAtLevel atkinLiTwistNewform hRC hCT`.

## 3. The fold

**`ZInQKernel/OneProof/Main.lean`** is the only Lean change. It changes in three places, plus docstrings:
- the import `ZInQKernel.Contrib.OneProof.HRankV1.RouteC.FoldCplus` is added;
- the binders `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3` and `tate1974Thm2` are removed, and
  `(atkinLiTwistNewform : ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform)` is added after
  `gzThm73NonTorsionAtLevel`;
- the call becomes `poleCompleteness_of_rows_casselsIV_cplus es24 gzThm73NonTorsionAtLevel atkinLiTwistNewform hRC hCT`.

`frozenTarget` now has eight binders: `r t l hRC hCT es24 gzThm73NonTorsionAtLevel atkinLiTwistNewform`. The docstrings
name the three remaining printed inputs. A paragraph on the route C+ re-root, giving 36 → 32, is added before "The
hypotheses of `frozenTarget` are therefore exactly the open statements."

**Generator.** `scratch/cplus-fold/gen_cplus_fold.py` reads the one named file and writes its output to a scratch
directory; the output is copied onto `Main.lean`. Each of its seven substitutions asserts exactly one occurrence, and
it asserts that none of the five binders remains. The record edits are made by `scratch/cplus-fold/records_cplus_fold.py`
(the records lane), also with asserted substitutions on named files.

## 4. Checks (VERIFIED; outputs in `scratch/cplus-fold/`)

- **Build:** `lake build ZInQKernel.OneProof.Main ZInQKernel.OneProof.Discharges` succeeds.
- **Hash guard** (`scratch/one-proof/DumpCompact.lean`, then `cmp_hashes.py`):
  - before 25739 constants, after 25739; only before 0; only after 0;
  - exactly one constant changed, `ZInQ.OneProof.frozenTarget`;
  - the tracked `hashes_before.txt` and `hashes_after.txt` are restored from the base.
- **Closure** (`FoldCheck.lean`, 346,072 constants):
  - absent: the five row types (`DDTProp212a`, `Serre1972Sec56a`, `DDTThm31ae`, `ALThm3`, `TateThm2`),
    `traceB_serre1972Sec41Rem2_of_tateThm2`, `poleCompleteness_of_rows_casselsIV_es24`, `hRankV1Target_of_rows_es24`,
    `hRankV1Target_of_interfaces_curves`, `carayolAbstract_holds`, and `sorryAx`;
  - present: `ES24`, `RouteC.AtkinLiTwistNewform`, `RouteC.AllNNewformOfCurves`, `allNNewformOfCurves_of_atkinLi`,
    `hRankV1Target_of_allN`, `poleCompleteness_of_rows_casselsIV_cplus`, `RouteC.LFunction_qtwist_ecurve_eq`,
    `RouteC.curve_one_LFunction_even`, and `GZThm73NonTorsionAtLevel`.
- **OpenStatements:** 36 before, 32 after.
- **render_open:** `render_open.py`, then `render_open.py --check` with the site hygiene file, gives "ok: 32 open
  hypotheses, all classified; 4 generated files up to date". The headline reads 15 LEAF / 17 GLUE (12/15, 3/2), and the
  strict column 24 / 8. Three notes print:
  - `claims.tsv` names `alThm3`, which is no longer open (the claims sync removes it);
  - two notes on old review rows, which also print on main.
- **`#discharges`** (`scratch/contrib-kit/DischargesTest.lean`): 36 → 32 open hypotheses; 43499 → 43509 theorems
  checked; 675 discharge one in both.
- **Board rows:** `scripts/guard/check_pr.py rows` against the base reports `alThm3`, `ddtProp212a`, `ddtThm31ae`,
  `serre1972Sec56a` and `tate1974Thm2` removed and `atkinLiTwistNewform` added, all listed.
- **Held material** (`HeldCheck.lean`): the closure of the new pole theorem has 102,745 constants and that of the replaced
  one 126,058. The fold adds 12 constants and drops 23,325. None of the 12 comes from a module whose name matches the
  held-material patterns (§6).

## 5. Size

| file | lines | kind |
| --- | --- | --- |
| `ZInQKernel/OneProof/Main.lean` | +25 / −23 | generated substitutions and paragraph |
| `docs/one-proof/kinds.tsv` | −5 / +1 row | records |
| `scratch/cplus-fold/` | scripts and check outputs | replay |

The route itself (`AtkinLiRow.lean`, 59 lines; `FoldCplus.lean`, 125 lines) is on main since #435.

## 6. Held material

`FoldCplus.lean` imports `CasselsIV.RowsFold`, which `Main.lean` already imports. Through it, the import closure contains
held-material modules, named here by module only: `CloudB3RC53.Prints` (with `CST` and `Kolyvagin`) and
`ContCohomology.Transgression`. No held constant is reached: the #435 review found a held walk of 0, and
`HeldCheck.lean` finds 0 held-pattern constants among the 12 the fold adds. None of these modules is counted as
literature.

## 7. Records

- **`docs/research/hrc-one-level-ratings.md`** (first commit): `ddtThm31ae` (GLUE) and `tate1974Thm2` (LEAF) become inputs
  of the restricted converse's record. Its count goes from 43 printed inputs (23 LEAF and 20 GLUE) to 45 (24 LEAF and 21
  GLUE), and both are noted as inputs of Appendix E.
- **`docs/one-proof/kinds.tsv`:**
  - the five rows are removed, and the `atkinLiTwistNewform` row is added after `gzThm73NonTorsionAtLevel` (LEAF in both
    columns);
  - the `hRC` count clause mirrors the restricted converse's record;
  - the Gross–Zagier row's "row alThm3" points to Appendix E.
- **Reviews and credits:** the eight review rows of the five move to `docs/one-proof/reviews-retired.tsv`, and
  `docs/one-proof/credits.tsv` gains one row (`cplus-fold`, crediting #435).
- **Appendix E record:**
  - `ddtProp212a`, `serre1972Sec56a` and `alThm3` join its own LEAF inputs, each with a complete reading set: 22 → 25 own
    inputs, 19 → 22 LEAF;
  - `ddtThm31ae` and `tateThm2` are listed as shared with the restricted converse's record, and the inputs shared with
    the main table go from 7 to 2 (`hES`, the main table's `es24`, and `carayolThmAFrob`).
- **Text files:** `STATUS.md`, `README.md`, `docs/research/README.md` (Audits 56 → 57) and the census note are updated to
  match.
