# How the main proof uses its GLUE rows: a consumer-need census (2026-12-02)

This note records how the Lean proof on main uses nineteen rows of the main table (docs/one-proof/kinds.tsv): eighteen GLUE rows, and `hCT`, LEAF since 2026-12-01. For each row it asks whether the proof needs the full statement, or only a special case that a narrower print might supply. It changes no rating. The census was made by Lean environment queries on main after #390 (2026-12-01), plus reads of named files where marked. Rows not listed here were not part of it.

## Used only at special instances (10)

| Row | How main uses it | Consequence |
|---|---|---|
| `panThm104F` | Only at p = 5, for Hodge–Tate weights {0, −1}, with no residual hypothesis supplied. The representation is the Galois descent to ℚ of a 2-dimensional constituent of V₅(A), for A an abelian surface over a Galois number field. | A narrower print would have to cover this case without a residual hypothesis. A weight clause would exceed the print (docs/research/pb-adversarial-readings.md, §7). |
| `dsThm966Printed` | Only to exclude weight 1 for the eigenform that `panThm104F` produces at p = 5 (`DeligneSerreConseq`, applied only in `g12Weight_of`). Its other derived row, `ArtinTransport`, has no readers, and `EigenformRepExists` reaches weight 1 only through Pan's unconstrained weight. | Removing it would need a weight clause in Pan's row, which Pan's print does not state (docs/research/pb-adversarial-readings.md, §7). |
| `bergerSurveyF` | Only at n = 2, p = 5, for the one Galois representation that the `panThm104F` consumer builds: the row is applied generically at n = 2, p ≥ 5, but Pan's theorem only at p = 5. | A weakening; no count effect. |
| `hCT` | Only at m = 2^K, for the curves E_ℓ. Its alternation is used (twice), so that clause cannot be dropped. | Already recorded in docs/research/hct-one-level-reading.md; the row is LEAF since 2026-12-01. |
| `bcdtThmAPrinted` | Only for the curves E_ℓ (ℓ > 0 squarefree, ℓ ≡ 11 mod 12), as matching of the a_p outside a finite set: a weight-2 newform with trivial character, via `NewformOfBCDT`. | Replaced in the main table by `es24` on 2026-12-02 (docs/research/leaf-fold-routec-1202.md). |
| `gzThm73NonTorsionAtLevel` | Only for the curves E_ℓ (ℓ > 0 squarefree, ℓ ≡ 11 mod 12), at the newform attached to E_ℓ, with all coefficients matching. | A weakening; no count effect. |
| `ddtThm31ae` | Only in the pole part, at the weight-2 newform of E_ℓ (trivial character) over ℚ, with the auxiliary prime in {2, 3}, and only clauses (a) and (e). The last point comes from reading the named file Skeleton.lean. | A weakening; no count effect. Removed from the main table on 2026-12-02 (docs/research/leaf-fold-cplus-1202.md); still an input of the restricted converse and of Appendix E. |
| `fowlerProp27PrintCanonical` | Only at n = 324: #Pic(R₀) ≤ 324 for an imaginary quadratic order, via `fowler_of_le … 324`. Any explicit constant works numerically, but it must be effective: Siegel's theorem is ineffective, Watkins (2004) covers class numbers up to 100 only, and Oesterlé's bound (the constant 7000) is known here only through citations. | A weakening to n = 324. No lawful print of an effective bound up to 324 is known, so no count effect. |
| `moduliMapHolomorphic`, `milneCanonicalModelPrint` | Used at a single instance: the one Y of `y3FineModuliAbP_of_z30`, through `deligneCanonicalModelY3EveryPrint_of_hol`. | No narrower print is known. |

## Used generically: no narrowing found (9)

| Row | How main uses it |
|---|---|
| `colmez1992DeRhamAbVarModel` | Its only applying reader is `dual_deRham_fil0_of_colmez`, reached through an iff transport and two pass-throughs (`vpDual_of_colmezFontaine`, then `vpDual_clauses_of_colmezFontaine`). It applies the row at generic (p, F, A) and uses clause C3 in both outputs; the last point comes from an earlier census. |
| `silverbergZarhinThm34Printed` | Used for general abelian varieties, including J₁(N) through the consumers of Faltings' Tate and semisimplicity theorems, so it cannot be narrowed to potential good reduction. |
| `modularHTCoeff` | Its weight k is the weight from `panThm104F` (through `g12Weight_of`), which Pan's theorem does not bound; elsewhere k = 2 literally, or 2 ≤ k in context. So the row is needed at every weight k ≥ 2. |
| `carayolThmAFrob` | Used generically in the H part (`carayolThmAIrr_of_frob`). |
| `buzzardXDV15Lit`, `pazukiCor13Upper`, `gaudronRemondThm14GR1`, `gaudronRemondDuke163Bost`, `vonKanelLemma41Print` | No special case was found. |
