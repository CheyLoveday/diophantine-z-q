# RCLeaves step fields keyed to the manuscript's appendices, v0.1 (keys only), 2026-11-28

v0.1 corrects v0 (md5 1113ed97). v0 keyed only numeric tex lines. EvenUpperRC11Inputs (RC/Wiring/EvenUpper3.lean:45) cites Appendix E by label and tag ("App E `ex:app-even-phase`", "App E (E.8)"), so v0 wrongly said Appendix E holds no open clause. Labels and tags now resolve to their tex lines, and each step definition's own docstring and its bullets are rows too, which gives 258 rows.

Main 4cf2d1088910d977abc50cd341cc07b794ec1336. Requested by the lead after the owner's direction (verbatim): "Let's make sure we are also following Elliot's original manuscript there are still several assumptions that need to be decomposed following his appendix".

## What this is

- Scope: the eleven step fields of RCLeaves (RC/Wiring/Leaves.lean:577; hRC = Theorem 5.3 is a frozenTarget argument, Main.lean:342, and RCLeaves is its decomposition).
  - PreLeaves: stage_support, aux_factor, even_upper, eq35.
  - PostLeaves: companion, address, calibration, common_coordinate, prim_regular, clearing_model, base_zero.
  - odd_staged is skipped (the O.7 lanes hold it).
- Rows: each field, its numbered docstring clauses, and the fields of the model structures its definition names. That makes 258 rows in rc-steps-main.tsv, built by make_rc_steps.py, a static parser that compiles nothing.
- Keys: each row is keyed by the tex lines its own docstring cites, and by the \label and \tag lines of the labels (ex:...) and tags ((E.8), (F.1), ...) it names. These are mapped to the \section and \subsection boundaries of diophantine_zq.tex at the same SHA. Rows without their own citation inherit their parent's.

## Appendix view

| subsection (tex) | RCLeaves clauses keyed here (outside odd_staged) | proof-formalized blueprint articles whose tag or proposition sits here |
|---|---|---|
| E.1 One retained class (6832) | none (odd_staged's docstring cites 7175-) | tags (K6) 6945, (K7) 6978, (K10) 7043, (E.1) 7092, (E.4a) 7585, (E.5) 7605 |
| E.2 Central saturation and the numerical lower bound (7613) | even_upper, bullet 2: (3.2), lane RC11's EvenScalar32 at an existential level N₀, citing "App E (E.8)" (7775) and tex 1832-1844, 1944-1946. ELLIOT | (E.6) 7642, (E.7) 7658, (E.8) 7775, (E.9) 7784 |
| E.3 The actual even form and its phase (7791) | even_upper, bullet 1: (3.3a), units of the normalized even symbol with L_*(p) ≠ 0 and v₂L_*(p) ≤ 2ω(p) + C₀, citing "App E `ex:app-even-phase`" (7792), (F.1) 10079-10087 and tex 2302-2310. ELLIOT | (E.10) 8023, (E.11) 8141, (E.12) 8160 |
| F head (8206-8223) | none | (O.1) 8217 is statement-only, not proved |
| F.1 A fixed witness and one compatible sequence (8224) | stage_support (8226-8228, 8246-8258; the field's derived specs are PROVED) | (O.2) 8398 |
| F.2 Local functions and the theta sum (8408) | none; odd_staged only | Prop. F.2 odd theta form (8409) |
| F.3 Transformation law and recurrence (8623) | none; odd_staged only | none (tags (O.5a)-(O.6) have no article) |
| F.4 The unaveraged point comparison (9101) | none. (O.7) at 9113 is the O.7 lanes' (odd_staged via SamePlaceData) | Prop. F.3 theta comparison (9103), Prop. F.4 visibility (9407) |
| F.5 Integer divisions and actual trace operators (9446) | 23 rows (address 21, aux_factor 2). address's density models: EvenDensityModels and GaloisDensityModel fields M, t, d, F, read, trace_mul, det_orbit, two_fresh, trace_one, t_class, kummer, isOpen, unramified, reading, o12, and OddDensityModels. Also aux_factor clause 2 (coefficient rules "realized in App F, tex 9447-9976"). Kinds: GLUE trace identities, Kummer, openness and unramifiedness (9705-9750); ELLIOT readings (9671-9704, 9905-9918) | Prop. F.5 coefficient rules (9447); (O.9) 9573, (O.10) 9589, (O.11) 9630, (O.12) 9883 |
| G.1 An absolute bound of five new primes (9995) | none | Prop. G.1 five primes (10001) |
| G.2 The even upper transfer (10055) | 9 rows (even_upper 4, aux_factor 3, address 2). aux_factor: clause 4, seeds at prepared types (10096-10098, 10131-10132, 10139; DEPARTURE: the text asks at every total type). even_upper (10079-10129). address | (F.1) 10091, (F.2) 10126 |
| G.3 The odd minimum is chosen after its lower bound (10151) | none | (F.5) 10184, (F.6) 10200, (F.7) 10248 |
| G.4 Nonempty rational seed and a common finite stage (10258) | 12 rows. address: 11 (10288-10318, 10533-; seeds, fresh primes, label data). companion's definition (10282, 10292-10293, 10519-10521) | Props. G.4 (10259), G.5 (10508), G.6 (10554), G.7 (10792) |
| G.5 One coordinate in the final contradiction (10862) | none | (F.8) 10893 |

Tags in E, F and G with no blueprint article of their own (they may sit inside a proposition's article):
- E: (K1)-(K5), (K8), (K9), (K12)-(K16), (E.2), (E.3), (E.4).
- F: (O.3), (O.4), (O.5a)-(O.5c), (O.5), (O.6), (O.7), (O.8).
- G: (F.3), (F.4), (G.4a)-(G.4d), (G.1a).

Subsections are placed by \subsection lines and tags by \tag lines of diophantine_zq.tex at 4cf2d1088. The blueprint articles cite only "Appendix E/F/G" (manuscript.md anchors), so their placement here comes from those tag lines.

All appendix-e, -f and -g articles are proof-formalized except appendix-f (O.1) genus point, which is statement only. So inside the appendices, the open RCLeaves inputs are E.2 and E.3 (even_upper's (3.2) and (3.3a)), F.5 (address's density models, aux_factor's coefficient rules), G.2 (aux_factor's seeds, even_upper's cubes, address) and G.4 (address, companion). The rest of E, F and G is proved as blueprint theorems, or sits under odd_staged.

A lead for the scan, unverified: proposition-7-2-even-scalar.md lists ZInQ.Manuscript.RC.GlueSweep.Even.evenScalar32_of_kato_ecurve as proof-formalized. If it concludes EvenScalar32 from prints at a level and normalization that match, even_upper's bullet 2 has an in-tree route.

## Main-text view (where most step rows are keyed)

| subsection (tex) | rows (by step field) |
|---|---|
| 7.1 The even coefficient calculation (1825) | 3: even_upper (3) |
| 7.2 Nonvanishing with all support restrictions (1968) | 1: stage_support (1) |
| 7.3 Coefficient symbols and the finite address lemmas (2006) | 11: aux_factor (6), even_upper (4), address (1) |
| 7.4 The genus lower bound precedes normalization (2403) | 7: stage_support (1), eq35 (6) |
| 7.5 A fixed nonzero witness and actual odd forms (2460) | 1: stage_support (1) |
| 7.6 One common family and the final order of choices (2553) | 5: companion (2), address (1), prim_regular (1), base_zero (1) |
| 8 head (2718) | 4: companion (1), calibration (1), prim_regular (1), base_zero (1) |
| 8.1 Finite Heegner descent (2834) | 1: base_zero (1) |
| 8.3 Actual support comparisons (3470) | 2: clearing_model (2) |
| 8.4 The same functional at every localization (3704) | 6: eq35 (3), clearing_model (2), base_zero (1) |
| 8.5 Central identity, torsion and the primitive coordinate (3894) | 21: eq35 (4), calibration (8), common_coordinate (1), prim_regular (1), clearing_model (1), base_zero (6) |
| 9.1 Finite free models and the inner limit (4390) | 6: eq35 (6) |
| 9.4 Switches and the varying-companion estimate (4833) | 20: eq35 (14), prim_regular (6) |
| 9.5 Actual augmentation and the fixed-field count (5207) | 7: clearing_model (6), base_zero (1) |
| 9.6 Determinant clearing and the missing-address contradiction (5486) | 7: clearing_model (6), base_zero (1) |
