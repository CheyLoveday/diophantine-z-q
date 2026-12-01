# Adversarial AI readings: SGA 7 IX Théorème 3.6, Conrad's Theorem 5.14 and Duke 163 p. 2101 (2026-11-27/28)

**Result.** Three new leaves replace three GLUE rows, each equivalent in Lean to the field it replaces:

- **`silverbergZarhinThm34Printed`** replaces `silverbergZarhinThm34`. It is a direct instance of SGA 7 I, Exposé IX, Théorème 3.6 (Grothendieck), specialized to `S = Spec O`, with the Néron model taken as given (§2).
- **`afConradThm514`** replaces `afCharpolyDS965`. It is Theorem 5.14 (Shimura) of Conrad's appendix to Ribet–Stein's *Lectures on Serre's conjectures*, without its dimension clause (§3).
- **`gaudronRemondDuke163Bost`** replaces `gaudronRemondSec9LowerGR1Weak`. It is the inequality h_F(A) ≥ −3g/2 as printed on p. 2101 of Gaudron–Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), for g ≥ 1. The case g = 0 is proved in Lean (§4).

No reader found a clause stronger than the print or a missing hypothesis. The ratings (§5) follow the rulings of 2026-11-28 by the coordinating AI agent under the maintainer's delegation (recorded in docs/DECISIONS.md with this fold):

- the first leaf: LEAF in both columns;
- the second: strictest GLUE, because only the authors' own versions confirm the theorem's number in the 2001 print;
- the third: strictest GLUE, because it is an attributed sentence whose proof is in the cited GR1 Corollaire 8.4.

No person has read these pages for these leaves. Under the maintainer's ruling of 2026-11-26 (STATEMENT-CHECKS.md, "Adversarial AI readings"), an adversarial AI reading stands in for the human reading, and the evidence stays AI-READ. For the first leaf, a human reader (CheyLoveday) read the same SGA 7 pages for the earlier statement (Deicyde/diophantine-z-q#14, comment 7200201479). That reading rated the earlier statement a consequence for one reason only, that it asserted the Néron model; this leaf takes the Néron model as given.

## 1. Method

Each leaf had three independent AI readings, run on three different model families (Claude, GPT, Gemini) so that they would not share blind spots. Each reader:

- worked from page images or the hashed PDF, not from a summary;
- gave verbatim quotes with printed page numbers;
- wrote its report without the pull request's description or any other report on the row.

| Lens | Task |
| --- | --- |
| Fidelity | Unfold the Lean statement and the definitions it uses into atomic clauses, and map each clause to the printed text (MATCH, DIRECT INSTANCE, WEAKER or STRONGER THAN THE PRINT, MISMATCH). |
| Skeptic | Try to break the match: hidden standing hypotheses, conventions, whether each Lean definition means the printed notion, vacuity, quantifiers. |
| Red team | Read the source cold, before any Lean, state what it asserts, then list every difference with the Lean and classify it (blocking, acceptable reading step or weakening, cosmetic). |

Sources (legal copies; SHA-256):

| Source | Copy | SHA-256 |
| --- | --- | --- |
| SGA 7 I, Springer LNM 288 (1972), Exposé IX, pp. 347–349, 351 | scans of the Springer edition attached to #14 comment 7200201479 | `f27cc3d827fb9bcc8abe6adeb253f4e8040524336bc1c7229b06812053abdbd9` |
| Silverberg–Zarhin, *Semistable reduction and torsion subgroups of abelian varieties*, Ann. Inst. Fourier 45 (1995), 403–420 | numdam scan | `fc62ba1c9d1315a0c441a3dd7de46a254f379289e630c407a3336c0230d91052` |
| Conrad, *The Shimura construction in weight 2*, appendix to Ribet–Stein, *Lectures on Serre's conjectures*, IAS/Park City Math. Ser. 9, AMS (2001), 143–232 | the authors' revised version (2010), posted on W. Stein's site | `e1bf2b5cd14de064bcb48c4ca843251198db74dd8bcfaad63c26f6773f63f604` |
| the same, the authors' version of 15 April 2003 | compared with the 2010 version for Thm 5.14, Thm 5.12 and the N ≥ 5 paragraph | `8b5152b4579aca334b9b9eae3879b7c1102bcaa3abdb40d3b3e7e3c19759bd24` |
| Gaudron–Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108 | Duke's typeset version of record, posted on the first author's institutional page (docs/research/duke163-version-of-record.md) | `6d62ddb8a0aa8f8b8f803d70060c6a26c7a6f2a00936b85867c830946cf3db12` |
| Gaudron–Rémond (GR1), *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403 | EMS journal file (DOI 10.4171/CMH/322) | `5afec329530089fd62d686f5e75331c91fc97fbf775ad6c4b275fc514459f31e` |

## 2. `silverbergZarhinThm34Printed` (SGA 7 I, Exp. IX, Théorème 3.6)

The statement (`ZInQKernel/Contrib/OneProof/SZ34Printed.lean`) was read at `22edcf4e4` (file SHA-256 `ae444d2d4f2e9f45a1d89acab293ab7c9181f3cb29bf1baa0052485f37f1b904`). The head `65cd11035` changes docstrings only, as the fidelity lens suggested.

| Lens | Verdict |
| --- | --- |
| Fidelity (Claude) | DIRECT INSTANCE |
| Skeptic (GPT) | DIRECT INSTANCE |
| Red team (Gemini) | MATCHES AFTER STATED READING STEPS; nothing stronger than the print, no missing hypothesis |

The print, p. 351:

> Soient S un schéma noethérien régulier connexe de dimension 1, K le corps des fonctions rationnelles de S, A_K un
> schéma abélien sur K. Alors il existe une extension finie galoisienne K' de K, telle que le schéma abélien
> A_K' = A_K ⊗_K K' ait réduction semi-stable (3.4) sur le normalisé S' de S dans K'.

The printed definitions it uses:
- **Définition 3.4, p. 349:** semistable reduction on S means that conditions (i) and (ii) of 3.2 hold.
- **Proposition 3.2(i), p. 347:** « Pour tout s ∈ S, A_s^0 est de rang unipotent nul, i.e. (2.1.5) est une extension d'un schéma abélien par un tore. »
- **§3.2.1, p. 348:** the Néron model exists, is separated of finite type, and localizes to the Néron model over each trait Spec(O_{S,s}).
- **§3.4.0, p. 349:** the condition « se ramène immédiatement par localisation au cas où S est un trait ».

Silverberg–Zarhin restate the theorem as their Theorem 3.4 (pp. 405–406), citing it as "Proposition 3.6 of [7]".

**Reading steps (all three lenses):**
- S is specialized to the trait Spec O.
- E is chosen inside the fixed algebraic closure.
- The closed points of the normalization S′ are the valuation rings V of E over O. Each is a discrete valuation ring, which is proved in Lean. The skeptic proved the converse inclusion: the integral closure is finite over O by the trace pairing, and each such V is its localization at the center.
- Prop. 3.2(i) is read on the Néron model over Spec V, by §3.2.1 and §3.4.0.
- "The Néron model" is read as every Néron model. They are unique up to unique isomorphism (`isIso_neronModelComparison_of_neron`, proved), and `IsSemistableResT` transfers along the isomorphism.
- The generic point of S′ imposes nothing.

**Checks that came out clean:**
- `IsSemistableResT` tests the kernel on all algebras over the algebraic closure of the residue field. It therefore allows a torus that is not split over the residue field, imperfect residue fields included, as Prop. 3.2(i) does.
- The quasi-compactness in `IsNeronModel` completes "de type fini" (§3.2.1) and drops no Néron model.

**Not covered:** SGA 7 I §1.1, which defines the Néron model, is not among the scanned pages. `IsNeronModel` was compared against Silverberg–Zarhin's printed definition (p. 405).

**Equivalence with the replaced field:** `silverbergZarhinThm34_iff_printed`.
- Row ⇒ leaf: semistability passes between Néron models.
- Leaf ⇒ row: Néron models exist over every prolongation, by the existence theorem proved in the tree.

**Re-sourcing search at the one-level standard (2026-11-30).** Since 2026-11-30 the row is LEAF in the strict column and GLUE in the strictest (docs/one-proof/kinds.tsv): SGA 7 I, Exp. IX was read only in a third-party scan, and the proof of Thm 3.6 (p. 351) is not read; this supersedes the row's line in §5. The row needs potential semistable reduction after one finite Galois extension, at all prolongations of an arbitrary discrete valuation ring, for every given Néron model.
- Silverberg–Zarhin, Ann. Inst. Fourier 45 (1995), Thm 3.4 (pp. 405–406) states exactly this, but its proof is "See Proposition 3.6 of [7]" (SGA 7 IX, Thm 3.6).
- Oort, Good and stable reduction of abelian varieties, Manuscripta Math. 11 (1974), Cor. 4.2 (p. 192), after Thm 4.1 (pp. 192–196) and the orthogonality theorem Thm 3.1 (pp. 181–191), is restricted to perfect residue fields (p. 171), and its orthogonality proof rests on Raynaud, Lecture Notes in Math. 119, VIII 2.3 (p. 120), a research citation with no lawful copy; Fossum–Iversen Prop. 7 (p. 189) is also cited.
- Conrad's treatment (Thm 4.2, Prop. 6.5) has the full scope but is in unpublished seminar notes.
- No lawful print with proof reaches the row at one level. A weakening to perfect residue fields would not help, since Oort's proof would still rest on Raynaud.

Silverberg–Zarhin's proof is a citation of SGA 7, and SGA 7 hasn't been read in a lawful copy; the semistable reduction theorem is a research theorem, so the textbook exemption doesn't cover it.

**Custody search (2026-11-30).** No lawful copy of SGA 7 I exists: it is published only by Springer, and the Société Mathématique de France's re-editions (Documents Mathématiques) cover SGA 1, SGA 2 and SGA 3 I and III only. Other prints cite rather than prove the theorem: Deligne–Mumford, Publ. Math. IHÉS 36, p. 75, and Raynaud, ICM 1970, p. 473, cite SGA 7 IX; Mumford, Compositio Math. 24, gives a construction only; Bosch–Lütkebohmert, Invent. Math. 78, Thm 8.2, is rigid-analytic only. Oort, Manuscripta Math. 11 (1974), Thm 4.1 and Cor. 4.2 (pp. 192–196), prove stable reduction over K(A[ℓ]) for ℓ > 2g + 1 over perfect residue fields, but the orthogonality theorem Thm 3.1 (pp. 181–191) cites Raynaud, LNM 119, a research citation with no lawful copy, so narrowing the row to perfect residue fields would not make it LEAF. Bosch–Lütkebohmert (Topology 30) and Artin–Winters (Topology 10) were not fetched (Elsevier only). The row is not pursued further unless a lawful copy of SGA 7 or of Raynaud, LNM 119, appears.

## 3. `afConradThm514` (Conrad, Theorem 5.14)

The three lenses read the statement as first written (`AfConradShimura.lean`, SHA-256 `add144816fef0416d2a3f6fee19078a81bbae7f1e0b893ee67117e8df3a7c420`). The final text, at `e13af8719` (SHA-256 `e4e8fcba9ec79329589f9c9a41b0b8e7d1c6c847b73164412f5b0635a6522a0a`), changes how the polynomial and Mathlib's instance arguments are written. A fourth reading compared the two texts and found them **equivalent and exact**. The final text compiles in the hosted discharge check: `afCharpolyDS965_of_conrad` assumes only `AfConradThm514`, with the standard axioms.

| Lens | Verdict |
| --- | --- |
| Fidelity (Claude) | EXACT MATCH, with two weakenings |
| Skeptic (GPT) | EXACT MATCH for the rank and characteristic-polynomial claim, with the weakenings |
| Red team (Gemini) | MATCHES AFTER STATED WEAKENINGS; nothing stronger than the print, no missing hypothesis |
| Delta (Claude), final text | EQUIVALENT AND EXACT |

The print, p. 73 of the appendix (the authors' revised version):

> We have dim A_f = [K_f : Q] and V_ℓ(A_f) is free of rank 2 over Q_ℓ ⊗_Q K_f, with Frob_p having characteristic
> polynomial X² − (1 ⊗ a_p(f))X + 1 ⊗ pχ_f(p) for all p ∤ Nℓ

**What the print rests on:**
- Definition 5.13 (A_f is the quotient of Pic⁰ X₁(N)/Q by p_f ⊂ T₁(N), with T₁(N) acting through its ( )_*-action), and Definition 5.6 ((T_p)_* = Alb(π₂) ∘ Pic⁰(π₁), ⟨n⟩_* = Alb(I_n)).
- "Frob_p denotes an arithmetic Frobenius element at p" (p. 73).
- "Fix an integer N ≥ 5" (p. 63).

**Conventions checked independently by the lenses:**
- The Hecke direction: the pushforward (T_p)_*, computed on lattices for p ∤ N and p | N.
- The diamond operator, through the lower-right entry: (E, dP).
- Arithmetic Frobenius.
- The factor order Q_ℓ ⊗ K_f.
- That Lean's coefficient field (all a_n) is Conrad's K_f, by weak multiplicity one.
- That N ≥ 2 against N ≥ 5 adds no cases: the weight-2 cusp space vanishes for N < 5 (p. 63).

**Weakenings:**
- The clause dim A_f = [K_f : Q] is dropped.
- X₁(N), the Jacobian, the Hecke operators, A_f and the K_f-action are taken as characterized inputs, not constructed. That K_f is a number field is an input, which Conrad asserts.

**What Conrad leaves to other sources.** These are recorded by the lenses, not defects of the leaf:
- Theorem 5.1 (the Hecke compatibility of the Shimura isomorphism) is stated without proof "for reasons of space".
- Several compatibilities are referred to his [18, Ch. 3].
- The existence of X₁(N) and X₁(N, p) is cited.

The identification of the Diamond–Shurman model with Conrad's moduli model (Weber functions) and "not in the old span ⇔ new" (Li) are tree results, not Conrad's.

**Editions.**
- The texts of Theorem 5.14, Theorem 5.12 and the N ≥ 5 paragraph are identical in the 2003 and 2010 versions, up to text-extraction artifacts.
- Neither version is the AMS 2001 print. zbMATH 1160.11327 records the volume and pages but not the theorem numbers.
- Under the ruling of 2026-11-28 on author copies, an author copy counts once an independent record (publisher page or preview, Crossref, zbMATH, MathSciNet) confirms the numbering. Until then the strictest column stays GLUE.

**Equivalence with the replaced field:** `afCharpolyDS965_iff_conrad`, through the decomposition of Q_ℓ ⊗ K_f over the places above ℓ and Mumford's torsion theorem, both proved in the tree.

**Re-sourced to Ribet (2026-12-01).** Since 2026-12-01 the row is LEAF in both columns (docs/one-proof/kinds.tsv), which supersedes the residual given in §5. Ribet, Twists of modular forms and endomorphisms of abelian varieties, Math. Ann. 253 (1980), §4, pp. 50–51 (GDZ scan), states the row's content: on p. 50 the ℓ-adic Tate module is a free E⊗ℚ_ℓ-module of rank 2, and on p. 51 Frobenius at p ∤ ℓN has trace a_p and determinant ε(p)p over E⊗ℚ_ℓ, "because of the Eichler-Shimura relation (see [15, Sect. 1] and [18, Chap. 7])", with [15] = Shimura, Ann. of Math. 95 (1972), and [18] = Shimura, Introduction to the arithmetic theory of automorphic functions (1971). Under the reading standard, the content of [18, Chap. 7] is standard textbook material (decision of 2026-12-01, delegated), and the freeness, which Ribet does not cite separately, is standard content of the same chapter. The equivalence of the characteristic polynomial with the trace and determinant is a Lean theorem. Three lenses on three model families found no clause of the row stronger than Ribet's text (MATCHES WITH CAVEATS; the fidelity and red-team lenses report nothing blocking). The skeptic notes that the identification of the row's model of X₁(N), its Albanese Hecke action and arithmetic Frobenius with Shimura's model was not re-read in full; it gives no counterexample, and Ribet's data rule out the μ_N model. Reading steps: Shimura's model, arithmetic Frobenius, ε = χ and E = K_f. The row is weaker than the print on unramifiedness, on dim A_f and in allowing N ≥ 2. On 2026-12-01 a re-read of the model and operator dictionary found no mismatch: Lean's `X1` model is Shimura's (E, P) model via `weberFieldComparison`, and T_p and ⟨d⟩ are the Albanese operators, matching Ribet's ξ_p (p. 44) and Conrad's (T_p)_*; the operators are pinned by `X1TauPoints` and `ConstOnTauPoints`, both true and neither a Lean theorem.

## 4. `gaudronRemondDuke163Bost` (Duke 163, p. 2101)

**Reading of 2026-11-27.** The statement (`GRDuke163Report.lean`) was read at `807ddbd44` (SHA-256 `c01c4b42429f4c53f762ef057a38aca2e33a3a5aae1345f75594b0ff11f6faa0`), against Duke pp. 2058, 2098, 2101, 2102 and GR1 pp. 351–352. The head `a850d7d04` changes docstrings only.

| Lens | Verdict |
| --- | --- |
| Fidelity (Claude) | DIRECT INSTANCE (no material weakening) |
| Skeptic (GPT) | DIRECT INSTANCE, as an attributed statement |
| Red team (Gemini) | MATCHES AFTER STATED WEAKENINGS if attributed statements are accepted as leaves; otherwise DOES NOT MATCH as a proved theorem |

The print:
- **p. 2101:** « en notant que h_F(A) ≥ −3g/2 (minoration de Bost) ».
- **The setting, p. 2058:** « Soient donc k un corps de nombres et A une variété abélienne sur k de dimension g ≥ 1 », with h_F(A) « la hauteur de Faltings stable de A (avec la normalisation originale de Faltings, voir [GR1, paragraphe 2.3]) ».
- **The same bound on p. 2098**, for the factors C_{i,j}, « due à Bost (voir [GR1, Corollaire 8.4]) ».
- **And on p. 2102:** « h_{F,K}(B₁) ≥ h_F(B₁) ≥ −(3/2) dim B₁ ≥ −(3/2) g ».

**Generality.** The red team read p. 2101 as tied to the A of the proof. The fidelity and skeptic lenses read it as the theorem's A, which is any A over k of dimension g ≥ 1 (p. 2058), since the bound uses none of the proof's auxiliary constructions; pp. 2098 and 2102 apply it to other abelian varieties.

**The height.** All three found `IsGR1StableHeightOriginal` to be the height of GR1 §2.3 in Faltings' original normalization:
- a semi-abelian model;
- ε*Ω^g;
- the metric without π;
- the normalized Arakelov degree;
- h_F = h − (g/2) log π (GR1 p. 352).

**Reading of 2026-11-28 (the question whether GR1 p. 352 prints the weakening).** Three lenses (Claude, GPT, Gemini) read GR1 p. 352, p. 400 and Duke pp. 2058 and 2101.
- All three found that GR1 p. 352 does **not** print h_F(A) ≥ −(3/2) dim A for an abelian variety. The coefficient 3/2 occurs there only inside the bound for an abelian subvariety B of a polarized A: h_F(B) ≤ h_F(A) + log h⁰(B, L) + (3/2) dim B⊥. Reading the row off it at B = 0 needs conventions the passage does not print, and a polarization.
- All three read Duke p. 2101 as printing the inequality for g ≥ 1 in the setting of p. 2058, as an attributed remark inside a proof.

**Ruling (2026-11-28, the coordinating AI agent under the maintainer's delegation).** The attributed sentence counts as printed: its attribution points to GR1 Cor. 8.4, which is refereed, passed three lenses (docs/research/item-m-adversarial-readings.md) and proves a statement implying the sentence. The rating is strict LEAF, strictest GLUE.

**Equivalence with the replaced field:** `gaudronRemondDuke163Bost_iff`. The case g = 0 is proved by `isGR1StableHeightOriginal_eq_zero_of_dim_zero`: an abelian variety of dimension 0 is a point, and its height is 0.

**Height reading steps.** These are as for `gaudronRemondThm14GR1`:
- commutativity and the global-sections lattice are proved (#234, #237, #240);
- the definitional reading is closed in Lean too: the sheaf of relative differentials, its pullback and top exterior power (#260, #264), and the comparison with Ω_{X/S} (HeightModelM5.isIso_omegaCompare, #270).

**Re-sourcing search at the one-level standard (2026-11-30).** Since 2026-11-30 the row is LEAF in the strict column and GLUE in the strictest, the residual being Bost, Duke Math. J. 82, §4.3, Thm 4.10 (research, no lawful copy) (docs/one-proof/kinds.tsv); this supersedes the residual given in §5. The row needs −(3/2)g ≤ h_F (Faltings' (i/2)^g normalization). Bost's Bourbaki exposé 795 states only an unnamed constant and sends the general case to Duke 82 (§4.3). Gaudron–Rémond, Comment. Math. Helv. 89, appendix §8 (Thm 8.1, Cor. 8.4) prints a proof giving h_F ≥ −(g/2)·log(2π²), but it rests on Duke 82 §4.3 (Moret-Bailly models), Thm 4.10(ii) and Thm 4.10(v) (the slope formula, needed for semi-stable Néron models), and on Raynaud's Manin–Mumford theorem. Moret-Bailly's published work covers the slope formula only for good reduction (Compositio 75, Thm 3.3); Pinceaux de variétés abéliennes (Astérisque 129) gives the algebraic key formula over semi-stable models (VIII 1.3, App. 1 Thm 2.1) but announces the archimedean norm without proof (p. 191), extends only powers L^{⊗N} on the Néron model (III 4.4), and leaves the height properties to the reader (III 4.4.1). Autissier and Pazuki cite Bost. No lawful print covers the row at one level.

## 5. Ratings

| New leaf | Replaces | Strict | Strictest | Residual |
| --- | --- | --- | --- | --- |
| `silverbergZarhinThm34Printed` | `silverbergZarhinThm34` | LEAF | LEAF | none (the reading steps are background identifications; SGA §1.1 not scanned) |
| `afConradThm514` | `afCharpolyDS965` | LEAF | GLUE | journal numbering confirmed only by the authors' own 2003 and 2010 versions |
| `gaudronRemondDuke163Bost` | `gaudronRemondSec9LowerGR1Weak` | LEAF | GLUE | attributed sentence; the proof is in the cited GR1 Cor. 8.4 with a numerical weakening |

All three are same-count folds: each leaf is equivalent in Lean to the field it replaces.
