# Adversarial AI reading: the proof of Gaudron–Rémond's Corollaire 8.4, and Duke 163 p. 2101 (2026-11-29)

**Result.** Three independent lenses, on three model families, agreed on two points.

- **GR1 proves its Corollaire 8.4 itself.** The paper is Gaudron–Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403. The proof comes as a corollary of the paper's own §8, and is not a restatement of Bost's theorem with a citation.
- **The chain to Duke's sentence is exact.** Corollaire 8.4, then GR1's printed normalization h_F = h − (g/2) log π (p. 352), then the numerical step ½ log(2π²) < 3/2 gives Duke Math. J. 163 (2014), p. 2101, "h_F(A) ≥ −3g/2 (minoration de Bost)", for g ≥ 1. The numerical step is printed on p. 352 as log(π√2) ≤ 3/2 and is proved in Lean.

The old strictest residual of `gaudronRemondDuke163Bost`, "attributed sentence; the proof is in the cited GR1 Cor. 8.4 with a numerical weakening", is thereby resolved as an attribution. But the skeptic found one step of GR1's printed proof stated too strongly, the choice of theta coordinates on p. 397, and repaired it by an argument that is neither printed nor checked in Lean. So the row stays LEAF in the strict count and GLUE in the strictest, with the residual narrowed to that repair (ruling 2026-11-29, the coordinating AI agent under the maintainer's delegation). The repair being printed, or proved in Lean, would clear it.

No person has read these pages. Under the maintainer's ruling of 2026-11-26 (STATEMENT-CHECKS.md, "Adversarial AI readings"), an adversarial AI reading stands in for the human reading, and the evidence stays AI-READ. The statement of Corollaire 8.4 over the GR1 height passed an earlier three-lens reading (docs/research/item-m-adversarial-readings.md). That reading did not read the proof, and this one does.

## Copies

| Source | Copy | SHA-256 |
| --- | --- | --- |
| GR1, Comment. Math. Helv. 89 (2014), 343–403, DOI 10.4171/CMH/322 | the publisher's file. DOI 10.4171/CMH/322 resolves to EMS Press, ems.press/journals/cmh/articles/12625, whose metadata gives citation_pdf_url https://ems.press/content/serial-article-files/43351, citation_fulltext_world_readable and online access type "free". ems.press/robots.txt reads "User-Agent: * / Allow: /". A fresh download on 2026-11-29 is byte-identical to the copy read earlier. | `5afec329530089fd62d686f5e75331c91fc97fbf775ad6c4b275fc514459f31e` |
| Gaudron–Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108 | Duke's typeset version of record, posted on the first author's institutional page. Its p. 2057 prints « DUKE MATHEMATICAL JOURNAL Vol. 163, No. 11, © 2014 DOI 10.1215/00127094-2782528 Received 4 October 2012. Revision received 4 November 2013. » (docs/research/duke163-version-of-record.md). | `6d62ddb8a0aa8f8b8f803d70060c6a26c7a6f2a00936b85867c830946cf3db12` |

## Verdicts

| Lens | Cor. 8.4 | Duke p. 2101 from Cor. 8.4 |
| --- | --- | --- |
| Fidelity (Claude) | PROVED IN GR1 (citations inside the proof) | EXACT |
| Skeptic (GPT) | PROVED IN GR1, not cited only | EXACT |
| Red team (Gemini) | PROVED IN GR1 | EXACT |

## The proof in GR1

**The purpose of the appendix, §8, p. 395:**

> L'objectif de cet appendice est de démontrer le théorème de Bost utilisé dans le travail d'Autissier [Au]. Il est énoncé dans les notes [Bo3], p. 5, et repris dans [Gr], p. 100, […] mais aucune démonstration ne semble avoir été publiée à ce jour.

GR1 thus gives what it presents as the first published proof. [Bo3] and [Gr] are sources of the statement only, not inputs to the proof.

**The chain.**
- **Théorème 8.1** (p. 396) is Bost's inequality a ≤ (1/[k:Q]) Σ_σ ∫ log|F_σ(τ_σ p + q)| dp dq, with a = −(h(A) + (g/2) log(2π))/2. It rests on:
  - **Lemme 8.2** (p. 396, proved pp. 396–397): ∫|F_σ|² = 1 and the theta function attached to the Appell–Humbert data;
  - **Lemme 8.3** (p. 398, proved there): a ≤ ĥ_L(x) + (1/[K:Q]) Σ log|F_σ(z_σ)|. Its proof uses a Moret-Bailly model ([Bo2] §4.3), the slope of the evaluation line equal to the Néron–Tate height ([Bo2] Thm 4.10(ii)), and μ̂(H̄) = a (GR1 §6.1, eq. (2)).
  - Théorème 8.1 itself is proved under its own heading on pp. 399–400, by averaging over N-torsion points. Raynaud's Manin–Mumford theorem [Ra1] gives t_N = O(N^{2g−2}), and the limit is taken by monotone convergence.
- **Corollaire 8.4** (p. 400):

> Corollaire 8.4. Pour toute variété abélienne A définie sur un corps de nombres, on a h(A) ≥ −(1/2)(dim A) log(2π).

  Its printed *Démonstration*:
  - in the principally polarized case, by concavity of the logarithm and Lemme 8.2(1), ∫ log|F_σ| ≤ ½ log ∫ |F_σ|² = 0, so a ≤ 0;
  - in general, by Zarhin's trick, A⁴ × Â⁴ « qui est principalement polarisée de hauteur 8h(A) et de dimension 8 dim A ». The height identity uses additivity and h(Â) = h(A), printed on p. 352 with a citation of Raynaud [Ra2, Cor. 2.1.3].

**Results cited inside the proof:**
- Moret-Bailly models and Bost's slope theorem [Bo2];
- Raynaud's Manin–Mumford theorem [Ra1];
- Zarhin's trick;
- [Ra2, Cor. 2.1.3].

These are standard results cited within a proof; Bost's theorem itself is proved.

**Two points the skeptic found.** Neither repair assumes Bost's bound.
1. **A typo.** On p. 399 the inner average over the embeddings of K_N is printed with [k : Q]; it must be [K_N : Q].
2. **A misstatement, the strictest residual.** The choice of theta coordinates on p. 397 is stated too strongly: a fixed symmetric representative of L need not be the displayed theta bundle in pointed coordinates. As written it is false: at τ = i the standard theta section does not vanish at the origin, while the section of O([0]) does. The skeptic's repair allows the representatives to differ by a translation by a two-torsion point at each embedding; for even N this permutes the torsion grid and leaves the average and the integral unchanged. The repair is the lens's own argument, examined by one lens, neither printed nor checked in Lean.

## The chain to Duke p. 2101

- **The height.** GR1 §2.3 (pp. 351–352) defines h(A) on a semi-abelian model after a finite extension, with the norm (2π)^{−g} ∫|s ∧ s̄|, independently of the choices. It then prints « la définition originale h_F(A) de Faltings [Fa] ne fait pas apparaître le π dans la définition de la norme ci-dessus et donc on a h_F(A) = h(A) − (g/2) log π ».
- **Duke's height.** Duke p. 2058: h_F is « la hauteur de Faltings stable de A (avec la normalisation originale de Faltings, voir [GR1, paragraphe 2.3]) ». This is the same h_F.
- **The arithmetic.** Cor. 8.4 gives h_F(A) ≥ −(g/2) log(2π) − (g/2) log π = −(g/2) log(2π²). Since ½ log(2π²) = log(π√2) < 3/2, this gives h_F(A) ≥ −3g/2 for every g ≥ 0. GR1 prints the numerical step on p. 352, « en majorant log(π√2) ≤ 3/2 ».
- **Duke's own citation.** Duke p. 2098 cites the bound: « la minoration de la hauteur de Faltings h_F(C_{i,j}) ≥ −(3/2) dim C_{i,j} due à Bost (voir [GR1, Corollaire 8.4] en prenant garde à la différence entre h(·) et h_F(·) rappelée au paragraphe 2.3) ». The p. 2101 sentence refers back to it.

**In Lean**, on main 50354a24:
- `ZInQ.HeightModelM.gaudronRemondSec9LowerGR1Weak_of_GR1` (HeightModelM/Rows.lean) goes from Corollaire 8.4 over the GR1 height (`GaudronRemondSec9LowerGR1`) to −(3/2) g ≤ h_F. It uses:
  - `ZInQ.BostGR9.deligne_bound_iff` (GaudronRemondSection9.lean): −(g/2) log 2π ≤ x + (g/2) log π ↔ −(g/2) log(2π²) ≤ x;
  - `ZInQ.BostGR9.half_log_two_pi_sq_lt`: ½ log(2π²) < 3/2.
- `ZInQ.GRDuke163.duke163_of_gaudronRemondSec9LowerGR1Weak` (GRDuke163Report.lean) then gives the leaf.

All three lenses found that the Lean step is exactly this numerical step, with no added hypothesis.

## Rating

| Field | Strict | Strictest | Note |
| --- | --- | --- | --- |
| `gaudronRemondDuke163Bost` | LEAF | GLUE | the attribution resolved: Duke's attributed sentence is GR1 Cor. 8.4 (printed with proof in GR1 §8; three lenses on the statement, 2026-11-27, and on the proof, here), plus the printed normalization of GR1 p. 352, plus the numerical weakening, which is printed on p. 352 and is a Lean theorem; strictest residual: the repair of the theta-coordinate step of p. 397, unprinted |

The rating is a records change only; the field and its statement are unchanged.
