# Adversarial AI reading: Berger, Théorème 0.7 (Invent. Math. 148 (2002)), and its journal numbering (2026-11-27, 2026-11-29)

**Result.** The row `HDec.PkgI4.PanDict.BergerSurveyF` (field `bergerSurveyF`) is a direct instance of Théorème 0.7 of L. Berger, *Représentations p-adiques et équations différentielles*, Invent. Math. 148 (2002), 219–284. The instance is at K = Q_p, through Fontaine's definitions of potential semistability and of B_st inside B_dR. Three independent lenses read it:

- fidelity: DIRECT INSTANCE;
- skeptic: DIRECT INSTANCE;
- red team: MATCHES AFTER STATED WEAKENINGS, the weakenings being the specializations K = Q_p and V = E^n.

No reader found a clause stronger than the print or a missing hypothesis.

The theorem was read in the author's post-referee copy. Two refereed papers by other authors cite it as Théorème 0.7 of the journal paper (§4). The ruling of 2026-11-28 on author copies is therefore met (ruling 2026-11-29, by the coordinating AI agent under the maintainer's delegation), and the row is rated LEAF in the strict and the strictest count.

No person has read these pages. Under the maintainer's ruling of 2026-11-26 (STATEMENT-CHECKS.md, "Adversarial AI readings"), an adversarial AI reading stands in for the human reading, and the evidence stays AI-READ.

## 1. Method, copies and row

There were three independent AI readings on three model families (Claude, GPT, Gemini), made on 2026-11-27. Each worked from page images of the author copy and of Fontaine's Exposé III, and from the Lean files, without the pull request's description or any other report on the row.
- The fidelity lens mapped the row clause by clause.
- The skeptic tried to break the match.
- The red team read the sources cold before any Lean.

| Item | Copy | SHA-256 |
| --- | --- | --- |
| Berger, Invent. Math. 148 (2002), 219–284 | the author's copy on his institutional page (`article02.pdf`), dated "Mai 2002" at the end of the text. It thanks the referee (p. 8) and calls itself "une version améliorée de ma thèse" (p. 8). | `aada448ae1e8536e370e743a2dd9ca96768ff9f3cf85e1816bb6f88e92f544df` |
| Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), Exp. III | numdam scan | `ace926ffda578dacfe8a333c38d450235506ebe18f558ee9bfcb96dc6f70a8ec` |
| the row's statement, as `BergerInvent2002Thm07` (`Iff.rfl` to `BergerSurveyF`), `ZInQKernel/Contrib/OneProof/BergerInvent2002Thm07.lean` at `a071ad4d` (#231) | | `1c8391a529019752572b6060c605a3ae549b890a9b2d824388da7f91b961f6dc` |
| the definitions: `PanBergerFontaine.lean`, `PanBergerPrinted.lean`, `BergerBst.lean` | | `a2c0bb48…`, `678f76df…`, `ef23388a…` |

**Re-check on 2026-11-29.** The row was re-checked against main at `f464db4e4`. The files that define it are byte-identical there to the files read: `PanBergerFontaine.lean`, `PanBergerPst.lean`, `PanBergerDict.lean`, `AxSenTate.lean`, `PanBergerPrinted.lean`, `BergerBst.lean` and `PanBerger.lean` (`git diff a071ad4d f464db4e4` on these paths is empty). So the reading applies to the current row.

## 2. Verdicts

| Lens | Verdict |
| --- | --- |
| Fidelity (Claude) | DIRECT INSTANCE |
| Skeptic (GPT) | DIRECT INSTANCE |
| Red team (Gemini) | MATCHES AFTER STATED WEAKENINGS (K = Q_p; V = E^n over Q_p); nothing stronger than the print, no missing hypothesis |

## 3. The print and the clauses

**Théorème 0.7, p. 6:**

> Théorème 0.7. — Si V est une représentation de de Rham, alors V est potentiellement semi-stable.

It is restated and proved as **Corollaire 5.22, p. 52**: "Si V est une représentation p-adique de de Rham, alors V est potentiellement semi-stable". The proof is a consequence of the fact that V is potentially semistable if and only if N_dR(V) is quasi-unipotent (Théorèmes 5.19–5.20), together with André's theorem, which says that this is always the case (Kedlaya and Mebkhout give independent proofs). The proof thus cites André's theorem; it does not prove it.

- **K = Q_p: a specialization.** In §1.1, p. 8, k is perfect of characteristic p, F = W(k)[1/p], and K is finite and totally ramified over F. Taking k = F_p and K = F gives Q_p.
- **V = E^n: MATCH, or a specialization.** A continuous ρ : G_{Q_p} → GL_n(E), with E finite over Q_p, is a p-adic representation of dimension n[E : Q_p] (p. 8); every p-adic representation arises this way, with E = Q_p.
- **de Rham, in dimension form: MATCH.** p. 10 says « B_dR-admissible ce qui équivaut à ce que … D_dR(V) … est de dimension d ».
- **Potentially semistable: MATCH, after reading steps.** Berger defines semistability by B_st-admissibility, equivalently dim_F D_st(V) = d (§1.2, p. 11). Potential semistability is Fontaine's: potential B_st-admissibility relative to the open subgroups (Exp. III 5.6.1, p. 166), in the dimension form « devient B-admissible sur L si dim_{F_L} D_{B,L}(V) = dim_E V » (1.8.5, p. 134), with (B_st)^{G_L} = L_0 (p. 166). The row's `IsPstF` asks for one finite L ⊂ Q̄_p with that dimension equality.
- **Generators ε₀ and w: MATCH.** The row quantifies over every generator of Z_p(1) and of ker θ. The ring does not depend on them (`acrisOf_eq`, `bstFOf_eq_xi`, `tInv_mem_of`), so this adds no strength.

**Reading steps (all three lenses):**
- Berger's B_st = B_max[log[π̄]] is read as Fontaine's B_st ⊂ B_dR, through his « La définition de B_st donnée ci-dessus est légèrement différente de celle de Fontaine, mais le foncteur D_st est le même » (§1.2, p. 11).
- The skeptic checked that this survives the dimension count. It applied §1.2 over each finite L, with base L and F = L_0, where Fontaine gives (B_st)^{G_L} = L_0 (5.6.1, p. 166). The comparison therefore preserves the dimension over exactly the fixed field the Lean conclusion uses.
- B_st is identified with its image in B_dR (Exp. II 4.2.4–4.2.5, p. 86; `range_bstEmb`, #194).
- Potential semistability is read in Fontaine's dimension form (1.8.5, 5.6.1).

## 4. The journal numbering

The author copy does not claim to be the typeset journal version. It is dated "Mai 2002", and its bibliography still lists André's and Mebkhout's papers as « À paraître ». Crossref gives Invent. Math. 148(2), published-print 2002-05-01.

The independent records of the number, banked with the citation evidence (all PDFs hashed):

| Record | Status | Page | Quote |
| --- | --- | --- | --- |
| F. Diamond, M. Flach, L. Guo, *The Tamagawa number conjecture of adjoint motives of modular forms*, Ann. Sci. École Norm. Sup. (4) 37 (2004), 663–727 (Numdam, sha256 `385dc212a14bf884a29564375cf6308f310feac2c0b634c418e7bb46d50472a3`) | refereed journal | p. 669; reference [3] p. 724 | "potentially semistable [3, Theorem 0.7]"; "[3] Berger L., Représentations p-adiques et équations différentielles, Invent. Math. 148 (2) (2002) 219–" |
| S. Ohkubo, *The p-adic monodromy theorem in the imperfect residue field case*, Algebra Number Theory 7 (2013), 1977–2037 (publisher PDF, sha256 `dcd646a318365c0b06fc699ecb8d165f29004da5d1176b80b0c4a917a34cb725`) | refereed journal | p. 1978; reference p. 2036 | "was first proved by Laurent Berger [2002, Théorème 0.7]"; "Invent. Math. 148:2 (2002), 219–284. MR 2004a:14022 Zbl 1113.14016" |

The number is informative because the only public preprint containing the theorem, arXiv math/0102179v3 (October 2001), numbers it Théorème 0.6 (Théorème 5.19 in the body). Its Théorème 0.7 is a different statement: Sen's theorem, which is Théorème 0.8 in the author copy. Both citations agree with the author copy, not with the preprint.

**Corroboration.** Two further published records number neighbouring statements as the author copy does, not as the preprint:
- Marmora, Doc. Math. 9 (2004), p. 422: "[3, 5.20]" for the N_dR functor. In the preprint, 5.20 is André's theorem.
- Berger's own erratum, Astérisque 319 (2008), Appendice B, pp. 36–37: « Démonstration du lemme 5.27 » (the preprint has 5.25), keyed to the journal pages ("p.229 l.3", "Diagramme p. 271").

*Records note (2026-11-29).* A third corroboration, Nakamura, Compositio Math. 145 (2009), p. 899, was dropped: its copy did not come from a host that permits automated access, and the article is not openly licensed. It carried no weight in the rating, which rests on the two refereed citations above.

**An outlier.** Kedlaya, Ann. of Math. 160 (2004), p. 181, cites the journal paper as "[Bg, Lemme V.14]", a number that matches neither version. Third-party citations can therefore carry numbering that is not final.

**Not done.** The journal pages were not compared. The Springer page and MathSciNet serve bot checks, which were not bypassed, and GDZ has no copy of this volume.

## 5. Rating

| Field | Strict | Strictest | Note |
| --- | --- | --- | --- |
| `bergerSurveyF` | LEAF | LEAF | a direct instance of Théorème 0.7 after the reading steps of §3; the author copy's numbering confirmed by two independent refereed records (§4); the journal pages not compared |

The rating is a records change only: the field and its statement are unchanged.

## 6. The D_st identification at the one-level standard (2026-11-30)

Since 2026-11-30 the row is GLUE in both columns (docs/one-proof/kinds.tsv), which supersedes the table of §5. The row's
source is Berger, Représentations p-adiques et équations différentielles (Invent. Math. 148, 2002); in the May 2002
author copy, §1.2, p. 11 reads "La définition de B_st donnée ci-dessus est légèrement différente de celle de Fontaine,
mais le foncteur D_st est le même", without proof.

A composite route exists:
- Berger 2002, Prop. 3.4 (p. 28) and Thm 3.6 (p. 29) prove the comparison between the B_max-logarithmic, B̃-logarithmic
  and Robba-ring descriptions; their outside inputs are Fontaine, Exposé II, §4.3.2 (the logarithm) and
  Cherbonnier–Colmez, Cor. III.5.2 (overconvergence).
- On Fontaine's side, Berger, Astérisque 319 (2008), §V.3(1), p. 35 states the formula; Colmez, Astérisque 290 (Bourbaki
  exp. 897), p. 59, note 6 gives the finite-dimensional Frobenius argument; Colmez, Astérisque 319, p. 159 prints the
  common logarithmic core of B_max⁺[u] and B_cris⁺[u]. With the same logarithm, φ(B_max[w]) ⊂ B_cris[w] ⊂ B_max[w] and φ
  bijective on finite-dimensional Galois periods give the same D_st.
- Berger's erratum (Astérisque 319, p. 37) corrects the normalization of N, which does not affect dimensions.

Two residuals remain:
1. The coefficient-ring inclusions φ(B_max⁺) ⊂ B_cris⁺ ⊂ B_max⁺ are only announced (Colmez 1998, §III.2, p. 24; Fontaine
   1994, p. 84, "On vérifie facilement"). The binomial and completion check is a reconstruction, not a reading, and its
   expositions are lecture notes and drafts, not textbooks.
2. Berger's Thm 0.7 rests on André's theorem (Thm 5.19), cited, not proved (p. 50); at one level, André's paper needs a
   lawful copy.

The row can be reopened if a lawful print of the inclusions and a copy of André's paper are found.
