# Citation records: Darmon–Diamond–Taylor, Proposition 2.12, in the printed volume (2026-11-29)

**Result.** Two refereed papers by other authors cite Proposition 2.12 of Darmon–Diamond–Taylor by number, and both were read in the journals' own PDFs, which the publishers make free:

- Jha, Majumdar and Shekhar, Ann. Inst. Fourier 71 (2021), p. 83: "[4, Proposition 2.12(c)]";
- Dieulefait and Soto, Rev. Mat. Iberoam. 34 (2018), p. 419: "(see [2] proposition 2.12)".

Both bibliographies give the 1997 International Press printing (pp. 2–140). Both papers use the content that the authors' 2007 revision prints as Proposition 2.12 (c), and the first also cites the clause letter. Two more refereed papers cite "[DDT, Proposition 2.12]" and "[DDT94, Prop. 2.12]", with the 1995 printing in their bibliographies. They were read only in their arXiv versions, because the journal's host refused our agent, so they are supporting records only (§4).

**Ruling (2026-11-29, by the coordinating AI agent under the maintainer's delegation): the numbering residual is closed.** The two records are independent refereed citations of the number, read in lawful versions of record and with no common authors. The 1997 printing is a printed edition of the same paper. The decision that the paper counts as published does not tie the row to the 1995 pagination, so the records meet the journal-text decision's requirement of an independent record of the printed number. The 1995 pages were not compared; that is a note, not a residual.

**The strictest count stays GLUE, on the precise-citation decision of 2026-11-29 (§7).** Clause (a) rests on Tate's Proposition 1.5 (p. 20), whose proof the paper gives only as "explained in [Si2], ch. V, for example". The p. 58 sketch's further details also cite "ch. V of [Si2]", a whole chapter of Silverman's *Advanced Topics* with no numbered result. The counts do not change: the field and its statement are unchanged, and only the ground of the strictest residual changes.

## 1. The row and its former residual

`ddtProp212a` reads Proposition 2.12 (a), p. 57, in the authors' revision of 9 September 2007 (PDF sha256 `254f6e29957f95219eff046c29478f5ee584615bee12c8aa8357f499c8cbe8b3`, the copy behind the row's reading; this check fetched the same file again). Until this ruling its strictest residual was the number. For the 1995 printing, the number was supported only by the neighbouring numbers 2.44 and 2.49, which Diamond–Flach–Guo (2004) cite (docs/research/hrank-twist-readings-1129.md, row R2).

The revision's Proposition 2.12 (pp. 57–58), for E with multiplicative reduction at p, has four clauses:

- (a) ρ_{E,ℓ}|_{G_p} ∼ (ε_ℓ ∗; 0 1) ⊗ δ, and if ℓ ≠ p then m_p(ρ_{E,ℓ}) = 1;
- (b) ρ̄_{E,ℓ}|_{G_p} ∼ (ε_ℓ Ψ; 0 1) ⊗ δ, with Ψ corresponding to the Tate period;
- (c) "If ℓ ≠ p then m_p(ρ̄_{E,ℓ}) = 0 (i.e., ρ̄_{E,ℓ} is unramified at p) if and only if ℓ | v_p(Δ_E^min) = −v_p(j_E)";
- (d) E[p] comes from a finite flat group scheme over Z_p if and only if p | v_p(Δ_E^min).

The proof of Theorem 2.15 (p. 59) refers to these clauses as "proposition 2.12 (c)" and "(d)".

## 2. Method and copies

- **Finding candidates.** OpenAlex full-text search for the phrases "Proposition 2.12" and "Prop. 2.12", among the works citing the article and, without that filter, together with "Darmon" and "Fermat's Last Theorem" or "Current Developments". Crossref supplied the bibliographic records. Semantic Scholar's API answered HTTP 429 both times and gave nothing; the zbMATH API was not queried.
- **Fetching.** Each host's robots.txt was read first. arXiv was used only through its abs and pdf pages, 15 s apart. Every fetch is logged with its URL, HTTP status and sha256 in the private evidence bank.
- **Reading.** Each citation was read on the page image, and the quotes were compared with the PDF's text layer. The cited content was compared with the revision's pp. 57–58.

| Copy | Host | Licence | SHA-256 |
| --- | --- | --- | --- |
| Jha–Majumdar–Shekhar, Ann. Inst. Fourier 71 (2021), no. 1, 53–87, the journal's PDF | aif.centre-mersenne.org (robots.txt excludes only /search, /series, /lectures) | CC BY-ND 3.0 FR (cover page) | `4e9772af9f58bb9dfb171375f082c69ac1014f1216b7c1db22b62bc62f3e6a24` |
| Dieulefait–Soto, Rev. Mat. Iberoam. 34 (2018), no. 1, 413–421, the journal's PDF | ems.press (robots.txt allows all); the article page shows no subscription notice | © European Mathematical Society, free to read on the publisher's site | `061d4205c1b08962a0b5a38a2c38129111501773de209d4db169162d2347f89e` |

Both typeset page ranges match Crossref: 71(1) 53–87, published 2021-06-07, with Crossref's link to this PDF; and 34(1) 413–421, published 2018-02-06.

## 3. The records in the journal texts

| Record | Page | Quote | Bibliography entry |
| --- | --- | --- | --- |
| S. Jha, D. Majumdar, S. Shekhar, *p^r-Selmer companion modular forms*, Ann. Inst. Fourier 71 (2021), 53–87, DOI 10.5802/aif.3392 | p. 83 (PDF p. 32); entry p. 85 | "By computing the minimal discriminant of 1246B and 1246C and using [4, Proposition 2.12(c)] we can show that ∀ ℓ ∈ S = {2, 7, 89}, cond_ℓ(ρ̄_f) = ℓ = cond_ℓ(ρ̄_g)." | "[4] H. Darmon, F. Diamond & R. Taylor, "Fermat's last theorem", in Elliptic curves, modular forms & Fermat's last theorem (Hong Kong, 1993), International Press, 1997, p. 2-140." (Crossref lists the same reference) |
| L. Dieulefait, E. Soto, *On congruences between normalized eigenforms with different sign at a Steinberg prime*, Rev. Mat. Iberoam. 34 (2018), 413–421, DOI 10.4171/rmi/990 | p. 419 (PDF p. 7); entry p. 420 | "On the other hand, it is well known (see [2] proposition 2.12) that for a prime p ≠ ℓ dividing once the conductor of an elliptic curve E, ρ̄_{E,ℓ} is unramified at p if and only if ℓ \| v_p(Δ)." | "[2] Darmon, H., Diamond, F. and Taylor, R.: Fermat's last theorem. Elliptic curves, modular forms and Fermat's last theorem. Int. Press, Cambridge, MA, 1997." |

**What is cited.** Both papers cite clause (c) of the revision.

- Jha–Majumdar–Shekhar work with p = 5 and the elliptic curves 1246B and 1246C. At ℓ = 2, 7, 89 they read the conductor of the mod-5 representations off the minimal discriminants. That is clause (c) (unramified exactly when 5 divides v_ℓ(Δ^min)), together with the bound m_ℓ ≤ 1 from (a) and (b).
- Dieulefait–Soto state clause (c) for a prime that divides the conductor once, which means multiplicative reduction.

So the printed number 2.12 agrees with the revision, and so does the letter (c) in the first record. The two records share no author with each other or with Darmon, Diamond or Taylor.

## 4. Supporting records, read only in arXiv versions

Both papers cite the 1995 printing. Crossref's reference lists for both journal versions give the article as Current Developments in Mathematics, 1995. The journal's host (sciencedirect.com) answered our agent's robots.txt request with HTTP 403, so it was not used, and the journal pages were not read. These records support the closure and carry no weight in it.

| Record | arXiv copy (sha256) | Page | Quote | Entry |
| --- | --- | --- | --- | --- |
| S. Ahmed, C. Aribam, S. Shekhar, *Root numbers and parity of local Iwasawa invariants*, J. Number Theory 177 (2017), 285–306 | arXiv:1608.08078v2, 2 Feb 2017, with the journal reference on its abs page (`505aae422911f788…`) | p. 4 | "Then from [DDT, Proposition 2.12], we have ρ_{E,p}\|_{G_v} ∼ (ω_p ∗; 0 1) ⊗ δ", followed by the mod-p form with ψ corresponding to the Tate period (clauses (a) and (b)) | p. 16: "Current Developments in Mathematics 1 (1995), 1-157" |
| S. Jha, T. Mandal, S. Shekhar, *Multiplicities in Selmer groups and root numbers of Artin twists*, J. Number Theory 238 (2022), 147–182 | arXiv:2007.12996v2, 23 Nov 2020 (`558ade21dfca6c36…`) | pp. 8, 9 | "By [DDT94, Prop. 2.12] ρ_{E,v} ∼ (ω_v ∗; 0 1), if E splits at v and ρ_{E,v} ∼ (ω_v ∗; 0 1) ⊗ κ_v, if E is non-split at v" (the shape of clauses (a) and (b)); p. 9 cites "[DDT94, Proposition 2.12]" for the inertia form | p. 28: "In Current developments in mathematics, 1995 (Cambridge, MA), pages 1-154" |

## 5. Candidates not used

- Ray and V, *Selmer companion symmetric square representations of modular forms*, Ramanujan J. 68 (2025), no. 2, article 61 (CC BY-NC-ND). The full-text index shows "Prop. 2.12" together with "Current Developments". The publisher's host disallows our agent, and no other copy is known, so the paper was not read.
- Billerey, *Introduction to the modular method*, Contemp. Math. 849 (2026). The index shows "[DDT97, Proposition 2.12]". The publisher's site is not used, and the open-archive copy's host disallows our agent, so the paper was not read.
- Dieulefait and Soto, *Raising the level at your favorite prime*, Rend. Lincei Mat. Appl. 31 (2020), 103–119. arXiv:1805.10937 (`e54ea07b82b1102c…`), p. 12, cites "(cf. Proposition 2.12 in [7])" and "Proposition 8.2 of [10] and Proposition 2.12 of [7]", with [7] the 1997 reprint. The journal text needs a subscription. arXiv:1505.07883, the preprint of the Rev. Mat. Iberoam. paper, has the same sentence as the journal text.
- Further index hits were not checked, so their "Proposition 2.12" may be their own: Paškūnas, Algebra Number Theory 10 (2016); Kohen and Pacetti, C. R. Math. 356 (2018); Yoshikawa, J. Number Theory 278 (2025); Whitmore, Adv. Math. 493 (2026); and the preprints arXiv:1909.07835 and arXiv:2608.29470.

## 6. What is not shown

- No lawful copy of the 1995 pages was found: the publisher's site disallows our agent. Neither the 1995 nor the 1997 printed pages were compared, and neither record gives the reprint's page for Proposition 2.12. This is recorded as a note, not a residual (ruling of 2026-11-29).
- The two records in journal texts cite the 1997 printing. The two records that cite the 1995 printing were read only in arXiv versions.
- One AI reader made this check, and no person checked it. It is a record of locators and citations, not a reading of the statement; the row's three-lens reading (row R2) is unchanged.

## 7. The proof sketch's citations (p. 58) and Proposition 1.5 (p. 20)

The ruling asked whether the sketch's references are precise in the sense of the precise-citation decision of 2026-11-29: a numbered result, or a section or page, and not whole chapters. Both pages were read on the page images of the revision.

**The sketch, p. 58:**

> Sketch of proof: By Tate's proposition 1.5 of section 1.1, we have E(Q̄_p) ≅ (Q̄_p^×/q^ℤ)(δ) as G_p-modules. (The (δ) indicates that G_p acts on (Q̄_p^×/q^ℤ)(δ) by σ : x ↦ σ(x)^{δ(σ)}.) The proposition follows directly from this, together with [Edi], prop. 8.2. for the last part. (For further details, see ch. VII, prop. 5.1 of [Si1], ch. IV, thm. 10.2. and ch. V of [Si2], and sec. 2.9 of [Se7].)

**Proposition 1.5, p. 20.** Tate's uniformization, Φ : Q̄_p^×/q^ℤ → E(Q̄_p) with σ(Φ(x)) = Φ(σx^{δ(σ)}). It is followed by:

> The proof of this proposition is explained in [Si2], ch. V, for example.

Here [Si2] is Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151 (1994), and [Edi] is Edixhoven, Invent. Math. 109 (1992).

| Reference in the sketch | What it covers | Precise? |
| --- | --- | --- |
| Tate's proposition 1.5 of section 1.1 | the uniformization, from which "the proposition follows directly" (clauses (a)–(c)) | a numbered result of the paper itself, but its own proof is only "explained in [Si2], ch. V, for example": a whole chapter, no numbered result |
| [Edi], prop. 8.2 | "the last part", clause (d) | yes, a numbered result (not used by the row) |
| ch. VII, prop. 5.1 of [Si1] | further details | yes |
| ch. IV, thm. 10.2 of [Si2] | further details | yes |
| ch. V of [Si2] | further details | no: a whole chapter |
| sec. 2.9 of [Se7] | further details | yes, a section |

So clause (a), the row's clause, rests on Proposition 1.5, whose proof is cited only as a whole chapter of a book, and the sketch itself also points to that chapter. Under the precise-citation decision this does not meet the proof condition of the strictest count. The row therefore stays GLUE in the strictest count on this ground, as the ruling anticipated. The step "follows directly from this" is also a standard step the sketch leaves implicit. What would clear the residual (for example a precise printed source for Tate's theorem read in a lawful copy, or a Lean proof) is for a later ruling.

**Scout note (2026-11-29).** Printed proofs of Tate's Proposition 1.5 (Tate's uniformization as DDT state it, E(Q̄_p) ≅ (Q̄_p^×/q^ℤ)(δ) as G_p-modules) were sought in lawful copies (2026-11-29). Serre, Invent. Math. 15 (1972), n° 1.12, p. 276 (with footnote 3), and Raynaud, Actes ICM 1970, t. 1, 473–477, state it and cite Roquette, Ogg (Amer. J. Math. 89 (1967), §II) and Serre's *Abelian l-adic representations* (pp. IV-29–37); Mumford, Compositio Math. 24 (1972), does not prove the genus-one case. Roquette, *Analytic theory of elliptic functions over local fields*, Hamburger Math. Einzelschriften N.F. 1 (1970), read in the author-hosted copy, proves the split case including G_{Q_p}-equivariance (V, p. 19, with Remarks 2–3, pp. 22–23; VII, p. 31; VIIIa, p. 33; A1, Remark 3, pp. 77–78); the non-split case (the δ-twisted action and its descent, and the criterion relating the Hasse invariant to split or non-split reduction, which Serre cites only to Ogg) is not proved in any lawful copy found. The strictest residual (the citation of Proposition 1.5 to [Si2], ch. V) is unchanged.

## 8. Split case: Roquette 1970 and the Lean bridge (2026-11-29)

**The only consumer.** At main ef9db7fa, the only consumer of `DDTProp212a` in `frozenTarget`'s closure is `localMult_holds` (HRankV1/LocalMult.lean), together with `LocalMult.clauseB_hyps_inhabited` in the same file. Both apply the row only at δ = 1, for split multiplicative reduction, and the skeleton applies it at p = 3. This was checked by an environment query on the Skeleton/LocalMult closure. Above that closure it was read from the source: HRankV1/Assembly.lean, CasselsIV/RowsFold.lean and Main.lean each pass the row on once.

**Roquette 1970.** P. Roquette, *Analytic theory of elliptic functions over local fields*, Hamburger Math. Einzelschriften N.F. 1, Vandenhoeck & Ruprecht, Göttingen 1970, read in the author's copy (sha256 `432ccb4af025b52fa05ea423b368d3b4be7629537e9fcae0b4be5a70c08e4f2f`). The imprint, p. 2, reads "Hamburger Mathematische Einzelschriften / Neue Folge · Heft 1" and "© Vandenhoeck & Ruprecht in Göttingen 1970". No ISBN is printed; as a volume of an edited series it counts under the Books line. Book page p is PDF page ⌊p/2⌋ + 1.

- The setting (p. 5) is any complete non-archimedean valued field K.
- V (p. 19), with Remarks 2–3 (pp. 22–23): C⁰ ≅ K̄^×/q as G-modules, for infinite algebraic extensions too.
- VII (p. 31): for every j with |j| > 1 there is exactly one q with 0 < |q| < 1 and j = j(q).
- VIII (p. 32): the Hasse invariant γ(q) of F_K(q) is trivial.
- VIIIa (p. 33): F ≅ F_K(q) over K if and only if (i) F has a prime divisor of degree 1, (ii) |j| > 1 and (iii) the Hasse invariant γ of F is trivial.
- (13) (p. 71), for char K ≠ 2, 3 and j ≠ 0, 12³: γ ≡ −½ g₂/g₃ mod K^{×2}; with 12g₂ = c₄ and 216g₃ = c₆ this is −9c₄/c₆ ≡ −c₄/c₆; (44) (p. 76) confirms it.
- No reduction type appears in these statements.

**Steps by status.** The split case of clause (a), with δ = 1:

| Step | Content | Status |
| --- | --- | --- |
| T0 | DDT's "split" (the tangent slopes at the node are defined over F_p, p. 20) is Mathlib's `HasSplitMultiplicativeReduction` | reading step (ii) of row R2, unchanged |
| T1 | multiplicative reduction gives j non-integral, \|j\|_p > 1 (Roquette's condition (ii)) | the Lean theorem B1 below, p odd (its conjunct 1 < ‖j‖); DDT, p. 20, states it without proof |
| T2 | split multiplicative reduction gives γ ≡ −c₄/c₆ a square in Q_p^× (Roquette's condition (iii)) | not proved in a lawful copy (Serre, Invent. Math. 15 (1972), p. 276 with fn. 3, states it and cites Ogg); the Lean theorem B1 below, p odd |
| T3 | E ≅ F_K(q) over K = Q_p, with q unique and 0 < \|q\| < 1 | printed in Roquette: VIIIa, p. 33, with VII, p. 31, VIII, p. 32, (13), p. 71, and (44), p. 76 |
| T4 | Roquette's period q is DDT's Tate period (1.1.3) | reading step: both are the unique q with j = j(q) and \|q\| < 1 (Roquette, VII, p. 31; DDT, p. 19) |
| T5 | C⁰_{K̄}(q) ≅ K̄^×/q^ℤ as G_K-modules | printed in Roquette: V, p. 19, with Remarks 2–3, pp. 22–23 |
| T6 | E(K̄) ≅ C⁰_{K̄}(E), G-equivariantly, by P ↦ [P − O], for the chord-and-tangent law | F2 below: not printed in Roquette, whose p. 19 only remarks that C⁰_K(q) can be regarded as the group of K-rational points of the Jacobian of F_K(q) |
| T7 | Proposition 1.5, split case: Φ : Q̄_p^×/q^ℤ ≅ E(Q̄_p) with σΦ(x) = Φ(σx) | T1–T6 together: printed in Roquette, given T1 and B1, up to F2 |
| T8 | restriction to ℓⁿ-torsion and to the Tate module, T_ℓE ≅ T_ℓ(Q̄_p^×/q^ℤ), with E(Q̄)[ℓⁿ] = E(Q̄_p)[ℓⁿ] through the decomposition map | the sketch's "follows directly"; the decomposition step is reading step (iv) of row R2 |
| T9 | the exact sequence 0 → μ_{ℓⁿ} → (Q̄_p^×/q^ℤ)[ℓⁿ] → ℤ/ℓⁿ → 0, G-equivariant since q ∈ Q_p, and in the limit 0 → ℤ_ℓ(1) → T_ℓ → ℤ_ℓ → 0 | stated without proof (see below) |
| T10 | an adapted basis gives ρ_{E,ℓ}\|G_p ∼ (ε_ℓ ∗; 0 1) | linear algebra; not printed |
| T11 | for ℓ ≠ p, codim V^{I_p} = 1: ε_ℓ is trivial on I_p and ∗ is not, since v_p(q) > 0 makes Q_p^{ur}(q^{1/ℓⁿ}) ramified for large n | stated without proof (see below) |
| T12 | ∫₀^∞ codim V^{I_p^u} du = 0: for u > 0, I_p^u lies in the wild inertia group, a pro-p group, whose image in the unipotent group {(1 ∗; 0 1)} ≅ ℤ_ℓ is trivial | stated without proof (see below) |
| T13 | δ = 1, so ⊗ δ is trivial | printed in DDT, p. 57 |

T1 and T2 are both the Lean theorem B1, `ZInQ.HRankTwist.SplitTate.isSquare_neg_c₄_div_c₆_and_one_lt_norm_j_of_hasSplitMultiplicativeReduction` (HRankTwist/SplitTateHypotheses.lean; p odd; #340, landed in e9d79577): for a Weierstrass curve over Q_p with split multiplicative reduction, its conclusion is `IsSquare (-W.c₄ / W.c₆) ∧ 1 < ‖W.j‖`. DDT p. 20 states T1 ("If E has multiplicative reduction, then j ∈ Q_p is non-integral") without proof or citation. Hence Proposition 1.5's split case, T7, is printed in Roquette, up to F2. (Corrected on 2026-11-30: B1 proves T1 as well as T2; the T1 row above, residual 2 below and the §9 note were changed to match.)

**Three-lens reading (2026-11-29).** Three independent AI lenses, on three model families, read the split case of clause (a) against the authors' 2007 revision (sha256 `254f6e29957f9521…`) and Roquette:

- fidelity: MATCHES AFTER STATED READING STEPS;
- skeptic: MATCHES AFTER STATED READING STEPS, with T11 MAJOR at the strictest reading (inertia moves a q-root, so codim V^{I_p} = 1);
- red team: CONSEQUENCE, 0 blocking. F1: the proof on p. 58 is labelled a sketch. F2: the G-equivariant group isomorphism E(Q̄_p) ≅ C⁰ for the chord-and-tangent law is not printed in Roquette. F3: the global-to-local identifications are reading step (iv).

No counterexample was found. The orientation and ε were checked, and ε⁻¹ and the transpose are not conjugate. A computer check of B1 at p = 3, mod 27, found 0 counterexamples among 1,594,323 split tuples.

**Print search for T8–T12.** No lawful print proves them. They are printed with proof only in Serre, *Abelian l-adic representations and elliptic curves* (1968), Appendix A.1 to Ch. IV, pp. IV-29–37, of which no lawful copy was found. These state them only:

- Katz–Mazur, *Arithmetic Moduli of Elliptic Curves*, Ann. of Math. Studies 108 (1985), §8.8, T.3 and T.4, pp. 258–259, over ℤ((q)): "One knows ([Roq], [De-Ra], [K-2])" (sha256 `2210407d59475f8c…`);
- Serre, Invent. Math. 15 (1972): p. 276 (§1.12) and p. 296 (Lemme 2, case v₃)) take the exact sequence from *Abelian l-adic representations*, p. IV-31; Proposition 13 (pp. 276–277) and the criterion on p. 277 ("il est facile", cf. p. IV-37) concern the mod p representation (sha256 `cfa08081727dfdeb…`);
- Serre, Sém. Delange–Pisot–Poitou 11 (1969/70), exp. 19: (8), p. 19-05, and §2.4 b), p. 19-09, "ε = 1, δ = 0, f = 1" (sha256 `7ed71db99ff8cf5e…`);
- Tate, Invent. Math. 23 (1974), p. 191 (sha256 `982250c8b3e2b5d6…`).

**Prepared, not folded.** A narrowing of the row to the split case: a row at δ = 1 for p odd, with an adapter from `DDTProp212a`, drafted and compiled outside the repository. It would not change the strictest rating while T8–T12 and F2 stand.

**Parked.** A Lean closure of T8–T12 and F2, about 2–4k lines: the G-module Q̄_p^×/q^ℤ and its Kummer sequence, the ramification of Q_p^{ur}(q^{1/ℓⁿ}), pro-p wild inertia against the unipotent ℤ_ℓ, and Abel–Jacobi over Q̄_p.

**Note.** The docstring of `DDTProp212a` (HRankTwist/LocalPrints.lean, l. 94) cites p. 50 for I_p^u, which DDT define on p. 51.

**Residuals.** The ratings are unchanged: strict LEAF, strictest GLUE. The strictest residuals are now:

1. the non-split case: Proposition 1.5 rests only on "[Si2], ch. V" (§7), and the only consumer does not use this case;
2. the split case: Proposition 1.5 is printed in Roquette, given B1 (p odd), which proves T1 and T2, up to F2;
3. both cases: T8–T12 appear only in the p. 58 sketch and are printed with proof only in Serre's *Abelian l-adic representations*, App. A.1 to Ch. IV, of which no lawful copy was found.
4. p = 2 (added 2026-11-30): B1 and the split-case closure cover odd p only. At p = 2 the split case rests on two statements printed without proof: T1 (DDT, p. 20) and T2 (Serre, Invent. Math. 15 (1972), p. 276 with fn. 3, which cites Ogg).

For the split case, the citation of Proposition 1.5 to [Si2], ch. V is replaced by Roquette's printed proof, given B1.

## 9. Rating

| Field | Strict | Strictest | Note |
| --- | --- | --- | --- |
| `ddtProp212a` | LEAF | GLUE | the numbering residual is closed by two independent refereed citations of the 1997 printing (§3); strictest residuals (§8): (1) the non-split case, where Tate's Proposition 1.5 is proved only by reference to a whole chapter, [Si2] ch. V (§7); (2) the split case, where Proposition 1.5 is printed in Roquette (1970), given the Lean theorem B1 (p odd), which proves T1 and T2, up to F2; (3) both cases: T8–T12, printed with proof only in Serre's *Abelian l-adic representations*, App. A.1 to Ch. IV (no lawful copy); (4) p = 2, where the split case rests on T1 and T2 printed without proof, B1 covering odd p only (added 2026-11-30); the 1995 pages were not compared (a note) |

The counts do not change.
