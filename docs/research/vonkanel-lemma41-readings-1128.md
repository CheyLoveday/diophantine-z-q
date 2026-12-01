# Adversarial AI reading: von Känel, Lemma 4.1 (Forum Math. Sigma 9 (2021) e39) (2026-11-28)

**Result.** The row `VonKanelJ1.vonKanelLemma41Print` states all three bounds of Lemma 4.1 of von Känel, *The effective Shafarevich conjecture for abelian varieties of GL₂-type*, Forum Math. Sigma 9 (2021), e39, as printed. It uses the stable Faltings height h_F of the paper's §2.1. Three independent lenses read it:

- fidelity: DIRECT INSTANCE;
- skeptic: MATCHES AFTER STATED WEAKENINGS;
- red team: MATCHES AFTER STATED WEAKENINGS.

No reader found a clause stronger than the print or a missing hypothesis.

**Rating** (2026-11-28, the coordinating AI agent under the maintainer's delegation): strict LEAF, strictest GLUE. The strictest residual: the proof cites Javanpeykar's Theorem 1.1.1 without checking its h_F normalization against §2.1, and the J₀ step cites [38, (5.1)] with the arithmetic implicit.

No person has read these pages. Under the maintainer's ruling of 2026-11-26 (STATEMENT-CHECKS.md, "Adversarial AI readings"), an adversarial AI reading stands in for the human reading, and the evidence stays AI-READ.

## 1. Method, copy and row

There were three independent AI readings on three model families (Claude, GPT, Gemini). Each read page images of the PDF and the Lean files, without the pull request's description or any other report on the row.
- The fidelity lens mapped the row clause by clause.
- The skeptic tried to break the match.
- The red team read the source cold before any Lean.

The skeptic's first pass had only the kernel `#print` of the row's own definitions. It answered "does not match as supplied" because it could not see how the tree's model height ties a presentation to the Néron lattice and metric. It was run again with the tree's source files for the height and the modular curves (`HDecomp/Faltings/Height.lean`, `Models.lean`, `HodgeData.lean`, `HDecomp/ModCurves/Defs.lean`), and its verdict below is from that second run.

| Item | Copy | SHA-256 |
| --- | --- | --- |
| von Känel, FMS 9 (2021) e39, 29 pp., DOI 10.1017/fms.2021.29 | the publisher's version of record, CC BY 4.0 (fetched against the host's robots rule; no longer cited, see §7) | `5749ce3a371c571655b44174e2a0d65c2e53dc179f518f0e52d585ff73da46f9` |
| the row, `ZInQKernel/Contrib/OneProof/VonKanelJ1/Print.lean` at `dbe19b27` | | `f843a4bbd1defe1c44ee0a08266c07c2e16d42f77bf007f2e163df93df402821` |

Pages read: pp. 4–6, 8–9, 11 and 13.

## 2. Verdicts

| Lens | Verdict |
| --- | --- |
| Fidelity (Claude) | DIRECT INSTANCE |
| Skeptic (GPT), with the tree's height and curve definitions | MATCHES AFTER STATED WEAKENINGS; nothing stronger than the print |
| Red team (Gemini) | MATCHES AFTER STATED WEAKENINGS; nothing stronger than the print |

## 3. The print and the clauses

**Lemma 4.1, p. 8:**

> If N ≥ 1 is an integer, then h_F(J₀(N)) ≤ 7 · 10⁷(N log N)⁶, h_F(J₁(N)) ≤ 17 · 10³N¹², h_F(J(N)) ≤ 17 · 10³N¹⁸.

**Bounds: MATCH, all three lenses.** The constants, the exponents, the sixth power of N log N, ≤, the range N ≥ 1, and the natural logarithm ("By log we mean the principal value of the natural logarithm", p. 4) all match. At N = 1 the first bound is 0.

**The height: MATCH.** §2.1, p. 5, defines the relative height through the Néron model over a number field, with ω = e*Ω^g and the metric ‖α_σ‖²_σ = (i/2)^g ∫ α_σ ∧ ᾱ_σ. It sums over all embeddings and divides by [K : Q]. The stable height is the value over a field where A has semistable reduction, and h_F(0) = 0.

The row's `IsStableFaltingsHeight` asks for a Néron model with semistable reduction at every maximal ideal (the semi-abelian identity component of each geometric fibre) and takes its model height. From the tree's definitions, the skeptic found:
- the lattice is fixed to Γ(e*Ω^g) (`lattice_eq`);
- the coefficient and the period lattice come from an analytic uniformization (`arch`), so the norm is the paper's (i/2)^g norm, with no shift;
- the degree is summed over all embeddings and divided by [L : Q];
- in dimension 0 the height is exactly 0 by direct evaluation.

Presentation-independence of the model height uses the tree's `AnalyticUniformizationUnique`, a statement shared by every row over this height.

**The curves: MATCH, or DIRECT INSTANCE.** §4, p. 8, takes "a smooth, projective and connected model X(Γ) over Q̄" and J(Γ) = Pic⁰(X(Γ)), and notes that "h_F(Pic⁰(X)) is well defined, because the height h_F is stable". The paper itself treats J₁(N) and X₁(N) as defined over Q (pp. 11 and 13).

The row takes J₀(N) and J₁(N) as Jacobians over Q, with the Albanese property at a rational point, of models over Q of X₀(N) and X₁(N). It takes J(N) as such a Jacobian over a number field K of a model of X(N). Each model is characterized by its function field:
- **X₀(N):** Q(j) with the coefficients of the kernel polynomial of ⟨P⟩, the fixed field of the Borel subgroup;
- **X₁(N):** Q(j)(x(P)), the stabilizer of ±P;
- **X(N):** Q(j)(x(E_j[N])), whose field of constants is Q(ζ_N).

`IsCurve` includes geometric connectedness, so in the J(N) clause K is a copy of Q(ζ_N); a conjugate model has the same stable height. At N = 1 all three function fields are Q(j).

**Stated weakenings (skeptic and red team):**
- the models over Q and K, with the Albanese property, in place of Pic⁰ over Q̄;
- the function-field characterizations;
- the bounds are asserted for every supplied model and every real height witnessed by a semistable Néron model.

These restrict when the row applies. They do not strengthen its conclusion.

## 4. The proof in the paper

All three lenses found the proof (pp. 8–9) to be an argument with precise citations:
- (4.2), h_F(J(Γ)) ≤ 13 · 10⁶ d_Γ⁵ g_Γ, from Javanpeykar [31, Theorem 1.1.1], together with deg_B(X(Γ)) ≤ d_Γ, which is argued in the text;
- the reduction to N ≥ 11 (J₁) and N ≥ 3 (J₀, J), by the genus formulas of Diamond–Shurman [16, p. 108];
- for J₀, [38, (5.1)] and ∏_{p|N}(1 + 1/p) ≤ 1 + log N, with the arithmetic not shown;
- for J₁ and J, the index and cusp formulas of [16, §3.9, pp. 106–107], with the arithmetic printed.

The paper does not check that the height in Javanpeykar's theorem has its own normalization. Its one printed conversion (p. 5) concerns Bost's bound. This was half of the strictest residual; §6 records that the two normalizations are identical.

## 5. Relation to the replaced row

The print derives Lemma 4.1 from Javanpeykar's Theorem 1.1.1 (Algebra Number Theory 8 (2014), p. 90), which is the replaced row (`javanpeykarThm111An`), together with Diamond–Shurman §3.9's index and genus formulas, through (4.2) on p. 8 and the proof on p. 9. Mathematically, the replaced row therefore implies the new one, so the reroute does not strengthen the hypotheses. That implication is not proved in Lean.

The new row covers only the three modular families and does not imply the replaced row. The two are incomparable, so this is a reroute at the same count.

## 6. Addendum (2026-11-29): the normalization of the cited bound

**Result: identical, from all three lenses.** The bound that von Känel cites for (4.2) is Javanpeykar's Theorem 1.1.1 (Algebra Number Theory 8 (2014), p. 90), and he applies it to Jacobians. Javanpeykar's h_Fal(X), read as the stable Faltings height of Jac X through his identification on p. 98, is von Känel's h_F of §2.1, with no shift. Three independent lenses on three model families (Claude, GPT, Gemini) read the following page images:
- Javanpeykar, the publisher's version of record (sha256 `ec890fb41c58dee038ee2e06b530954f3aab85035238cd54a4c0ef081fcb8ea0`);
- Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127 (1985), Exp. I, numdam (sha256 `09d594b5eade8b87cbf5c4c21b04c9932e93aecc3d0aec5a297dbf4f6e9e954f`);
- von Känel's version of record.

All three answered IDENTICAL; none found a printed shift.

| Lens | Verdict |
| --- | --- |
| Fidelity (Claude) | IDENTICAL; no shift |
| Skeptic (GPT) | IDENTICAL as positive Hermitian norms |
| Red team (Gemini) | IDENTICAL |

**The prints.**
- **Javanpeykar, §2.1, p. 93.** H⁰(X, Ω¹_X) carries the inner product "(ω, η) ↦ (i/2) ∫_X ω ∧ η̄".
- **Javanpeykar, p. 94.** "We normalise this metric so that the metric on λ(Ω¹_X) = det H⁰(X, Ω¹_X) is induced by the hermitian inner product". So ‖ω₁∧…∧ω_g‖² is the Gram determinant det((i/2)∫ω_j∧ω̄_k).
- **Javanpeykar, §2.3, pp. 97–98.** For K with "a semistable minimal regular model", h_Fal(X) = deg det p_*ω / [K : Q], with the Arakelov degree summed over all embeddings. It "coincides with the stable Faltings height of the Jacobian", citing Szpiro, Exp. I, Lemme 3.2.1.
- **Szpiro, Lemme 3.2.1, p. 26.** |det(∫_C ω_i ∧ ω̄_j)| = |∫_J ω₁∧…∧ω_g∧ω̄₁∧…∧ω̄_g|, with no constant; the proof is on p. 27. Multiplying by 2^{−g} gives Javanpeykar's norm (1/2)^g |∫_J α∧ᾱ|, which is von Känel's ‖α_σ‖² = (i/2)^g ∫ α∧ᾱ (p. 5).

**A printed confirmation.** Both papers print the same offset to the same third height:
- Javanpeykar, p. 101 (Lemma 2.4.4): "the Faltings height h(X) utilised by Bost, Gaudron and Rémond is bigger than hFal(X) due to a difference in normalisation. In fact, we have h(X) = hFal(X) + g log(√π)";
- von Känel, p. 5: "h_F(A) = h_B(A) − (g/2) log π", against the same Gaudron–Rémond height.

The lower bound −g log(2π) in Javanpeykar's Theorem 1.1.1 is a weaker constant; p. 101 prints the sharper −log(√2 π) g. Von Känel uses only the upper bound.

**Notes, none introducing a constant.**
1. **Szpiro's own height.** Szpiro's stable modular height uses |α|² = |∫ α∧ᾱ| (p. 25), so it equals h_F − (g/2) log 2. That shift is derived, not printed, and does not apply: Javanpeykar uses Szpiro only for the integral identity.
2. **Finite places.** The identification at the finite places, det p_*ω ≅ e*Ω^g of the identity component of the Néron model of the Jacobian, is asserted on p. 98 (Raynaud, relative duality). The cited archimedean lemma does not prove it.
3. **Sign.** Read literally, (i/2)^g ∫ α∧ᾱ carries a sign (−1)^{g(g−1)/2}. Both papers mean the positive norm.

**Effect on the rating.** The normalization half of the strictest residual (§4) is cleared (ruling 2026-11-29, by the coordinating AI agent under the maintainer's delegation); notes 2 and 3 are recorded as non-blocking. The other half, that the J₀ step cites [38, (5.1)] with the arithmetic implicit, stands until it is closed.

## 7. Addendum (2026-11-29): custody of the copy

**The copy read above is no longer cited.** The version of record read in §1 and §6 (sha256 `5749ce3a371c571655b44174e2a0d65c2e53dc179f518f0e52d585ff73da46f9`) was fetched on 2026-11-28 from cambridge.org through the Crossref link, without reading robots.txt first. cambridge.org's robots rule bars our agent, so the fetch was a slip, and that copy is withdrawn. The article is licensed CC BY 4.0, so the licence permits using its text; only the fetch broke the access rule.

**No lawful host of the version of record was found.** A custody search on 2026-11-29, which read robots.txt first on every host and never contacted cambridge.org, recorded each URL, HTTP status and robots.txt line in a ledger:
- the author's page (rafaelvonkanel.github.io) links only to the publisher;
- YMSC MathSciDoc has no record;
- OpenAlex lists the publisher and DOAJ only (no repository full text);
- CORE has a metadata record without full text; Europe PMC has none; Semantic Scholar gives the publisher URL only;
- stopped by robots.txt or by the host: BASE (robots.txt disallows our agent), zenodo (403), HAL (proxy 503), OpenAIRE (503), ScienceDirect (403, for the author's 2024 paper).

**The only lawful text is arXiv 1310.7263v2** (23 March 2014, 75 pp., no journal reference, sha256 `2e6e88830180df251caee30a1838a292601c18fa4b912d092a4bee281c85dc93`), read through arxiv.org/abs and /pdf with the 15-second crawl delay. It precedes acceptance (the article was published on 19 May 2021). Compared with every quotation in the readings:
- **matches:** the statement of Lemma 4.1, which is Lemma 5.2 there (p. 30), word for word; (4.1) = (5.10) and (4.2) = (5.11) (pp. 29–30); Javanpeykar's inequality, the model X(Γ) over Q̄, J(Γ) = Pic⁰(X(Γ)), the ramification sentence and "the stable Faltings height defined in Section 2" (pp. 29–30); the logarithm convention (p. 9); §2.1, with the metric (i/2)^g ∫ α∧ᾱ, the independence of L′, h_F(0) = 0, (2.2) and the shift h_F = h_B − (g/2) log π (pp. 10–11);
- **wording differs:** "well-defined, since"; "semi-stable"; "We denote by 𝒜 the Néron model"; arXiv prints log|ω/αω| where the readings quote log|ω/αO_K|;
- **absent:** the definition J₀(N) = J(Γ₀(N)) (arXiv defines J₀(N) in its §5.2), and the p. 9 proof details: the reduction by [16, p. 108], the sentence "On combining (4.2) with [38, (5.1)] and ∏_{p|N}(1 + 1/p) ≤ 1 + log N", and the [16, §3.9] formulas.

No independent record names "Lemma 4.1": arXiv 2109.07917 and arXiv 2411.17930 cite the article without lemma numbers.

**Effect on the rating** (ruling 2026-11-29, by the coordinating AI agent under the maintainer's delegation). The strict LEAF stands, on the text of the version of record, which its licence permits us to use. Under the strictest reading the row is GLUE again: neither the numbering nor the published text is confirmed from a lawful copy (R1), so the strictest LEAF recorded after §6 and #284 is reverted. §6's normalization comparison also holds against arXiv v2's §2.1, and #284 still checks the J₀ arithmetic from (4.1), (4.2) and the Diamond–Shurman formulas; the p. 9 sentence that #284 closes is attested only in the version of record.

**Second custody search (2026-11-29, 16:53-17:00 UTC).** robots.txt was read first on every host and no request went to
cambridge.org (link and pdf_url entries pointing there were not followed). Crossref records the licence CC BY 4.0 from
2021-05-19. Unpaywall lists one open-access location, the publisher's; OpenAlex the publisher's and a DOAJ metadata
record (no repository full text); OpenAIRE four instances, all the DOI or the publisher; DOAJ's full-text link goes to
the publisher; zbMATH (Zbl 1473.11128) gives the DOI only; MPG.PuRe has no record. arXiv 1310.7263 has only v1 (27
October 2013) and v2 (23 March 2014), and none of the author's arXiv preprints is a later version of the article; the
author's site repository carries only template files. Not reachable from our network that day, so not searched: HAL and
fatcat (proxy errors), Zenodo (HTTP 403, a network block) and Internet Archive Scholar (a rate-limit page in place of
robots.txt); the ETH Research Collection's robots.txt bars its search interface. No lawful copy of the version of record
was found, and the residual stands.

**Author-text reading (2026-11-30).** Copy read: arXiv 1310.7263v2 (sha256 2e6e8883…), Lemma 5.2, p. 30, and its proof; the author's page and the deposited reference list of TLMS 1 (2014) 85–115 (whose version of record, CC BY, sat behind a bot challenge on Wiley's and Oxford's hosts and was not read) place §5 in the GL₂-type paper, so Lemma 5.2 is the earlier text of FMS Lemma 4.1. Three lenses on three model families. Fidelity: FAITHFUL WITH CAVEATS (MINOR); bounds, constants, range N ≥ 1 and log exact; the tree's height is an infimum over metrizations, so the print implies the row; reading steps for the models (fixed fields of X₀, X₁, X(N)), the stability of h_F and the dimension-0 case. Skeptic: COMPLETE WITH MINOR CAVEATS; the proof's index, cusp and genus formulas, cited only as "[Shi71] or [DS05]", were read in Stein, AMS GSM 79 (author-hosted; pp. 92–96, 127, 198); (5.10) by Riemann–Hurwitz and the Belyi degree are routine (Javanpeykar, ANT 8 (2014), Remark 1.5.2, pp. 92–93); the bound is Javanpeykar Thm 1.1.1 (p. 90, the journal's version of record); the integral normalization chain is Szpiro, Astérisque 127, Lemme 3.2.1 (pp. 26–27), with Deligne–Mumford, Publ. IHÉS 36, Thm (2.5), p. 89 and Raynaud, Publ. IHÉS 38, (8.1.4), (8.2.1), pp. 65–67; the constants check (J₀: at most 69,333,333⅓; J₁, J(N): about 16,927 with at least two cusps; N = 1, 2 of genus 0). Red team: FAITHFUL WITH CAVEATS (MAJOR): `fieldX N`, the field generated over ℚ(j) by the x-coordinates of E_j[N], is asserted to be the function field of X(N); this is classical (the fixed field of ±1, which acts trivially on the upper half-plane) but is not printed in the sources read, so it is a consequence step. The rating stays GLUE under the strictest reading. Residuals: (1) the identification of `fieldX N`, and by the same standard the function-field characterizations behind `IsX0Model` and `IsX1Model`, with the modular curves' function fields, until a lawful print or Lean proves it; (2) the load-bearing citations inside the proofs of Javanpeykar Thm 1.1.1, Deligne–Mumford (2.5) and Raynaud (8.1.4), (8.2.1) as used. Docstring items for a later comment-only edition: the FMS locators (Lemma 4.1, p. 8; §2.1, p. 5; §4, p. 8) correspond to arXiv p. 30, pp. 10–11 and §5.3, pp. 29–30; the arXiv defines J₀(N) as Pic⁰(X₀(N)) over ℚ; the recorded "version of record" SHA-256 5749ce3a… is the withdrawn fetch. A second round of three lenses on three model families (2026-11-30) rates the proof in v2 an outline at the explicit constants (J₁ and J(N): 3 of 3 lenses; J₀: 2 of 3): it prints neither the index, cusp and genus formulas nor the arithmetic to the constants ("standard formulas … imply … as claimed"); under the stricter reading this stands over the first round's "complete with minor caveats". The J₀ arithmetic is a Lean theorem (#284); the J₁ and J(N) constants and the bound ∏(1 + 1/p) ≤ 1 + log N are not printed (planned in Lean); the version of record's p. 9 prints what v2 omits, the reduction via [16, p. 108] and the [16, §3.9] formulas with their arithmetic.

**Function-field identifications and the height bound at the one-level standard (2026-11-30).**

*Fricke family readings.* Three lenses read Eum–Shin, Determination of the Fricke families (author's arXiv v2, 2015; published J. Korean Math. Soc. 53 (2016) 1445–1457) and Jung–Koo–Shin, Primitive and totally primitive Fricke families with applications (author's arXiv v3, 2016; published Results Math. 71 (2017) 841–858) against `fieldX1`/`IsX1Model` and `fieldX`/`IsXModel`.
- Eum–Shin Prop. 6.1 (pp. 8–9) proves that a single Fricke function generates the function field of X₁(N) over ℚ(j) for N ≥ 2, in the lower-triangular convention. Conjugation by S transports it and fixes j; `IsX1Model` asks only for a ring isomorphism.
- Jung–Koo–Shin Prop. 4.1 is complete. Thm 4.3(ii) relies on Shimura Thm 6.6 and leaves a gap on p. 11 (the stabilizer is assumed diagonal), though the field generated by all coordinates, which the Lean uses, follows directly.
- Neither paper links Fricke functions to x-coordinates of torsion points. The new Lean file `ZInQKernel/Contrib/OneProof/FrickeX1/Dictionary.lean` (#351) closes that link on Mathlib's model ⟨t, 0, 0, −36t³, −t⁵⟩ (t = j − 1728): b₂ = t², c₄ = jt³, c₆ = −jt⁵, Δ = j²t⁹; the Fricke expression −2⁷3⁵·g₂g₃/Δ·(x + b₂/12) equals (12x + t²)/t; hence `fieldX1 P = ℚ(j)⟮(12·x(P) + t²)/t⟯` (`fieldX1_eq_adjoin_weberX`). ℘ = x + b₂/12 is the standard change of variables.
- The constant field ℚ (Shimura Ch. 6) and the identification of the complex fibre with X₁(N) are textbook facts under the one-level standard.
- So `fieldX1` closes. `fieldX` (X(N)) and `fieldX0` stay consequence steps until the row is narrowed to its J₁ clause.
- Correction to record: `ZInQKernel/HDecomp/ModCurves/Defs.lean` l. 125–126 calls the Weber coordinate "a ℚ(j)^×-multiple of x(P)"; on Mathlib's model it is affine (a comment-only fix for a later edition).

*Javanpeykar's Theorem 1.1.1 at one level.*
- The constant chain gives 6,378,033 + 6,378,028 = 12,756,061 < 13·10⁶, transferring to von Känel's (5.11) by Szpiro's Lemme 3.2.1 and Raynaud's (8.1.4), (8.2.1).
- Citations read: Bruin (author copy, 2013), Prop. 6.1, Lemma 6.2, §8.2; Liu, arXiv math/0412075, Cor. 2.8; Merkl, arXiv math/0605244v3, Ch. 10; Gaudron–Rémond, arXiv 1105.1230, Cor. 8.4; Elkik, Astérisque 127, Exp. III, Thm 5 (standing in for Faltings 1984, Thm 5); Moret-Bailly, Invent. Math. 98, Thms 2.1–2.2; de Jong, arXiv math/0312359v2.
- The printed proof has three non-routine gaps: p. 111, pp. 119–122 and pp. 114–115, as in the row's flag. Repairs exist but are unprinted.
- No later author version exists (arXiv 1403.6404 v1 only, posted before publication), and ANT has no corrigendum.
- The row stays GLUE.

2026-11-30: PR #363 narrows the row to the J₁(N) bound and removes the definitions `fieldX0`, `IsX0Model`, `IsJ0`, `fieldX`, `IsXModel`, `IsJ` and `kernelPoly`, which had no other users; the residual is Javanpeykar's Theorem 1.1.1 (three printed gaps).
