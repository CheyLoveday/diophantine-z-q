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
| von Känel, FMS 9 (2021) e39, 29 pp., DOI 10.1017/fms.2021.29 | the publisher's version of record, CC BY 4.0 | `5749ce3a371c571655b44174e2a0d65c2e53dc179f518f0e52d585ff73da46f9` |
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

The paper does not check that the height in Javanpeykar's theorem has its own normalization. Its one printed conversion (p. 5) concerns Bost's bound. This is the strictest residual.

## 5. Relation to the replaced row

The print derives Lemma 4.1 from Javanpeykar's Theorem 1.1.1 (Algebra Number Theory 8 (2014), p. 90), which is the replaced row (`javanpeykarThm111An`), together with Diamond–Shurman §3.9's index and genus formulas, through (4.2) on p. 8 and the proof on p. 9. Mathematically, the replaced row therefore implies the new one, so the reroute does not strengthen the hypotheses. That implication is not proved in Lean.

The new row covers only the three modular families and does not imply the replaced row. The two are incomparable, so this is a reroute at the same count.
