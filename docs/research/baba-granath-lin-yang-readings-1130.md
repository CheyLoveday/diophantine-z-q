# Baba–Granath and Lin–Yang readings (2026-11-30)

**Question.** Do the papers the manuscript cites for its QM curve (L419, L422, L533 and L908–911) print, with proof, what design A needed from them? Specifically: the coordinate j on the Shimura curve of discriminant 6, the branch values 0, ∞, −16/27 with indices 4, 6, 2, and the Igusa invariants of the curve's fibres, all for the algebraic curve Y₃ over ℚ or ℤ[1/30]. **Answer:** no. Both papers work on the complex quotient, and neither prints the comparison with Y₃. Two load-bearing steps of Baba–Granath are not established by the print. The design-A route through these papers therefore fails. The values themselves are not shown false. No row's rating changes: main's records cite neither paper.

**Copies read** (author copies, which count as the works' text under the reading standard of 2026-11-30):
- S. Baba, H. Granath, "Genus 2 curves with quaternionic multiplication", Max-Planck-Institut für Mathematik preprint MPIM 2005-18 (17 March 2005; sha256 `b049ce64f9b662af0e078f4faa9e5325cc7a99bf2d6ccda0a31a84719d031c32`), the version the manuscript cites. Published in Canad. J. Math. (2008), DOI 10.4153/CJM-2008-033-7. Printed page = PDF page.
- Y.-H. Lin, Y. Yang, "Quaternionic loci in Siegel's modular threefold", arXiv:1807.00466v1 (2 July 2018; sha256 `773518a4a30e4f4acac650b7f7c5f19decfb1f893431e6d04f4cfd0205919038`), the only arXiv version and the version the manuscript cites. Published in Math. Z., DOI 10.1007/s00209-019-02372-z.

No later author version of either paper was found.

**Findings.**

1. **The setting is analytic.** Baba–Granath §2.1 works on the complex quotient: "Let V = H/Γ, which is a compact Riemann surface" (p. 4). The ℚ-structure and the CM statements are recalled from Shimura without proof (p. 5). Lin–Yang works throughout in "Siegel's modular threefold A₂ := Sp(4,ℤ)\H₂" (p. 1). Neither paper compares these quotients, or Baba–Granath's V_W, with the manuscript's Y₃ over ℚ or over ℤ[1/30]. Neither descends the group action, the branch sections or the map to ℙ¹_j.
2. **The printed proof of Baba–Granath Props. 8–9 (pp. 10–11) is wrong as printed.** It treats the bielliptic quotient map J(C) → E₁×E₂ as an isomorphism, on the ground that "f_i(a) = f_i(b) for i = 1, 2 if and only if a = b" (p. 11). That fails at the Weierstrass points: a = (x₀, 0) and b = (−x₀, 0) have the same images. The map has kernel (ℤ/2)² and degree 4. These propositions are the printed source of the values j(z₆) = −16/27 and j(z₋₁₉) = 81/64.
3. **Baba–Granath Prop. 10 (pp. 11–12) rests on an unprinted computation.** The proof narrows j to j = j_m² or j = 16²/(27² j_m²). It decides between them by a numerical check at the CM point z₋₁₉, which is not printed: no value, no error bound, no coordinate for z₋₁₉. The other choice exchanges the values 0 and ∞ of j and gives indices (6, 4, 2) at 0, ∞, −16/27 in place of (4, 6, 2). The indices 4, 6, 2 are not printed as one statement in either paper; a reader assembles them from the fixed-point sentence on p. 6 and the table on p. 7 of Baba–Granath.
4. **Lin–Yang quotes these values without independent proof.**
   - Lin–Yang's (2) (p. 3) is quoted from Baba–Granath. Its Example 29 (p. 20) derives (2) again, but uses the value j₆(P₋₁₉) = 81/64 with no source, which is the same fact.
   - Lin–Yang's (14) (p. 17), J₂ = −3χ₁₂/χ₁₀, J₄ = (J₂² − ψ₄)/24, J₆ = (−J₂³ + 36J₂J₄ + ψ₆)/216, J₁₀ = −4χ₁₀, is quoted ("Recall that Igusa [20] showed") from Igusa, "Modular forms and projective invariants", Amer. J. Math. 89 (1967), 817–855, with no locator.
   - (14) carries no theta-null normalization. Its compatibility with the theta formulas the manuscript takes next (after L911) is therefore not established by Lin–Yang alone.
5. **Smaller points.**
   - Lin–Yang's Lemma 3 (pp. 5–6) is printed with proof; definiteness is cited to Lang, Introduction to Algebraic and Abelian Functions, Ch. IX, Thm 4.3. The Rosati involution the manuscript states at L419 is in Lin–Yang §1 and its Lemma 16, not in (3) or Lemma 3.
   - Baba–Granath's Riemann form tr(λ₁*μλ₂) (p. 4) is not principal as printed (it is off by a factor of the discriminant). The manuscript uses Lin–Yang's principal form.
   - Several citations carry no locators: Shimura, Rotger, Hashimoto–Murabayashi, Hayashida–Nishi, Igusa 1960.

**How this was made.** Three independent adversarial readings (fidelity, skeptic, red team) on three model families, from the two copies above. Every quote was checked against the page images. The work was done by AI models; no person verified it.
