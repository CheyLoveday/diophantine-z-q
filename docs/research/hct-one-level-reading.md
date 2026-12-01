# hCT: Cassels IV, Theorem 1.1, read at the one-level standard (2026-12-01)

This record gives the reading behind the row `hCT` of docs/one-proof/kinds.tsv: Cassels, Arithmetic on curves of genus 1. IV. Proof of the Hauptvermutung, J. reine angew. Math. 211 (1962), 95–112, Theorem 1.1, at k = ℚ for every elliptic curve over ℚ. The row is LEAF in both columns since 2026-12-01. The earlier readings of the statement are in docs/research/hct-cassels-iv-readings-1129.md.

**Standard.** One level of citations, with textbook facts known, as confirmed by the maintainer on 2026-11-30, with the decisions of 2026-12-01 on substitute prints and on one-step repairs inside a read proof (docs/DECISIONS.md).

**Evidence.** AI readers worked from page images of lawful copies:
- Cassels IV: the GDZ scan of the journal;
- Milne, *Arithmetic Duality Theorems* (ADT), 2nd ed. (2006), author's copy;
- Milne, *Elliptic Curves* (2006), author's copy;
- Poonen, *Rational Points on Varieties* (2017), author's copy.

Three lenses on three model families (fidelity, skeptic, red team) read the proof and its step table. The first skeptic reading received no page images and withheld certification for that reason alone. A second skeptic reading, in two passes, read every required page on its image and found no residual. So every required page was read on its image by all three model families. A separate round of three lenses verified the repaired step described below. No person has read these pages.

**What the row consumes.** For each elliptic curve E over ℚ: a biadditive pairing l on Ш(E) with values in ℚ/ℤ, with l(ξ, ξ) = 0, such that for every m > 0 and every η ∈ Ш, if l(ξ, η) = 0 for every ξ with mξ = 0, then η ∈ mШ. Ш includes the real place. A Lean theorem (#324, `ZInQ.CasselsIV.Readily.cassels_thm11_criterion`) derives this from (1) an alternating biadditive pairing on all of Ш, (2) Cassels's Lemma 4.1 for every prime q, and (3) the finiteness of Ш/qШ for every prime q. The row is stated for every m; the main proof uses it only at m = 2^K, which needs only q = 2. The reading covers every prime q.

## Steps and their classes

Classes: **A**, a standard textbook fact, by standard numbering; **B**, a printed proof read in a lawful copy; **L**, a Lean theorem on main; **R**, a routine step, with the reason stated in the reading. No step is left as a residual.

Cassels IV proves on the page:
- the construction of l, at once on all of Ш × Ш (§3, p. 101);
- its independence of the choices, its biadditivity and its alternation (stages (i)–(viii), pp. 101–104);
- Tate's Lemma 5.1 (§5), given the class field theory below;
- Lemma 4.1 from Lemma 6.2 (§6).

One unstated step, l(0, η) = 0, which additivity in ξ needs, is routine (R): with every evaluation point at the origin, the idele obtained is principal.

| Input that Cassels IV cites or uses without proof | Class and source |
|---|---|
| WC(k) ↔ H¹ (p. 98, "cf. Lang-Tate (6) or the discussion in Paper III") and its converse (p. 103) | A: Silverman, AEC (2nd ed.), Thm X.3.6. Milne, *Elliptic Curves*, IV Thm 7.8, is a supporting print; its descent formula on p. 136 must read σ*P = σP + f(σ). |
| the Jacobian map and the group law (p. 97) | B: Milne, *Elliptic Curves*, I Prop. 4.10 (p. 35), with an induction on the support (R) |
| Lemma 2.1 (i): genus-one reduction at almost all primes (pp. 98–99) | A: spreading out (Poonen, RPV, Thm 3.2.1 and Table 1, with EGA IV₃ 8.10.5 and 9.7.7 and IV₄ 17.7.8), the torsor structure spread out too |
| Lemma 2.1 (iv), "by Weil (12)": points on the reduced curve | A: the Hasse–Weil bound; B: Milne, *Elliptic Curves*, IV Prop. 9.2 (H¹(F_p, E) = 0), for a point on the reduced torsor |
| fn 24's surface version of Lemma 2.1 (p. 104) | R: the product count, with Hensel's lemma on each factor |
| Ш/qШ finite (p. 105, fn 26) | A: AEC Thm X.4.2, with a short algebra step (R) |
| "It now readily follows" (p. 105): from primes q to every m | L: #324 |
| the Hasse principle for the Brauer group, and local cup products (§5) | A: Albert–Brauer–Hasse–Noether with Hilbert 90 (Cassels–Fröhlich VII), and a cyclic-algebra derivation (R). ADT 4.10(a) with Chebotarev gives a second route. |
| class field theory in §§3 and 6 (idele-class invariants; sums of local invariants) | A: Cassels–Fröhlich VI–VII |
| Paper III, Lemma 3.1 (p. 108, fn 33), used only to say that the cup product through the Weil pairing vanishes on pairs of Kummer classes, at each completion | B: ADT App. C, Cor. C.5 (p. 319), at r = 0, s = 1, with the exactness of the Kummer sequence. The sign is not used. |
| Paper III, Thm 7.1, sufficiency half (IV's Lemma 6.2: "given in Paper III and not reproduced here", p. 108) | B: the sufficiency half of ADT Lemma 6.15 (pp. 86–87), at a finite set S of places chosen for each instance, with its local duality supplied as in the next section |

Besides local duality, the proof of Lemma 6.15 uses:
- the Selmer sequence, by definition;
- finite local duality (ADT Cor. I.2.3, and I.2.13(a) at ℝ);
- the compatibility in Cor. C.5;
- ADT I.4.10(b) at r = 1 ("according to (4.10), the kernel of γ¹ is the image of H¹(G_S, A_m)", p. 87).

They are read as for the restricted converse's input `MilneIsogenyInvariance` (docs/research/hrc-one-level-ratings.md), whose basis covers ADT I.4.10(b) at r = 1 over ℚ with the real place included, the real place by Tate cohomology for a group of order two (NSW (7.2.17)). The proof does not use ADT (6.9), 6.13, 6.16–6.18 or 9.6, and none of the failure points of the earlier route through ADT I §6 (docs/research/hct-cassels-iv-readings-1129.md) enters.

## The replaced step

**What Lemma 6.15 needs.** Its sufficiency proof (p. 87 ll. 5–7) needs, at each place v ∈ S and at level m, one half of local duality: the annihilator of the Kummer image lies in the Kummer image. Equivalently, H¹(ℚ_v, E)_m → (E(ℚ_v)/m)* is injective.

**Why ADT's own proof of it does not count.** ADT takes local duality from Thm I.3.2. Its proof shows injectivity on p. 42 through (0.18) and the identification Ext¹_K(A, G_m) = A^t(K) (Oort 1966; Milne 1970), neither of which was read. P. 43 then uses that injectivity: "As these maps are injective, this can be accomplished by showing that the groups have the same order."

**The replacement.** For an elliptic curve E over K = ℚ_v with v finite, and any m ≥ 1, write W for the Kummer image in V = H¹(K, E[m]):
1. W is isotropic for the Weil-cup pairing: ADT App. C, Cor. C.5, at r = 0.
2. That pairing is perfect: ADT Cor. I.2.3, with E[m] self-dual under the Weil pairing (AEC III.8.1). So #W · #W^⊥ = #V, and #H²(K, E[m]) = #E(K)[m].
3. χ(K, E[m]) = (R : mR)^{−2}: ADT Thm I.2.8.
4. #E(K)/m = #E(K)[m] · (R : mR): ADT Lemma I.3.3 (Mattuck).
5. So #V = #W², which is the count printed on p. 43 with d = 1, and hence W^⊥ = W. This gives the inclusion that Lemma 6.15 needs, and both dualities at level m: E(K)/m ≅ (H¹(K, E)_m)* and H¹(K, E)_m ≅ (E(K)/m)*.

The replacement uses only read or LEAF results and standard textbook facts, and three lenses verified it against the text of p. 43.

**Scope.** It holds at every finite place and every m, including v = 2 with m = 2^K: ℚ₂ has characteristic 0, so Thm I.2.8 and Lemma I.3.3 apply. An instance check at ℚ₂ with m = 2, on the curves 11a1, 24a1 and 24a4, agrees. No Ext identification is used, nor Oort 1966, nor (0.17) or (0.18).

## The real place

At v = ∞ the Kummer image M_∞ in H¹(ℝ, E[2]) must be its own annihilator. ADT proves this in Rem. I.3.7 by a diagram whose r = 2 step uses Cor. C.5 outside r = 0; the reading avoids that step:
- M_∞ is isotropic, by Cor. C.5 at r = 0.
- Its order is #π₀(E(ℝ)), since the identity component of E(ℝ) is divisible by 2.
- H¹(ℝ, E[2]) has order #π₀(E(ℝ))²: order 4 if Δ > 0, when complex conjugation fixes E[2], and order 1 if Δ < 0, when E[2] is induced.
- The pairing on H¹(ℝ, E[2]) is nondegenerate, so an isotropic subgroup whose order is the square root of the group's order is its own annihilator.

For odd q, the real cohomology of E[q] vanishes, so the real place contributes nothing. A second route, through ADT Rem. I.3.7 and NSW (7.2.17), also closes the real place.

## Quote checks

- **Cassels IV.** The scan has no text layer, so pp. 95–112 were run once through OCR, and each quote was searched for exactly.
  - Of 34 quotes, 20 match exactly and 9 match up to layout (line breaks, spacing and OCR glyph confusions).
  - Two did not match, and are corrected here. P. 105 reads "As is well-known 26), the quotient group Ш/qШ is finite." The converse on p. 103 is the main-text "Conversely", to which fn 23 is attached.
  - Three could not be matched: two lines the OCR dropped or garbled (p. 108's "given in Paper III and not reproduced here" and p. 105's "Theorem 4. 1"), both checked word for word on the page images; and the quotes of formulas, checked on the images.
  - The p. 98 phrase "(cf. Lang-Tate (6) or the discussion in Paper III)" is in the main text, and recurs in fn 15 (p. 100).
- **ADT, *Elliptic Curves* and RPV.** Quotes were checked against the text layers. Three paraphrases written as quotations were corrected, and formulas were checked on the page images.

## Misprints noted (none affects the route)

- Cassels IV:
  - p. 105: "Theorem 4. 1" for Theorem 1.1;
  - p. 106 ll. 4–5: the restriction map is called an isomorphism, but only its injectivity holds, and only that is used;
  - p. 102: "By (iv)" for (iii);
  - p. 104: (3.7) needs σa_{σ⁻¹τ} in its second term;
  - the heading of stage (vii) says "linear in η", while the stage proves additivity in ξ;
  - p. 110, fn 38: "cf. proof of Lemma 2.1" for Lemma 2.2.
- Milne, *Elliptic Curves*:
  - p. 136: the descent formula (see above);
  - p. 149: Thm 9.4 prints "2p" for 2√p, which its proof on p. 150 gives.
- ADT, Rem. I.3.7: H_T^{r−1} for H_T^{2−r}.

## Textbook facts cited by standard numbering

No independent record of the numbering was found for these textbook locators:
- Silverman, AEC, X.3.6, X.3.8, III.3.5, III.6.4(b) and V.1.1;
- Neukirch, *Algebraic Number Theory*, II (4.6);
- Serre, *Local Fields*, X and XIV;
- Mumford, *Abelian Varieties*, §20.

Each is a standard textbook fact, cited by standard numbering.
