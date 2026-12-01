# hRC subtree: per-input ratings at the one-level standard (2026-12-01)

**Standard.** One level of citations, with textbook facts known, as confirmed by the maintainer on 2026-11-30:
- The input's own source is read in a lawful copy.
- Research results it cites are read with their proofs.
- Standard textbook or monograph facts are taken as known, given a standard locator.
- A sketch or "similar to" proof is an outline. An outline, or an unprinted step, is a gap. A false or incomplete step in a source may be replaced by a substitute print or a textbook fact, once the record states the error and the corrected claim.

**Evidence.** The readings were done by AI readers from page images of lawful copies: author postings, Numdam, GDZ and arXiv. Each verdict has at least one independent cross-check, except where a row below says it rests on one reader or has not been read. No person has read these pages.

**Scope.** The inputs of the headline theorem `restrictedConverseGenuine_of_leavesMS78` are counted at the level of its binders:
- inputs proved in Lean, or no longer asked, are not counted;
- an input proved in Lean from another counted input is not counted twice;
- manuscript, interface and data inputs are listed elsewhere.

## Count

**43 printed inputs: 19 LEAF and 24 GLUE.** Two more inputs are shared with the main table and rated there: `tate1974Thm2` and `ddtThm31ae`.

## LEAF (19)

| Input | Basis |
|---|---|
| `miyake` | Ogg, Math. Ann. 179 (1969), Thms 3–4, proved in full (GDZ). `OggThm3` and `OggThm4` match the printed statements up to reading steps. Miyake's Thm 4.6.17 is derived from them in Lean (`miyakeThm4617_of_ogg`). |
| `q21`, `q23`, `rloc` | Milne, *Arithmetic Duality Theorems* (ADT), 2nd ed., I.2.1 and I.2.3 (author's posting). Local class field theory is taken from Serre, *Local Fields* and *Cohomologie galoisienne* (textbooks). |
| `q28` | ADT I.2.8 (pp. 31–34). The step outlined in Lemma 2.12 is Serre, *Linear Representations of Finite Groups*, §15.2. |
| `rglob` | ADT Cor. I.4.15. Global class field theory is taken from Cassels–Fröhlich Ch. VII and Artin–Tate (textbooks). |
| `nsw` | Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed. (7.5.1)–(7.5.2) (authors' electronic edition). The citation of Neukirch, *Algebraic Number Theory*, II (9.15), is a textbook fact. |
| `jw` | NSW (7.5.2)–(7.5.3), pp. 410–411, with the splitting from the proof of (7.5.13), p. 418, via (3.5.6). The Lean statement is existential and unchanged. |
| `PoitouTateH2Tail` | ADT I.4.10(b), at totally complex K and finite S. The identification on p. 61, which ADT asserts without proof, is a reading step: a formal evaluation of Yoneda products in degree zero, plus the normalization inv_C = Σ_v inv_v of the invariant maps (Tate, "Global class field theory", in Cassels–Fröhlich, Ch. VII, §11; ADT's (1.6c) on p. 19 states it at one place only). On p. 50, "When S is finite" is a misprint for "cofinite", so for finite S the general branch of Prop. 4.3 applies, which cites Tate §11.3 and Artin–Tate XIII 4, both textbooks. NSW (8.3.4) covers ADT 4.12(a). The collapse of the spectral sequence in ADT 4.13 uses NSW (7.1.6), Kummer theory, Hilbert 90, and cohomological dimension 2 of local fields (NSW (7.1.7), (7.1.8)(i)). |
| `milneGlobalDimensionTwo` | ADT I.4.10(c), all r ≥ 3, at totally complex K, on the same basis. |
| `milneFiniteLocalDuality` | ADT Cor. I.2.3 at M = B[n]. The Kummer–Brauer steps and the invariant map are proved in Lean. |
| `p51` | ADT I.5.1 at totally complex K. ADT's step on p. 70 multiplies the identities of Lemma 5.4 by the regular class and then applies θ. That recovers only dimensions over the splitting field, since θ(x·[F_p[Ḡ]]) = p^{dim x}: for Ḡ = C₂ over F₃, 1·Reg = ε·Reg while θ(1) = 3 and θ(ε) = 1. So it does not give χ(M) = χ(M^D) over K. The proof instead uses the corrected claim χ(G_S, M) = χ(G_S, M^D) = (#M)^{−r₂} for every totally imaginary base, which NSW (8.7.4), pp. 505–509, proves without the regular-class step. Valid at totally imaginary K only, which is the case used. |
| `milne65` | ADT Lemma 6.1, which defers to Milne, "Abelian varieties" (Arithmetic Geometry, 1986), §20 (read). The remaining steps are textbook facts. |
| `rep.hleaf` | Milne, "Abelian varieties", Cor. 20.8 (read). The R-model, étaleness and the valuative criterion are textbook facts. |
| `hIn` | Serre–Tate, Ann. Math. 88 (1968), Thm 1 (a)⇒(c). The valuative criterion replaces the citation of Néron models. |
| `p38` | ADT I.3.8. At good reduction, the smooth Weierstrass model is the Néron model (Silverman, *Advanced Topics*, IV). |
| `cmDict` | `CMLatticeDictionary`, read as textbook content (Milne, *Elliptic Curves*, I 4.18, III 2.6, III 3.3/3.7/3.9). The lattice-side j-integrality is proved in Lean. |
| `elkik` | Elkik, Astérisque 183 (1990), read in full (Numdam): the Manin–Drinfeld theorem. Two displays are false as printed and are replaced by textbook facts. On p. 64 the weight-two density f·ḡ dx dy/y² should be f·ḡ dx dy, the Petersson pairing in weight two; without it the isometry used on p. 66 fails. On p. 65 the representatives α_p⁻¹α_j are in general not integral; representatives β_j with α_p β_j = γ_j α_j, γ_j ∈ Γ(N), give the same slash sum. Smaller misprints, on p. 62, were repaired by reading. The Lean dictionary was checked against the printed definitions. |
| `hWeil` | Weil, Acta Math. 52 (1929), the genus-one case, with Silverman, *The Arithmetic of Elliptic Curves* (2nd ed.), substituted step by step:<br>• **The descent map, §§12 and 14 (pp. 301–305).** Weil's contour argument on p. 301 does not prove that P ↦ x(P) − e is a homomorphism to K*/K*², because the logarithm it integrates is not single-valued. §§12–14 also leave the map undefined at O and at the 2-torsion points. The corrected claim is the explicit 2-descent map of AEC Prop. X.1.4, with its stated values at O and at the 2-torsion points. It is an injective homomorphism E(K)/2E(K) → (K(S, 2))², over the splitting field L = K(E[2]) with the e_i taken in O_L (or their denominators put in S). It is finite by finiteness of the class group and the S-units.<br>• **The height inequality, §18 (p. 311).** Weil's patch treats only one pattern of zeros. The corrected claim is the contraction h(u′) ≤ ½h(u) + C for every u = 2u′ − a, from AEC Thm VIII.9.3; ½ is Weil's own constant. A contraction with ¼ in place of ½ would be false (y² = x³ − 2 with T = (3, 5)).<br>• **Finiteness, §19 (p. 312).** It rests on a quantifier swap; replaced by Northcott's theorem, AEC Thm VIII.5.11.<br>• **Abel–Jacobi** (pp. 300–301, 304): AEC Cor. III.3.5.<br>The theta-function facts cited to Krazer–Wirtinger (p. 306) are not needed on this route. Since char K = 0, E(K̄)^Gal = E(K). The Lean statement is the genus-one divisor-class form over every number field. |

## GLUE (24)

| Input | Why not LEAF |
|---|---|
| `hA` (newform with Waldspurger's formula) | Waldspurger, Forum Math. 3 (1991), Thm 4: no lawful copy. Substitute sources were checked and none fits: Gross 1987; Böcherer–Schulze-Pillot; Bump–Friedberg–Hoffstein, whose Props 3.14–3.15 are outlines. The automorphic part is foundational and reads LEAF. |
| `hWN`, `hW` | Waldspurger, J. Math. Pures Appl. 60 (1981): no lawful copy. |
| `hR` | Ramsey, Ann. Inst. Fourier 56 (2006), pp. 599–611, read in the publisher's copy. Two steps are only in the manuscript: H7, the cuspidal subsheaf over Q̄, and H9, the descent from ℂ to Q̄. A third, H10, the Galois transport on the ℚ-model, needs Shimura 1973, which has no lawful copy, or the route through weight two, whose compatibility σ∘S_k(N, χ) = S_k(N, σ∘χ) no lawful print read so far establishes. The other steps are read in Ramsey, or are textbook facts or routine: Serre's GAGA (no. 12, Thm 1) for H6; Hartshorne III Prop. 9.3, with a ψ-projector, for H8; Silverman, *Advanced Topics*, Thm V.1.1, with the Tate-curve evaluation of Deligne–Rapoport VII §3, for H4; and a routine diamond-operator check for H11. |
| `serre` | Serre 1972, Thm 3, rests on the image theorems of *Abelian ℓ-adic Representations*, IV-9, IV-11 and IV-19. These are research results with no lawful copy. Lombardo 2015 rests on Gaudron–Rémond and Masser, also with no copies. |
| `milneLocalDuality` | Ext²(A, G_m) = 0, cited to Oort, is not a textbook fact. Breen 1969 proves the fppf version, not the group-scheme Ext. |
| `nekovarGlobalDuality` | Not printed: the identification of the Ext arrows with cup product, the trace step, and the Nakayama lift. These are to be done in Lean. Its quasi-isomorphism in degrees 0 and 1 would rest in ADT on the first three terms of I.4.10, which are corrected only by announcement (p. 52, footnote 11). Instead, degree 0 uses NSW (8.6.12), pp. 492–494, with the same reading step, and degree 1 uses the Ш¹ × Ш² cup pairing of NSW (8.6.7)–(8.6.8) together with ADT's exactness at P¹. |
| `hlPrint` | Hoffstein–Luo: the r = 4 passage is not resolved. |
| `rows` | No lawful print proves the level-N statement. Each source was searched by one reader. |
| `ccl` | Cai–Chen–Liu, Thm 2.15. Its proof is by citation of Nekovář and Tian, and neither has a lawful copy. Five substitute sources each end at Gross 1984. The Lean form needs an imaginary-quadratic guard. |
| `bcdt` | Its own source's proof (pp. 4–79) has not yet been read, step B5 is not printed, and Tunnell has no lawful copy. |
| `kolyvagin` | Kolyvagin's Thm A: no lawful copy. |
| `dd` | The Lean statement is stronger than Dokchitser–Dokchitser Thm 1.8 and must be narrowed. The root-number bridge it needs is not printed, and its own source's proof has not been read. |
| `cst` | The proof in its own source is an outline ("similar to"; a whole-work citation). |
| `shimuraEmbeddings`, `shimuraRational` | Shimura 1973: no lawful copy. |
| `carayolEulerFactors` | The Shimura part is blocked as above. The Carayol part, matching Euler factors at every prime, is not covered. |
| `faltingsRigidity`, `faltingsKor2` | Faltings 1983, Satz 3/4, is an outline (a whole-work citation of Zarhin). Deligne's Bourbaki exposé 616 defers to Szpiro's exposé 619, also an outline. |
| `cmField` | No printed proof was found by one reader's search. |
| `eisensteinBasis` | Stein, *Modular Forms: A Computational Approach* (GSM 79), Thm 5.9, states it without proof and points to Miyake, Ch. 7; no lawful copy of a text that proves it was found. |
| `rep.gross` | Gross 1984: no lawful copy. |
| `stageForm` | Weil 1964, III Thm 6, has not been read; no lawful copy is on an allowed host. |
| `MilneIsogenyInvariance` | ADT I.7.3, identity (7.3.1), at the genuine pair, in its 2-primary form (Rem. I.7.4). Edixhoven 1992, Thm 5.3 and Prop. 4.1, gives the component numbers and the special fibre of the Weil restriction (read; complete). No local-measure formula is needed. The first three terms of ADT I.4.10, used at ℚ in the diagram chase on pp. 99–100, rest in ADT on I.4.6(b), which is corrected only by announcement (p. 52, footnote 11). They are supplied instead by NSW (8.6.12), pp. 492–494, with a one-line reading step that the printed chase on p. 494 leaves out: H⁰(A′) → P⁰(A′) is injective because S contains a finite prime. The Euler-characteristic step (5.2a) is a direct count at the kernel of the isogeny, the constant self-dual group (ℤ/2)², by Kummer theory, Pic ℤ[1/T] = 0, the S-units and Hasse–Brauer–Noether. The isogeny adjointness of the Cassels–Tate pairing is printed in Rem. I.6.10(a). Still open:<br>• the real-place duality at p = 2 for the higher 2-power levels used in I.6.13(a). ADT's proof of I.2.13(a) at the real place (p. 35) is an outline; the level-one modules used here are its base case, but the higher levels need a dévissage that ADT does not print;<br>• the identification of the polarizations, heights and differentials (no print). |

## Not counted

- **Proved in Lean, or no longer asked:**
  - the non-CM lattice input (`isNonCMLattice_Ecurve_proved`);
  - the Hasse–Frobenius inputs and the tame-inertia input;
  - `base.nos` (proved from `rep.hleaf`'s print);
  - `base.sqrt` (`sqrtInertiaFixed_proved`);
  - the local Kummer count (`riLocalKummerCount_mattuck`, which replaces the Silverman VII.6.3 input);
  - the theta-product, newform-basis, oldspace, theta-multiplier, unary-theta, coefficient-finiteness and Hasse-bound inputs.
- **Reduced to the main table:** Carayol's input now rests on `ddtThm31ae`.
