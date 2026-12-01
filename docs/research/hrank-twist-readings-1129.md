# Adversarial AI readings: the printed rows that replace hRank (2026-11-29)

**Result.** The pole proof reads the hypothesis `hRank` of `ZInQ.OneProof.frozenTarget` only through a point of
infinite order on each curve E_l. The fold replaces `hRank` by eight printed rows, each a separate argument of
`frozenTarget`. This note records the readings of all eight.

Every row below MATCHES AFTER STATED READING STEPS under all three lenses, and no lens found a row stronger than its
print.

| row | argument of `frozenTarget` | definition | print |
| --- | --- | --- | --- |
| BCDT | `bcdtThmAPrinted` | `BCDT.BCDTThmAPrinted` | [BCDT] Theorem A, p. 843, read with condition (2) of the Introduction |
| R1 | `gzThm73NonTorsionAtLevel` | `GZThm73NonTorsionAtLevel` | [GZ] Theorem (7.3), clause 1), p. 231, in the form proved in Chap. V §2, pp. 309–312 |
| R2 | `ddtProp212a` | `Local.DDTProp212a` | [DDT] Prop. 2.12 (a), p. 57 |
| R3 | `serre1972Sec56a` | `Local.Serre1972Sec56a` | [S72] §5.6 a), pp. 311–312 |
| R4 | `ddtThm31ae` | `Local.DDTThm31ae` | [DDT] Thm 3.1 (a), (e), pp. 85–86 |
| R5 | `alThm3` | `Local.ALThm3` | [AL] Thm 3, p. 147 |
| R6S′ | `serre1972Sec41Rem2Trace` | `Local.Serre1972Sec41Rem2` | [S72] §4.1, Remarques 2), p. 294, with §3.6, pp. 290–291 |
| R6a | `tate1974Thm2` | `Local.TateThm2` | [T74] Thm 2 and display (28), p. 187 |

The definitions are in the namespace `ZInQ.Manuscript.PoleS12.HRankTwist`: BCDT in
`ZInQKernel/Contrib/OneProof/HRankTwist/BCDTPrint.lean`, R1 in `ZInQKernel/Contrib/OneProof/HRankTwist/Prints.lean`
and R2–R6a in `ZInQKernel/Contrib/OneProof/HRankTwist/LocalPrints.lean`.

**Ratings** (2026-11-29, the coordinating AI agent under the maintainer's delegation):

| row | strict | strictest | strictest residual |
| --- | --- | --- | --- |
| BCDT | LEAF | GLUE | the label "Theorem A", confirmed only by position and the adjacent "Theorem B"; the version of record not compared, including the copy's [Fa2] citation on p. 3, which the row does not use; possible missing proof corrections |
| R1 | LEAF | GLUE | (i′) the choice of K: Bump–Friedberg–Hoffstein's Theorem (ii), whose reduction to the sign −1 on p. 544 needs a repair not printed there, Waldspurger [37] having no lawful copy; (ii′) the step from P_K to P = P_K + P̄_K, through π∘w_N = π + T with T torsion, not printed; D𝕋, the identification of the Hecke correspondences (2.3) with the classical Hecke operators, asserted on pp. 230 and 306 without proof; the repair of the decomposition on p. 308 (§4). The newform match was closed, and the period identity of p. 312 left the residuals, on 2026-11-29 |
| R2 | LEAF | GLUE | the number 2.12, supported for the 1995 printing only by neighbouring numbers that [DFG] cites |
| R3 | LEAF | LEAF | none: [30] read; (a), potential good reduction from integral j, closed as a reading argument from [O74], [N64] and [30]; (b), the finite-order lemma, proved in Lean (#309, landed in 82fc3e00); (c) closed by the inertia route, with the Lean theorems of #311, landed in b95e5907 and #312, landed in 6e160052 (§6) |
| R4 | LEAF | GLUE | at one level with textbook facts known: Carayol's Théorème (A), which DDT cites for (e) (p. 87), rests at F = ℚ on Deligne's unpublished letter [D.2], after Langlands [L.1] (Carayol, p. 412), as recorded for `carayolThmAFrob`, and DDT's proof of (e) leaves steps implicit: the local Langlands correspondence at p ∥ N, named on p. 87 without a reference, with Casselman's a(π_p) = v_p(N) fixing the type of π_{f,p} (special when p does not divide the conductor of ψ, a principal series with one ramified character when it does), and the identification of ρ_f with Carayol's σ^λ(π_p); the comparison of the Galois and Weil–Deligne conductors concerns (d), which the row does not state, and DDT's sentence on the descriptions at p ∥ N cites [DR] and [Ll1] without a locator; the special π_p of the first sentence of (e) is covered by Carayol 6.6 with the accepted reading step (as recorded for `carayolThmAFrob`), and the second sentence also inherits the lemma of Brylinski's appendix whose proof was omitted (Carayol, p. 463); in the strict column (a precise citation suffices), Carayol's outline and [D.2] do not count and no implicit step remains (corrected 2026-11-30); (v′), the existence of the unramified character χ, is proved in Lean (#298) |
| R5 | LEAF | LEAF | none |
| R6S′ | LEAF | GLUE | the cited material of MG, not read and with no lawful copy found, the definition of the Frobenius element (MG, p. I−7) included. [30] was read, and the passage from unit Δ to its good reduction closed (#311, landed in b95e5907), on 2026-11-29 |
| R6a | LEAF | LEAF | none; D3 ([T66] p. 138) is the row's accepted step |

No person has read these pages. Under the maintainer's ruling of 2026-11-26 (STATEMENT-CHECKS.md, "Adversarial AI
readings"), an adversarial AI reading stands in for the human reading, and the evidence stays AI-READ.

## 1. Method, copies and definitions

Three independent AI lenses read each row, each run on a different model family:
- **fidelity:** checks clause-by-clause agreement with the print;
- **skeptic:** challenges every transcription and every reading step;
- **red team:** tries to make the Lean stronger than the print, vacuous, or wrong in convention.

Every lens read the page images of the named copies and the kernel printouts of the definitions (`#print` with proofs
and binder types shown), never text layers alone. R4 was revised after its first reading and re-read by three fresh
lenses of the same three kinds. For BCDT and R2–R6a a checker on a different model family compared every quoted
source string with the page images (§12). For R1 the fidelity lens checked the drafter's transcriptions word for word
against the scan. For BCDT the lenses also read two layers of kernel printouts of the library constants that the
definitions use, and a third layer for two of its certification items (§3).

| source | copy | SHA-256 | pages |
| --- | --- | --- | --- |
| [BCDT] C. Breuil, B. Conrad, F. Diamond, R. Taylor, On the modularity of elliptic curves over Q: wild 3-adic exercises, *J. Amer. Math. Soc.* 14 (2001) 843–939 | authors' final manuscript of the revision of January 2001 | `13043cf6e9043a69dc7988882658cd92595efc88dfd4fd2f326ac3ef3cae8e06` | copy p. 1 = printed p. 843; later copy pages not mapped |
| [GZ] B. H. Gross, D. B. Zagier, Heegner points and derivatives of L-series, *Invent. Math.* 84 (1986) 225–320 | scan of the printed journal (GDZ, PPN356556735_0084, LOG_0017) | `d0c9d7761c6fc5395e2335bd02b58af400f1910e3f708adbe5aa81c96d1a1751` | printed page = PDF page + 223 |
| [DDT] H. Darmon, F. Diamond, R. Taylor, *Fermat's Last Theorem*, revision of 9 September 2007; first printed in *Current Developments in Mathematics* 1995, International Press, 1–154 | authors' copy | `254f6e29957f95219eff046c29478f5ee584615bee12c8aa8357f499c8cbe8b3` | printed page = PDF page |
| [S72] J.-P. Serre, Propriétés galoisiennes des points d'ordre fini des courbes elliptiques, *Invent. Math.* 15 (1972) 259–331 | scan of the printed journal | `cfa08081727dfdeb8aa7ecc5f11592e2cb31bb1cf207e4b00a75f1e9409048b1` | printed page = PDF page + 257 |
| [AL] A. O. L. Atkin, J. Lehner, Hecke operators on Γ₀(m), *Math. Ann.* 185 (1970) 134–160 | scan of the printed journal | `18ca10d80324eeba53190fe06ebbfcd0a3d981e9a643e0e1b753b416b0ee1c91` | printed page = PDF page + 132 |
| [T74] J. T. Tate, The arithmetic of elliptic curves, *Invent. Math.* 23 (1974) 179–206 | scan of the printed journal | `982250c8b3e2b5d6f3881e5ec9fcf74f5b8616cb44b594711f43dd7153d0eac8` | printed page = PDF page + 177 |
| [T66] J. Tate, Endomorphisms of abelian varieties over finite fields, *Invent. Math.* 2 (1966) 134–144 | scan of the printed journal | `8c8b61872f6a4bad54cd3f7f3d04e2da5ef1bcead16977574b8c8f083ae7da66` | printed page = PDF page + 132 |
| [BFH] D. Bump, S. Friedberg, J. Hoffstein, Nonvanishing theorems for L-functions of modular forms and their derivatives, *Invent. Math.* 102 (1990) 543–618 | scan of the printed journal (GDZ, PPN356556735_0102, LOG_0038) | `3a70bd2da3d68a6d8116efa64e1f7b19e946c5b21f8053e6fb04abc1b6f8357b` | printed page = PDF page + 541 |
| [W85] J.-L. Waldspurger, Sur les valeurs de certaines fonctions L automorphes en leur centre de symétrie, *Compositio Math.* 54 (1985) 173–242 | the journal's PDF from numdam | `8617e704eceacf3ee5aa7c266b6f51db44b64e7d59622fc3a7de542e425a3158` | printed page = PDF page + 171 |
| [30] J.-P. Serre, J. Tate, Good reduction of abelian varieties, *Ann. of Math.* 88 (1968) 492–517 | scan of the printed journal, on Serre's page at the Collège de France (www.college-de-france.fr) | `93a2f4e0cd8d9e49c4d96baa76753ca8debf2d1f06e58d563fe1f30fd81dfeb7` | printed page = PDF page + 490 |
| [O74] F. Oort, Good and stable reduction of abelian varieties, *Manuscripta Math.* 11 (1974) 171–197 | scan of the printed journal (GDZ, PPN365956996_0011, LOG_0016) | `721521dd612447222923cd8be7e647aa3cf960722c454b7aaa9d301c66d65950` | printed page = PDF page + 169 |
| [N64] A. Néron, Modèles minimaux des variétés abéliennes sur les corps locaux et globaux, *Publ. Math. IHÉS* 21 (1964) 5–128 | the journal's scan from numdam | `b9ca2006941fca89642a570630c1c8cb1fe063b6299d88a2fd6aa092d0804504` | printed page = PDF page + 3 |

[DFG] F. Diamond, M. Flach, L. Guo, *Ann. Sci. ÉNS* (4) 37 (2004) 663–727, was used only as evidence for the numbering
of [DDT]. MG is Serre's McGill course, *Abelian l-adic representations and elliptic curves*, Benjamin 1968 ([S72]
reference [27]), and [30] is Serre–Tate, Good reduction of abelian varieties, *Ann. of Math.* 88 (1968) 492–517 ([S72]
p. 331).

**Definitions.** At `da0e983d`, `BCDTPrint.lean` has SHA-256
`1b3d56280cf580130cf2093de4cd8e9bcd9aaa13c488138feaafc7b414c2a622`, `Prints.lean` has SHA-256 `c7c71bc5b96722a45541b07479f515cc8c03c922cb768eb648330a2e54f4db7b`
and `LocalPrints.lean` has SHA-256 `f97efe81cc93730710c826fa838851678a591b79995e8d50eff3cfee45544008`. The other readings were
made on earlier editions. Every statement body read is byte-identical at `da0e983d`:

| row | read at | body at `da0e983d` | SHA-256 of the body's lines |
| --- | --- | --- | --- |
| BCDT | `da0e983d` (the file is unchanged since `47f8f84a`; it landed on main at `37abc100` with docstring changes only, the four statement bodies byte-identical) | `BCDTPrint.lean` ll. 98–99 | `c53bf64be3498d844090bfd09d943da335696f2cca544b0383fa207b633f2a45` |
| R1 | `2616c457` (the whole file is byte-identical) | `Prints.lean` ll. 144–148 | `65fb374d855a6f1891224056a96a985f8a1992db94b132a21e61ea81d585f8ce` |
| R2 | `008f68d0` | `LocalPrints.lean` ll. 114–126 | `61d126ac6d50777083948e88a0b5b2522abb534b3dbdcd47d84a2d759a6f4f21` |
| R3 | `008f68d0` | `LocalPrints.lean` ll. 169–184 | `91414115ac1e467f6ec5a315f41517e2666b34749495b52a8baf91ace09c0517` |
| R4 | `a69406d3` (the revised statement) | `LocalPrints.lean` ll. 288–333 | `99b8328ac20cb1954017ebe7eee4c278a97d6ff5eff9819e5278d92c65174db7` |
| R5 | `008f68d0` | `LocalPrints.lean` ll. 366–388 | `445632bcb229556cdca569bdee7c11f672a6709b19cfa769a5c799d6736e16fa` |
| R6S′ | `7e24701b` | `LocalPrints.lean` ll. 584–604 | `e0816824262aafb8ec49b536d3fc280b806cafb701454964a8f3f3e20639b22f` |
| R6a | `008f68d0` (the definitional check at `7e24701b`) | `LocalPrints.lean` ll. 418–432 | `7f7b35e1fcd69677e7c4ebbdad21b3d3f47fda0c468e9e31748927176c9cceef` |

## 2. Verdicts

| row | fidelity | skeptic | red team |
| --- | --- | --- | --- |
| BCDT | MATCHES (MINOR) | MATCHES (MAJOR: the three certification items of §3, none a mismatch) | MATCHES (MINOR) |
| R1 | MATCHES; nothing stronger; proof in source | MATCHES; nothing stronger in the p. 310 setting; proof in source | MATCHES; nothing stronger; proof in source |
| R2 | MATCHES (MINOR) | MATCHES (MINOR) | MATCHES (MINOR) |
| R3 | MATCHES (MINOR) | MATCHES (MAJOR) | MATCHES (MINOR) |
| R4 (revised) | MATCHES (MINOR) | MATCHES (MAJOR) | MATCHES (MAJOR) |
| R5 | MATCHES (MINOR) | MATCHES (MAJOR) | MATCHES (MINOR) |
| R6S′ | MATCHES (MINOR) | MATCHES (MINOR) | MATCHES (MINOR) |
| R6a | MATCHES (MINOR) | MATCHES (MINOR) | MATCHES (MAJOR) |

"MATCHES" abbreviates MATCHES AFTER STATED READING STEPS, and the bracket gives the highest severity that lens raised. No
lens found any row stronger than its print. Most MAJOR items ask for the library side of a dictionary to be checked,
which lies outside these readings. The exceptions are the cusp-form step of BCDT and the existence step in R4, both
now proved in Lean, and the scope of display (28) in R6a, all discussed below. On R4's first statement the lenses
read MATCHES (MINOR), MISMATCH (BLOCKING) and MATCHES; see §7.

## 3. BCDT · `bcdtThmAPrinted` ([BCDT] Theorem A, read with condition (2))

**Statement.** Every elliptic curve E over ℚ (a Weierstrass curve over ℚ with nonzero discriminant) satisfies
condition (2) of the Introduction at some positive level N: there is a cusp form f of weight 2 on Γ₁(N) that is an
eigenform in the printed sense, with L(E, s) = L(f, s) on some right half-plane. The helper definitions are
`IsBCDTEigenform`, `cuspLSeries` and `Condition2At`.

**Copy and version.** The copy read is the authors' final manuscript of the revision of January 2001, with the footnote
"Received by the editors ? 2000, and in revised form, ? January 2001." (79 pages, posted at
https://math.stanford.edu/~conrad/papers/tswfinal.pdf). Two further authors' copies give the same text (SHA-256
`9d112c1974a57949d7a859c917eed65f174feb5ce41f7046dd06d0231101642b`, 81 pages, and
`cbbdc24c26cdfcbd77f0e084194643e8804a724f004eb02e431ead9d932c498d`, 80 pages). By ruling, it is the final
post-acceptance text, the accepted text before copy-editing and proof corrections. It is not the version of record,
which was published online on 15 May 2001 (DOI 10.1090/S0894-0347-01-00370-8). Copy p. 1 is the article's first
printed page, p. 843; later copy pages are not mapped to printed pages.

**Print (page images of the copy).** Bold letters are written 𝐐, 𝐙, subscripts _{…} and matrices (a b; c d); displayed
formulas run inline.
- Copy p. 1: "Theorem A. If E_{/𝐐} is an elliptic curve, then E is modular."
- Copy p. 1: "If N is a positive integer then we let Γ_1(N) denote the subgroup of SL_2(𝐙) consisting of matrices that
  modulo N are of the form (1 ∗; 0 1)."
- Copy p. 1: "Recall that a cusp form of weight k ≥ 1 and level N ≥ 1 is a holomorphic function f on the upper half
  complex plane ℌ such that • for all matrices (a b; c d) ∈ Γ_1(N) and all z ∈ ℌ, we have f((az + b)/(cz + d)) =
  (cz + d)^{k} f(z); • and |f(z)|^{2}(Im z)^{k} is bounded on ℌ."
- Copy p. 1: "The space S_k(N) of cusp forms of weight k and level N is a finite dimensional complex vector space. If
  f ∈ S_k(N) then it has an expansion f(z) = Σ_{n=1}^{∞} c_n(f)e^{2πinz} and we define the L-series of f to be
  L(f, s) = Σ_{n=1}^{∞} c_n(f)/n^{s}."
- Copy p. 2: "For each prime p∤N there is a linear operator T_p on S_k(N) defined by (f|T_p)(z) =
  p^{−1} Σ_{i=0}^{p−1} f((z + i)/p) + p^{k−1}(cpz + d)^{−k} f((apz + b)/(cpz + d)) for any (a b; c d) ∈ SL_2(𝐙) with
  c ≡ 0 mod N and d ≡ p mod N."
- Copy p. 2: "The operators T_p for p∤N can be simultaneously diagonalised on the space S_k(N) and a simultaneous
  eigenvector is called an eigenform. If f is an eigenform then the corresponding eigenvalues, a_p(f), are algebraic
  integers and we have c_p(f) = a_p(f)c_1(f)."
- Copy p. 2: "Now consider an elliptic curve E_{/𝐐}. […] Let N(E) denote the conductor of E. It is known that the
  following conditions are equivalent."
- Copy p. 3: "(1) The L-function L(E, s) of E equals the L-function L(f, s) for some eigenform f."
- Copy p. 3: "(2) The L-function L(E, s) of E equals the L-function L(f, s) for some eigenform f of weight 2 and level
  N(E)."
- Copy p. 3: "When these equivalent conditions are satisfied we call E modular."

L(E, s) is not defined on pp. 1–3; the print uses the standard L-function of E.

**Reading steps (accepted by all three lenses).**
- "Elliptic curve E over ℚ" is read as a Weierstrass curve over ℚ with nonzero discriminant. Every elliptic curve over
  ℚ has such a model, and quantifying over all models is harmless because L(E, s) does not depend on the model.
- "Modular" is read through the defining sentence: "these equivalent conditions" are the listed conditions (1)–(6), and
  being satisfied is read conjunctively, so condition (2) is a defining clause. Theorem A gives (2) by unfolding. No
  implication among the conditions is used.
- A positive integer N is a natural number N ≠ 0.
- Γ₁(N) is the library's subgroup of SL₂(ℤ) of matrices ≡ (1 ∗; 0 1) mod N, mapped into GL₂(ℝ) entrywise.
- The weight-k slash is f|_kγ(τ) = σ(γ)(f(γτ))·|det γ|^{k−1}·(cτ + d)^{−k}. For γ ∈ Γ₁(N), invariance is the printed
  transformation law.
- The library's cusp forms are holomorphic, invariant under the weight-k slash and zero at every cusp; the print instead
  bounds |f(z)|²(Im z)^k. See the third certification item below.
- The helper definitions allow weights k ∈ ℤ, against the printed k ≥ 1; only k = 2 is used.
- c_n(f) is the n-th coefficient of the q-expansion with period 1, the Taylor coefficient at 0 of the cusp function in
  q = e^{2πiz}; the coefficient at 0 vanishes for cusp forms.
- L(f, s) = Σ_{n≥1} c_n(f) n^{−s}. The n = 0 term is set to 0, and the sum is 0 where the series is not summable; this is
  immaterial on a half-plane of absolute convergence.
- L(E, s) is the Dirichlet series of the Euler product over the primes p of local factors computed on a minimal model
  over ℤ_p, with X = p^{−s}: (1 − a_pX + pX²)^{−1} at good reduction, with a_p = p + 1 − #Ẽ(𝔽_p); (1 − X)^{−1} at split
  multiplicative reduction; (1 + X)^{−1} at nonsplit multiplicative reduction; 1 at additive reduction. It does not
  depend on the model.
- Equality of L-functions is read as equality on a right half-plane. This is equivalent: both series converge absolutely
  for Re s > 2, so equality there forces c_n(f) = a_n(E) for all n ≥ 1.
- An eigenvector is nonzero (f ≠ 0).
- T_p for p ∤ N is the double-coset operator of Γ₁(N) diag(1, p) Γ₁(N), the sum over right-coset representatives of the
  slash above. It reproduces the printed formula exactly, with coefficient 1.
- The eigenvalue is any complex number, one for each prime p ∤ N. The printed integrality of the eigenvalues and
  c_p(f) = a_p(f)c_1(f) are consequences, not part of the definition.

**Weakenings and route.**
- The level is existential and is not identified with the conductor N(E). This is a weakening only.
- The eigenform carries no normalisation c_1(f) = 1, no nebentypus or diamond condition and no condition at the primes
  dividing N. This is exactly the printed notion: the print requires none of them.
- Nothing in the statement is stronger than the print.
- The reading goes from Theorem A to condition (2) through the defining sentence. It does not use the implication
  (3) ⇒ (2) of copy p. 3, nor any other implication among the conditions.

**Three certification items.**
1. **Level against conductor: a weakening shown in the reading.** The statement has the form ∃ N > 0, Condition2At E N,
   and asserts N = N(E) nowhere: there is no conductor in the statement. The print gives (2) at level N(E) (copy p. 3),
   with N(E) the conductor (copy p. 2), a positive integer. Taking N := N(E) gives the statement.
2. **Point type in the local factors: a reading step closed by printed definitions.**
   - On the library's side, the good-reduction factor is 1 − (q + 1 − #P)X + qX², with q the size of the residue field
     and P the point type of the reduction of the chosen minimal model. The reduction is the integral model reduced
     modulo the maximal ideal, the minimal model is a chosen change of variables, and good reduction means minimal with
     a unit discriminant. The point type has exactly two constructors: zero (the point at infinity) and some x y,
     carrying a proof that (x, y) is a nonsingular point of the affine equation. So #P = #Ẽ(𝔽_p), the point at infinity
     included, and a_p = p + 1 − #Ẽ(𝔽_p).
   - On the print's side, E_{/𝐐}, the representation ρ_{E,ℓ} on the ℓ-adic Tate module of E(𝐐̄) and N(E) are
     introduced on copy p. 2, and L(E, s) is named in conditions (1) and (2) on copy p. 3. The only description given is
     "the characterisation of L(E, s) in terms of ρ_{E,ℓ}" (copy p. 3). That is the standard Hasse–Weil L-function,
     whose good-prime coefficient is the trace of Frobenius, p + 1 − #Ẽ(𝔽_p).
3. **Cusp-form boundedness: the formulations differ; closed: Lean bridge (#301).**
   - The library's cusp forms on Γ₁(N) are holomorphic on the upper half-plane, invariant under the weight-2 slash, and
     zero at every cusp c of Γ₁(N): for every g ∈ GL₂(ℝ) with g·∞ = c, the slashed function f|_2 g tends to 0 as
     Im z → ∞.
   - The print's cusp forms (copy p. 1) are holomorphic on ℌ, satisfy the transformation law under Γ₁(N), and have
     |f(z)|²(Im z)^k bounded on ℌ.
   - Holomorphy and the transformation law match directly (for det γ = 1 the factor |det γ|^{k−1} is 1 and σ(γ) is the
     identity). The cusp conditions are not definitionally the same.
   - The direction needed, from the print to the statement: if |f(z)|²(Im z)^k ≤ C on ℌ and k > 0, then f is zero at
     every cusp. For any g ∈ GL₂(ℝ), |(f|_k g)(z)|²(Im z)^k = |f(gz)|²(Im gz)^k·|det g|^{k−2} ≤ C|det g|^{k−2}, using
     Im(gz) = |det g|·Im z/|cz + d|²; hence |(f|_k g)(z)| ≤ (C|det g|^{k−2})^{1/2}(Im z)^{−k/2} → 0 as Im z → ∞. The
     argument needs no Fourier expansion and no invariance.
   - Closed: Lean bridge (#301): `ZInQ.BCDTCuspBound.isZeroAt_of_bounded` and `ZInQ.BCDTCuspBound.cuspForm_of_printed`.

**Readings.** The three lenses read the page images of the copy against the four definitions, their kernel printouts
and two layers of kernel printouts of the library constants they use; a third layer (the point type, vanishing at a
cusp, cusps) was read for the second and third certification items. All three: MATCHES AFTER STATED READING STEPS,
nothing stronger than the print, and the route uses no implication among the conditions. The fidelity lens raised MINOR
concerns only. The skeptic raised MAJOR residuals on the three certification items, none of them a mismatch, and MINOR
concerns otherwise. The red team raised MINOR concerns only after the second printout layer; its first-layer MAJOR
attacks, on the local Euler factors and on T_p, were answered by the printed definitions. Shared MINOR concerns: the
docstring's quotation writes lowercase fraktur 𝔥 for the printed capital ℌ (three times) and E/ℚ for E_{/𝐐}, both
corrected in the docstring as landed; the helper definitions allow weights k ∈ ℤ, and one helper allows level 0, where
the print has k ≥ 1 and N ≥ 1 (unused by the statement).

**Rating.** Strict LEAF: Theorem A read with condition (2), after the stated reading steps, in the authors' final
post-acceptance text. Strictest GLUE:
- the label "Theorem A" is confirmed only by position (copy p. 1 = printed p. 843) and by zbMATH's adjacent
  "Theorem B";
- the text of the version of record (VoR), including Theorem A, the Introduction's conditions and condition (2), was
  not compared; the VoR's reference list (Crossref's deposit, zbMATH) has no counterpart of the copy's [Fa2], which the
  copy cites on p. 3 for (3) ⇒ (2); so the published Introduction differs from the copy at least there; the row does not
  use that implication;
- the copy is the authors' January 2001 revision and may lack proof corrections.

The third certification item is closed by the Lean bridge (#301), in
`ZInQKernel/Contrib/OneProof/HRankTwist/BCDTCuspBound.lean`.

The publisher's abstract states the content: "We complete the proof that every elliptic curve over the rational numbers
is modular."

## 4. R1 · `gzThm73NonTorsionAtLevel` ([GZ] Theorem (7.3), clause 1))

**Print.** The quotations below are as transcribed in the row's docstring, which the fidelity lens checked word for word
against the scan.
- Setting, p. 310: "[...] and by Faltings' isogeny theorem any elliptic curve with L(E, s) = L(f, s) is isogenous to E₀
  and hence admits a covering map π : X₀(N) → E (N = level of f) defined over ℚ and sending the cusp ∞ to 0 ∈ E(ℚ).
  For the rest of this section we suppose given a newform f of weight 2 and level N and an elliptic curve E over ℚ
  related in this way."
- Restatement, p. 310: "The assertion of Theorem (7.3) of Chap. I was that, if L(E, 1) vanishes, the quotient of
  L′(E, 1) by the real period of a regular differential of E/ℚ is a non-zero rational multiple of the height of some
  point in E(ℚ). This implied in particular that rk E(ℚ) > 0 if L′(E, 1) ≠ 0 [...]".
- Proof, p. 312: "We now show how these results concerning the Birch-Swinnerton-Dyer conjecture over K can be used to
  prove the statements concerning the same conjecture over Q stated in Theorem (7.3) of Chap. I."

**Statement.** For an elliptic curve E over ℚ, any level N and a newform f of weight 2, trivial character and level N
with a_n(f) = a_n(E) for every n ≥ 1, and an entire F equal to L(E, s) on Re s > 3/2: if F(1) = 0 and F′(1) ≠ 0, then
E(ℚ) has a point of infinite order.

**Reading steps (accepted by all three lenses).**
1. **Newform.** The library's `Newform N 2` is a nonzero Γ₁(N) cusp form with nebentypus χ, a Hecke eigenvector at every
   n prime to N, in the new subspace, and normalized (a₁ = 1). That it is also the normalized 𝕋-eigenform of p. 229 was
   left as a reading step here; the follow-up readings below close it from Atkin–Lehner's printed statements, with no
   input from Li, and name the one dictionary step D𝕋. The skeptic calls this a reading step, not an extra mathematical
   case. The fidelity lens adds that the row stays true even if the new-subspace condition were weaker: an f with these
   coefficients matches a genuine newform of some level M dividing N, and Gross–Zagier apply at M. The conclusion
   concerns only E.
2. **Trivial character.** The nebentypus χ = 1 puts f in S₂(Γ₀(N)), the setting of X₀(N) (pp. 229, 310). The "trivial
   character χ = 1" of p. 310 is the class-group character of §1 (p. 308), not a nebentypus. All three lenses agree.
3. **L-series.** a_n(f) = a_n(E) for all n ≥ 1 is equivalent to p. 310's L(E, s) = L(f, s), by the uniqueness of
   Dirichlet coefficients. Mathlib's local factors, from a minimal model at every prime, are the standard elliptic Euler
   factors (pp. 230–231): 1 − a_pT + pT² at good primes, 1 − T at split multiplicative, 1 + T at non-split
   multiplicative and 1 at additive reduction. Both normalizations put the centre at s = 1.
4. **The continuation.** An entire F equal to L(E, s) on Re s > 3/2 is the continuation; p. 231 says that the product
   converges for Re s > 3/2. F is unique by the identity theorem. F(1) = 0 is (7.3)'s "Assume that L(E, 1) = 0", and
   F′(1) ≠ 0 is clause 1)'s "If L′(E, 1) ≠ 0". The red team notes, as cosmetic, that the caller must supply F, although
   the setting guarantees that it exists.
5. **Conclusion.** A point of E(ℚ) of infinite order is "E(ℚ) contains elements of infinite order" (p. 231), or
   "rk E(ℚ) > 0" (p. 310). This is a weakening: the formula L′(E, 1) = αΩĥ(P) with α ∈ ℚ^×, and clause 2), are not
   stated. Clause 1) follows from p. 312's last sentence, since α ≠ 0 and L′(E, 1) ≠ 0 give ĥ(P) ≠ 0.
6. **Modularity.** p. 231's standing assumption that the modularity conjecture holds "for all of the elliptic curves
   considered below" is played by the row's hypothesis that such an f exists. That is exactly p. 310's setting.

**Nothing stronger than the print.**
- **N.** p. 226: "Let N ≥ 1 be an integer"; p. 232: "assume for simplicity that N > 1 throughout. For … N = 1, see
  [18]". The row admits N = 1, but that case is empty: there are no weight-2 cusp forms of level 1 (p. 269). This
  standard fact is not proved in Lean. No lens found a requirement that N be squarefree, that (N, 6) = 1, that E be a
  strong Weil curve, or that the sign be −1: p. 312 derives the sign, Faltings' theorem removes the strong-Weil-curve
  condition (p. 310), and pp. 229, 235 and 254–256 treat p² | N.
- **D and K.** D odd (p. 227: "we shall assume throughout that D is odd"), D prime to N (p. 227), D ≡ □ (mod 4N)
  (p. 227) and every p | N split in K (p. 306) are conditions on the auxiliary field, which the proof chooses ("As in
  §1 we choose a K by Waldspurger's theorem so that L_ε(f, 1) ≠ 0", p. 312, after p. 309's "for any K = Q(√D) as in
  this paper"). They are not hypotheses of (7.3), whose statement on p. 231 has no K. All three lenses agree.
- **Level and conductor.** In the p. 310 setting the level is "N = level of f". The hypotheses force the level of a
  matching newform, so no witness moves between levels; the specialization `gzThm73NonTorsionAtConductor_of_atLevel`
  only drops a premise and adds no cases.

**The proof in the source.** p. 312 names "Theorem (7.3) of Chap. I" and proves L′(E, 1) = αΩĥ(P) with α ∈ ℚ^× for
P = P_K + P̄_K ∈ E(ℚ), after the setting of p. 310 and Theorem (2.1) on p. 311. It uses:
- **the sign:** −1, hence f | w_N = f, derived from ord_{s=1} = 1 and the functional equation (7.1), p. 231;
- **the choice of K:** by "a theorem of Waldspurger ([36], Th. 2.3, [37], Th. 4)" (p. 309). [36] is Vignéras, "Valeur au
  centre de symétrie des fonctions L associées aux formes modulaires", Sém. Théorie des Nombres 1979–80 (p. 319), and
  [37] is Waldspurger, "Correspondances de Shimura et quaternions", a preprint (p. 320). Neither was read, so whether
  they give a K meeting all of the paper's conditions with L_ε(f, 1) ≠ 0 was not checked;
- **the twist:** L_ε(f, s) = L(E′, s), and L(E′, 1) = α′Ω′ with α′ ∈ ℚ non-zero, by modular symbols ([25],
  Mazur–Swinnerton-Dyer, *Invent. Math.* 25 (1974));
- **the period identity:** ‖ω‖²/|D|^{1/2} = [E(ℝ) : E(ℝ)⁰]·Ω·Ω′, stated without proof or citation;
- **Theorem (2.1):** from (6.3) with the trivial class-group character, with ĥ(P_K) = ĥ(c_{1,f})·deg π and
  ‖ω‖² = c²‖ω_f‖²/deg π (p. 310); (6.3) is proved on p. 308 from (6.1), and (6.1) in Chaps. II–IV and V §1;
- **the covering map π : X₀(N) → E:** from the strong Weil curve [25] and Faltings' isogeny theorem (p. 310).

The last step, "combine Theorem (2.1) and the last two formulas", is terse: how ĥ(P) relates to ĥ(P_K), and the use of
f | w_N = f, are left to the reader.

**Not checked.** The contents of [36] and [37]; the library definitions of the new subspace and of the character spaces
of cusp forms (two lenses); Mathlib's minimal models and reduction types; no Lean build.

**Follow-up readings (2026-11-29).** Three further lenses (fidelity, skeptic, red team) read (i) and (ii), three read
residual (iii), and two (skeptic, fidelity) the step on p. 308, from page images of the scan above and of [AL], [BFH]
and [W85] (§1).
- **(i′), the choice of K.** [BFH], Theorem (ii), p. 544: "There exists a quadratic field ℚ(√D) with D a fundamental
  discriminant, and εD > 0, such that every prime in S splits in ℚ(√D), and L(k/2, f, χ_D) ≠ 0", for a newform f of
  even weight k and trivial character on Γ₀(M) and a finite set S of primes containing those dividing M. With k = 2,
  M = N and S = {2} ∪ {p | N} it meets GZ's conditions (D < 0 odd, prime to N and a square mod 4N, every p | N split;
  pp. 227, 306, 309), the square by Hensel's lemma and the Chinese remainder theorem, and it is proved in that paper
  (§9, p. 617) for the sign ε = +1. GZ's case is ε = −1, which [BFH] reduce to +1 on p. 544: "For if the sign in the
  functional equation of f is negative, we may twist f by an odd quadratic character whose ramification is outside of
  S to obtain a form the sign in whose functional equation is positive, and then apply the Theorem to the twisted form
  (cf. Atkin and Li [1])." The reduction needs a repair not printed there: the preliminary twist must be split, not
  only unramified, at every prime of S; the prime set must be enlarged by the primes dividing its conductor; and the
  result must be carried back to D = D₁D₂ with matching L-series. The red team's example shows that the stated
  condition does not suffice: for M = 37 and S = {2, 37}, the character of D₀ = −3 is ramified only at 3, outside S,
  and the twist has sign +1, since (−3/37) = +1; but the Theorem applied to the twist with S′ = {2, 3, 37} gives
  D₁ ≡ 1 (mod 8), so D = −3D₁ ≡ 5 (mod 8) and 2 ∈ S is inert in ℚ(√D). The reduction cites Atkin–Li [1]
  (*Invent. Math.* 48 (1978)) without a locator. Waldspurger [37], published as *Forum Math.* 3 (1991), has no lawful
  copy; [W85], Théorème 5, p. 236, recalls it without proof, "([W2] théorème 4)", and under ε(π, 1/2) = 1, so it is
  corroboration only. Verdicts: fidelity and skeptic CLOSES WITH CAVEATS; red team DOES NOT CLOSE. Rated as a
  strictest residual.
- **Alternative routes (2026-11-29).** An alternative route for (i′) was read (three lenses, 2026-11-29):
  Gross–Kohnen–Zagier, Math. Ann. 278 (1987), Ch. II §4, Corollary 1, p. 527, with Skoruppa–Zagier, Invent. Math. 94
  (1988), Lemma 3.2, p. 139, and Theorem 5, p. 137. It matches GZ's conditions and is not circular, but it does not
  close (i′): the proofs rest on works not read (GKZ's [12], [13], [20]; Skoruppa–Zagier's trace-formula inputs); GKZ
  II §1 Proposition 2 is proved only when the discriminant is not a square while Corollary 1 uses Δ = D²; GKZ leaves
  the weight-two case to the reader (p. 522); and Skoruppa–Zagier p. 143's exclusion of Eisenstein series fails as
  printed in Jacobi weight two. For (ii′), Mazur–Swinnerton-Dyer, Invent. Math. 25 (1974), pp. 11–12, print the
  relation without proof or attribution; Bertolini–Darmon, J. reine angew. Math. 412, Lemma 2.3, p. 66, attribute it to
  Gross without a locator; Nekovář, Invent. Math. 107, Prop. 6.2, proves the analogue only for weight 2r ≥ 4. Residuals
  unchanged.
- **(ii′), the step from P_K to P.** Clause 1) does not use the period identity of p. 312: Theorem (2.1) (p. 311) with
  L_ε(f, 1) ≠ 0 gives ĥ(P_K) ≠ 0, so the identity leaves the residuals. What remains is the step from P_K to
  P = P_K + P̄_K ∈ E(ℚ). The relation P̄_K = P_K + (torsion), which gives P = 2P_K + (torsion) and ĥ(P) = 4ĥ(P_K) ≠ 0,
  follows from the printed actions of complex conjugation and w_N on Heegner pairs (Ch. II §1, pp. 235–236) and
  f|w_N = f (p. 312) only through π∘w_N = π + T on E with T torsion (Manin–Drinfeld, pp. 232, 306), which is not
  printed. (Note added on 2026-11-30: on p. 306 Gross–Zagier cite "the Manin-Drinfeld theorem ([4], Cor. 3.6)", and p. 232 states without citation that "the cuspidal divisor (0)−(∞) has finite order in J(ℚ)". Their [4] (p. 318) is B. J. Birch, N. Stephens, Heegner's construction of points on the curve y² = x³ − 1728e², Séminaire de Théorie des Nombres, Paris 1981–82, Progress in Math. 38 (1983) 1–19, which p. 269 cites for numerical work, so the citation may be a print slip. The nearest entry is [41], Y. Manin, Parabolic points and zeta functions of modular curves, Izv. Akad. Nauk SSSR 6 (1972) (p. 320); entries [39]–[41] follow [38] out of alphabetical order, so "[4]" for "[41]" would be a dropped digit. The Drinfeld entries, [9] (Elliptic modules) and [40] (Coverings of p-adic symmetric regions), are other papers. Neither [4] nor [41] was read.) Verdicts: fidelity and skeptic close (ii) for clause 1) with that sub-step; red team DOES NOT CLOSE. Rated
  as a strictest residual, an implicit step.
- **(iii), the newform match: closed as a reading step, on the standard of R5 (§8).** Gross–Zagier's "vector space of
  new forms of weight 2 on Γ₀(N) [1, 34]" (p. 229) cites [1], Atkin–Lehner, and [34], Swinnerton-Dyer and Birch,
  *Lect. Notes Math.* 476 (pp. 318–319), not Li; p. 267 defines the same space. At trivial character the bridge is
  Atkin–Lehner's alone, and the name "Atkin–Lehner–Li bridge" is dropped. The steps are printed:
  1. Gross–Zagier's new forms are [AL]'s C⁺(N) at [AL]'s weight k = 1. Weight k is classical weight 2k (p. 135); the
     generators g₀(dz), with N₀ a proper divisor of N and d | N/N₀, span the C⁻(N) of p. 145, since f|B_d = f(dτ)
     (Lemma 14, p. 141); the inner products (1.3) and (5.1) agree at k = 1.
  2. The library's new space is the Petersson complement of the span of level raises from proper levels, which
     contains C⁻(N) (spanned by the oldforms, Lemma 22, p. 146). So the library's newform of trivial character lies in
     C⁺(N), as for R5, and by Lemma 21 (p. 146) and the normalization (4.1) it is an [AL] newform F.
  3. The joint eigenspace of the T_p, p ∤ N, for F's eigenvalues in S₂(Γ₀(N)) is the line ℂF: the T_p preserve C⁻ and
     C⁺ (p. 145), a C⁻-component would contradict Lemma 23 (p. 147), and a C⁺-component is a multiple of F by Lemmas 21
     and 20 (p. 146).
  4. Reading step D𝕋: the Hecke algebra 𝕋, generated by the correspondences T_m of (2.3) for all m ≥ 1 and commutative
     (p. 227), acts on S₂(Γ₀(N)) through the differentials 2πi f(z) dz (pp. 230, 306), and T_p, p ∤ N, acts as [AL]'s
     T_p (Lemma 14 at k = 1). Every element of 𝕋 then preserves ℂF, so F is a 𝕋-eigenform with a₁ = 1: the newform of
     p. 229.

  The lenses rejected the step's first wording: that the correspondences (2.3) give the U-operators at the primes
  dividing N, and that Theorem 3 (i), (ii) makes f an eigenform for all of 𝕋. Neither is printed: 𝕋 is generated by
  every T_m, composite m included, and [AL] p. 147 says only that "It would have been possible, following Hecke, to
  define operators T_n for all n". The argument above needs neither. Verdicts: fidelity CLOSES AS A READING STEP with
  step 4 in this form (BLOCKING only against the first wording; MAJOR: D𝕋); skeptic CLOSES AS A READING STEP (MAJOR:
  the comparison of the action on the Jacobian with the action on forms); red team CLOSES AS A READING STEP (0
  BLOCKING, 3 MAJOR, on the same comparison and the composite T_m).
- **D𝕋, a new strictest residual.** The identification of Gross–Zagier's Hecke correspondences (2.3), acting on
  2πi f(z) dz, with the classical Hecke operators on S₂(Γ₀(N)), with a_m(f) = a₁(T_m f), is asserted on pp. 230 and
  306 without proof; p. 230 cites [13] for the action of 𝕋 on forms. Reading step 1 above already used it at the
  primes not dividing N, and it cannot move to Lean, since the library has no Hecke algebra on the Jacobian. Sources
  searched; each states it only, or proves it in a narrower setting:
  - [DDT], §1.3, pp. 25, 28, 32: the prime case, the check unwritten; its cyclic T_n differs from GZ's (2.3) when
    p² | m;
  - Mazur, *Publ. Math. IHÉS* 47 (1977), II §6, pp. 88–89: prime level, ℓ ∤ N (numdam, sha256 c20c7e73be20d6cc…);
  - Deligne–Serre, *Ann. Sci. ÉNS* (4) 7 (1974), §2.4, p. 511: by assertion (numdam, sha256 65b390f6d33e827e…);
  - Ribet, *Invent. Math.* 100 (1990), pp. 444 and 466: full generality, citing Shimura's book, p. 183, of which no
    lawful copy was found (GDZ, sha256 a728e292c62da74e…);
  - Deligne, Formes modulaires et représentations l-adiques, *Séminaire Bourbaki* 1968/69, exp. 355, Prop. 3.18–3.19,
    p. 158: SL₂(ℤ) only (numdam, sha256 19509c19b0cb056f…);
  - Shimura, *J. Math. Soc. Japan* 10 (1958): not fetched, because the host's robots rules disallow our agent.
- **The step on p. 308: on the path of clause 1), and in need of a repair.** (6.3) with the trivial class-group
  character gives Theorem (2.1) (pp. 310–311), which p. 312 combines into clause 1). The proof of (6.3) on p. 308
  extends f to a basis of S₂(Γ₀(N)) of newforms and real-coefficient oldforms, and writes c_χ as a sum of components
  c_χ^{(j)} with T_m c_χ^{(j)} = a_m(f_j) c_χ^{(j)} for every m ≥ 1. That decomposition fails on the oldspace. At q | N
  the operator U_q need not be semisimple there: the raises g(z), g(qz), g(q²z), g(q³z) of a level-M eigenform g, q ∤ M,
  span a space on which U_q has the eigenvalue 0 twice and a one-dimensional kernel. And an arbitrary real-coefficient
  oldform basis is not an eigenbasis even for the good T_m. (6.3) for the newform f still follows by projecting with
  the good-operator idempotent ε_f, a real polynomial in good T_m that is the orthogonal projection onto ℂf: the perfect
  pairing β(T, g) = a₁(Tg) (p. 306) represents T ↦ ⟨c_χ, T c_χ⟩ by a form F, multiplicity one ([AL] Lemmas 20, 21, 23)
  gives ε_f, and the self-adjointness of the good T_m for the height pairing (self-dual correspondences, p. 227) gives
  (F, f) = ĥ(c_{χ,f})(f, f). That self-adjointness is not proved on the page; the printed last step uses it too. Both
  lenses: ON PATH, NEEDS REPAIR. By the decision of 2026-11-29 on repaired errors, the repair is a strictest residual
  until it is printed (for instance in a later paper by Gross, Zhang, or Gross–Kohnen–Zagier redoing (6.3)) or proved
  in Lean. The strict reading is unaffected.

**Rating.** Strict LEAF: clause 1) in the form proved in Chap. V §2, after the stated reading steps, with its proof in
the source. Strictest GLUE: (i′), (ii′), D𝕋 and the repair on p. 308; residual (iii) closed as a reading step
(Atkin–Lehner Lemmas 20, 21, 23 with GZ pp. 227, 229, 267).

## 5. R2 · `ddtProp212a` ([DDT] Prop. 2.12 (a))

**Print, p. 57.** "Suppose that E has multiplicative reduction at p. … Let δ : G_p/I_p → {±1} be the unique
non-trivial unramified quadratic character of G_p if E has non-split multiplicative reduction, and let δ be the trivial
character if E has split multiplicative reduction. Then (a) ρ_{E,ℓ}|_{G_p} ∼ (ε_ℓ ∗; 0 1) ⊗ δ, and if ℓ ≠ p then
m_p(ρ_{E,ℓ}) = 1."

**Reading steps (accepted by all three lenses).**
- E is taken minimal at p; ρ_{E,ℓ} does not depend on the model.
- δ is every continuous character trivial on inertia, non-trivial exactly in the non-split case. It is unique because
  G_{𝔽_p} ≅ Ẑ (p. 50).
- "∼" is GL₂(ℚ_ℓ)-conjugacy of a matrix form of ρ_{E,ℓ}|_{G_p}, with ∗ depending on σ and ⊗δ meaning multiplication by
  δ(σ). For this shape it is equivalent to GL₂(ℤ_ℓ)-conjugacy, because the stable line meets T_ℓE in a saturated
  rank-one summand.
- ℓ ranges over all primes, ℓ = p included, as printed. ε_ℓ is defined for ℓ different from the characteristic of the
  base field, which is 0 here (p. 50).
- m_p takes the second printed form, codim ρ^{I_p} + ∫₀^∞ codim ρ^{I_p^u} du (p. 54). The integrand is a step function
  with compact support, because ρ(P_p) is finite ("This is well-defined as ρ(P_p) is a finite group", p. 54).

**Clauses not stated.** Clause (b) on p. 57, and clauses (c) and (d) on p. 58; the docstring discloses all three.

**Proof.** A sketch on p. 58: "By Tate's proposition 1.5 of section 1.1, we have E(ℚ̄_p) ≅ (ℚ̄_p^×/q^ℤ)(δ) as
G_p-modules", followed by "[Edi], prop. 8.2" and further references.

**Conventions.**
- Frob_p is arithmetic ("raises elements of 𝔽̄_p to their p^th power", p. 50).
- The Tate module T_ℓE = lim← E[ℓⁿ](ℚ̄) is homological (p. 56).
- The cyclotomic character sits on the sub-line, and det ρ_{E,ℓ} = ε_ℓ (Prop. 2.8 (a), p. 56).

**Numbering.** The number 2.12 is read in the 2007 revision, where Prop. 2.11, Prop. 2.12, Prop. 2.13 and Rem. 2.14
stand together on pp. 57–58. For the 1995 printing, [DFG] cites "Lemma 2.44 of [14]" (p. 719), and "Theorem 2.49 of
[14]" and "Proposition 2.27 of [14]" (p. 720). Lemma 2.44 (p. 80) and Theorem 2.49 (p. 82) of the 2007 revision carry
the content [DFG] uses. So the 1995 number of Prop. 2.12 is supported only by these neighbouring numbers; it was not
read directly.

**MINOR items.** The p. 56 quotation omitted the inverse-limit arrow under "lim" (restored in a later edition); the
docstring's attribution of the revision to a named book edition is not shown on the copy's first page (open).

**Rating.** Strict LEAF: a direct instance after the stated reading steps. Strictest GLUE: the numbering, supported for
the 1995 printing only by the neighbouring numbers that [DFG] cites.

## 6. R3 · `serre1972Sec56a` ([S72] §5.6 a))

**Print, pp. 311–312.** "Lorsque E n'est pas semi-stable en un nombre premier p, il y a lieu d'introduire un certain
groupe fini Φ_p ≠ {1} …" and "D'après [30], loc. cit., l'action de I_p sur les E_n (avec n non divisible par p) se fait
par l'intermédiaire d'un certain quotient fini Φ_p de I_p: I_p → Φ_p → Aut(E_n), et Φ_p → Aut(E_n) est injectif si
n ≧ 3."

**Statement.** Exactly as printed: there is one normal subgroup N of finite index in I_p with N ≠ I_p, acting trivially
on every E_n with p ∤ n, such that ker(I_p → Aut E_n) ⊆ N for n ≥ 3 with p ∤ n. Since some n ≥ 3 prime to p exists, N is
that kernel, and so it is open.

**Reading steps.**
- §5 works over ℚ with "un modèle standard de E, au sens de Néron [16]. En particulier, les coefficients a₁, …, c₆ sont
  entiers" (p. 303; §5.1 begins on p. 302). This is read as integral coefficients and minimality at every prime, by
  transport: any integral, everywhere-minimal equation is ℚ-isomorphic to Serre's, and j, the reduction types and the
  Galois modules E_n are carried along. The skeptic rated this MAJOR until the transport was stated; the docstring
  states it.
- Not semi-stable at p means neither good nor multiplicative reduction at p (§5.4, pp. 305–306).
- j integral at p means v_p(j) ≥ 0, with j = 0 included.
- I_p is taken at every place above p; the statement is invariant under conjugation.
- E_n is the n-torsion of E(ℚ̄) with its natural Galois action (p. 259).

**Not stated.** The interpretation Φ_p ≅ Gal(L/ℚ_{p,nr}), the embedding of Φ_p in Aut(Ẽ), the sub-cases a₁)–a₃), the
congruence Card(Φ_p)·v_p(Δ) ≡ 0 (mod 12), and case b).

**Proof.** Cited precisely, not proved: "les résultats de Serre-Tate [30], § 2", "([30], p. 498, cor. 3)" and "([30],
p. 497, dém. du th. 2)".

**Serre–Tate [30], read 2026-11-29.** Three further lenses (fidelity, skeptic, red team) read [30] in the copy of §1,
with [S72] pp. 293–294 and 311–312. Every fact that §5.6 a) attributes to [30] is in [30], at the cited place and under
hypotheses that Serre's setting meets (a discrete valuation with perfect residue field, l different from the residue
characteristic):
- the image of inertia is finite under potential good reduction: Theorem 2 (i), p. 496, from Theorem 1 (note added on 2026-11-30: "Assertion (i) is a trivial consequence of Theorem 1", p. 496, and (i) is an equivalence, so it uses Theorem 1 in both directions and rests on the sentence of p. 494 cited to [13], which was not read);
- one kernel N for all l: Theorem 2 (ii), p. 496, proved on pp. 496–497 (note added on 2026-11-30: the proof rests on "Theorem 1 shows that the abelian variety A′ = A ×_K K′ has good reduction at v if and only if G_{K′} is contained in the kernel of ρ_l", p. 496, which uses Theorem 1 in both directions and so the sentence of p. 494 cited to [13], which was not read); N acts trivially on every E_n with p ∤ n, in
  one line from N ⊆ ker ρ_l and the maps T_l(A) → A_{l^k};
- the inertia group of K(A_m)/K is I(v̄)/N for every m ≥ 3 prime to p: Corollary 2 (a), p. 497, which gives
  ker(I_p → Aut E_n) ⊆ N for n ≥ 3;
- N ≠ I_p when E is not semi-stable at p: by Theorem 1, (c)⇒(a), p. 493 (proved on pp. 494–496, through (b′)⇒(a), whose printed proof ends with the sentence of p. 494 cited to [13], which was not read; noted 2026-11-30), a trivial action of
  inertia on T_l would give good reduction; (c) below says how this reaches the row's Weierstrass model;
- "([30], p. 498, cor. 3)" and "([30], p. 497, dém. du th. 2)" are exact. Φ_p ≅ Gal(L/ℚ_{p,nr}) needs Corollary 3's
  henselian base with algebraically closed residue field, and the embedding in Aut(Ẽ) is a short derivation from the
  proof of Theorem 2; the row states neither.

Three steps are not proved in [30]. All three are now closed.
- **(a) Potential good reduction from j integral at p.** [30] states it with a citation: "Indeed, if A is an elliptic
  curve, then A has potential good reduction at v if and only if its modular invariant j is integral at v (cf. Deuring
  [6, p. 225])" (p. 496). No lawful copy of Deuring, *Abh. Math. Sem. Hamburg* 14 (1941), was found. Three lenses
  read a reading argument from printed statements in [O74], [N64] and [30] (copies in §1), and two more lenses read
  its corrected glue:
  1. [O74] Theorem (4.1), p. 192 (perfect residue fields, p. 171; proof pp. 192–195): over K′ = ℚ_p(E[ℓ]), for a prime
     ℓ ≥ 5 with ℓ ≠ p, E has stable reduction, which by Remark (4.3) means "the unipotent radical of A°₀ is zero",
     A₀ being the special fibre of the Néron minimal model (p. 176).
  2. [N64] (a discrete valuation with perfect residue field, p. 7): by Prop. 4 (ii), p. 95, the curve has a p-standard
     model in case a), b) or one of (c1)–(c8). Column 5 of the table, pp. 124–125, gives G_a for 𝒢_p0 in every case
     (c), which step 1 excludes. Prop. 5, p. 96 (residue characteristic 2 on p. 97), gives v(j) = −m < 0 in case b),
     which integral j excludes. So the curve over K′ is in case a), and its group is the curve itself (Prop. 3 a),
     p. 93; p. 101). (Note added on 2026-11-30, from page images of [N64]: the table is n° 17, pp. 123–125, and
     summarises nos 9–15, the cases of the proof of Theorem 1 ("les résultats de la discussion intervenant dans la
     démonstration du théorème 1", p. 123); n° 16, pp. 122–123, proves the global Theorem 2 and is not summarised.
     Column 5, the structure of 𝒢_p0(A), is derived in the text for (b_m), p. 105, (c1) and (c2), p. 106, (c4),
     p. 108, and (c8), p. 122, and only asserted for (c3), p. 107, and (c5_m), p. 112, by analogy with (c2) and (c4),
     and for (c6), p. 115, and (c7), p. 118, with "encore". The derivations for (b_m), (c1), (c2) and (c4) rest on
     Prop. 3 (n° 5, p. 93), and those for (b_m), (c2) and (c4) also on the asserted step that the k-isomorphism of A
     onto the model maps 𝒮(A⁰) p-isomorphically onto the identity component of 𝒮(A_*⁰); the derivation for (c8)
     rests on the remark that ₁C₀⁰ is the only simple component of A_*⁰ (p. 122). The p-minimality computation for
     (c8) in residue characteristic 2 is not printed: "on doit examiner à part le cas où k⁰ est de caractéristique 2"
     (p. 122). Misprints: p. 101, "d'après la proposition 4" for Prop. 5, p. 96; p. 102, "la proposition 2 du n° 5"
     for n° 3; p. 123, equation (1), "αXZ" for αX²Z; p. 125, case (c8), "v(Δ) = 5" for v(γ) = 5, as in the heading
     of n° 15.)
  3. [30] Lemma 1, pp. 494–495, Lemma 2, p. 495, and Theorem 1 (b)⇒(a), pp. 493–496: the identity component of the
     special fibre is an elliptic curve, so every E_m with p ∤ m is unramified over K′, and E has good reduction over
     K′ in [30]'s sense.

  The first wording of step 3 went through [30]'s sentence on p. 494 that good reduction holds "if and only if A_v is
  proper over O_v, i.e., is an abelian scheme over O_v (cf. [13, loc. cit.])", which [30] cites to Mumford's
  *Geometric invariant theory* and does not prove; the lenses replaced it by Lemmas 1 and 2 and Theorem 1. (Corrected on 2026-11-30: the replacement does not avoid that sentence. [30] prints (b)⇒(a) of Theorem 1 only through (b′)⇒(a), p. 495, whose last lines are "To prove (a), it remains to show that A_v itself is proper over O_v. This follows from:" Lemma 3; good reduction in the sense of p. 492 then follows from the properness of A_v only by the sentence of p. 494 cited to [13]. The proof of (a)⇒(b) on p. 495 ("if A has good reduction at v, Ã is an abelian variety") uses the same sentence in the other direction. [13], D. Mumford, Geometric Invariant Theory, Ergebnisse der Math. 34, Springer 1965 (p. 516), was not read.) The
  reading step that [N64]'s 𝒢_p0 is [30]'s Ã° and [O74]'s A°₀ is closed by printed cross-references: [30] p. 494,
  "Let A_v be the Néron minimum model of A relative to v (cf. [14, Ch. II])", [14] being [N64]; [O74] p. 176, which
  says A₀ is "denoted by Ã in [17]", [17] being [30]; and [O74] p. 180, which gives "Néron, table on pages 124/125"
  for the case g = 1 (an earlier wording said p. 179). Notes, not residuals: the prime-to-p torsion of G_m and G_a,
  the extension of valuations v′ = e·v, the freeness line in Lemma 1, the citations of EGA in Lemma 3, and the
  uniqueness glue for the reading step.
- **(b) The finite-order lemma.** In the proof of Corollary 2 (a), p. 497: "The kernel of Aut (T_l) → Aut
  (T_l/l′T_l) = Aut (A_{l′}) has no element of finite order except 1", with l′ = l for l ≥ 3 and l′ = 4 for l = 2,
  stated without proof. It is proved in Lean: `ZInQ.SerreTate.ker_reduceAut_eq_one_of_isOfFinOrder`, in
  `ZInQKernel/Contrib/OneProof/SerreTate/TorsionFreeKernel.lean` (#309, landed in 82fc3e00).
- **(c) The good-reduction dictionary.** [30] defines good reduction by an abelian-scheme model (pp. 492–493), and its
  proof of Theorem 1 uses the equivalent condition that the Néron model is proper (p. 494). [S72] defines it by a
  Weierstrass equation with coefficients in the valuation ring and unit discriminant (§1.11, p. 273), and takes the
  prime divisors of Δ of the standard model as the primes of bad reduction (§5.1, p. 303). Two lenses (fidelity,
  skeptic) found the identification NOT PRINTED, with a proof or a precise citation, in either direction and in
  either source; [S72]'s footnote 2, p. 272, cites Néron [16], Ogg [19] and [30] without a locator. R3 used it only
  for N ≠ I_p, and the inertia route gives N ≠ I_p without it. If N were I_p, inertia would act trivially on every
  E_n with p ∤ n. Then for a prime ℓ ≠ p prime to the order of the component group (Lemma 1, pp. 494–495), Lemma 2,
  p. 495, would put E[ℓ] in the identity component of the special fibre with rank 2, which by [N64]'s table is
  neither G_m nor G_a (column 5; see the note of 2026-11-30 under (a)); so the p-standard model would be in case a), with nonsingular reduction. Its discriminant
  would then be a unit, by `ZInQ.SerreTate.weierstrass_isUnit_Δ_iff_reduction_nonsingular` (#311, landed in b95e5907). That
  equation is a change of variables of the given one, so `ZInQ.SerreTate.weierstrass_hasGoodReduction_minimal_iff`
  (#312, landed in 6e160052) would give the minimal model good reduction, which contradicts the hypothesis that E is
  not semi-stable at p. Both delta lenses CONFIRMED the route.

Verdicts: on [30], fidelity CLEARS PARTLY (MAJOR: (a); MINOR: (b) and the dictionary), skeptic CLEARS, with a
narrowly stated Deuring residual, and red team CLEARS PARTLY (BLOCKING only for (a)). On the reading argument for
(a), fidelity CLOSES with the replaced step 3 and the reading step; skeptic and red team NARROWS under the rule that
every premise be printed, the remainders being the glue listed as notes; the two delta lenses CONCUR on the replaced
step and close the reading step.

**Rating.** LEAF in both readings: the statement exactly as printed, after the stated reading steps. [30] proves what
§5.6 a) cites to it, (a) is closed as a reading argument from printed statements (note added on 2026-11-30: its last step, Theorem 1 (b)⇒(a), has a printed proof that rests on the sentence of [30] p. 494 cited to [13], which was not read; see (a) above), (b) is a Lean theorem, and (c) is
not needed on the inertia route, whose model transfer is proved in Lean (#311, #312). Earlier
the same day the row was strictest GLUE, its statement then cited to [30], not read.

**Textbook mapping at the one-level standard (2026-12-01).** Since 2026-12-01 the row is LEAF in both columns (docs/one-proof/kinds.tsv). Three lenses map every load-bearing step of §5.6 a) to standard results:
- Silverman, The Arithmetic of Elliptic Curves (2nd ed., 2009), VII.5.5, with Cor. A.1.4 at residue characteristic 2, and VII.7.1; the numbering is confirmed by independent records;
- Serre–Tate [30], Thm 2 (i) and (ii) and Cor. 2 (a), pp. 496–497, read on page images;
- the case ℓ = 2 with ℓ′ = 4, proved in Lean (#309);
- standard facts on local fields.

The passage to ℚ_p^nr (step S5b: Krull openness, K^nr = K·ℚ_p^nr, a primitive element) is a routine reading step that the print leaves implicit. Oort's Thm 3.1, nos. 9–16 of Néron's table, the Serre–Tate lemmas and Deuring are not used on this path, so the residuals recorded above under the earlier reading no longer bear on the rating. The notes above on Néron's table stay as records of the print.

## 7. R4 · `ddtThm31ae` ([DDT] Thm 3.1 (a), (e))

**Print, pp. 85–86.**
- "In this discussion, we fix a prime ℓ and a finite extension K of ℚ_ℓ. … Let K′_f denote the K-algebra in ℚ̄_ℓ
  generated by the Fourier coefficients of f."
- "(a) If p ∤ Nℓ then ρ is unramified at p and ρ(Frob_p) has characteristic polynomial X² − a_pX + pψ(p)."
- "(e) Suppose that p ≠ ℓ and p||N. Let χ denote the unramified character G_p → (K′)^× satisfying χ(Frob_p) = a_p. If p
  does not divide the conductor of ψ, then ρ|_{G_p} is of the form (χε ∗; 0 χ). If p divides the conductor of ψ, then
  ρ|_{G_p} is of the form χ^{−1}εψ′|_{G_p} ⊕ χ."

**The first statement and the ruling.** The first statement rendered (e) universally: the forms hold for every
continuous χ that is trivial on inertia and takes the value a_p at every arithmetic Frobenius.
- The skeptic rated this BLOCKING, because the existence the print presupposes was neither stated nor proved.
- The ruling: the universal form is implied by the print, so this is a usefulness concern, not a fidelity failure.
- The revised statement adds the existence: there is a continuous χ : G_{ℚ_p} → ℚ̄_ℓ^× trivial on inertia with
  χ(σ) = a_p at every arithmetic Frobenius σ, and both printed forms hold for every such χ.

**Agreed by all three lenses (revised statement).**
- **Existence form.** "There is a continuous ρ with entries in K′ satisfying (a) and (e)" renders the print. The print
  constructs ρ_f (pp. 84–85), and the row existentialises its properties.
- **The field K′.** K is arbitrary: "we fix … a finite extension K of ℚ_ℓ", with no further condition. The K-algebra
  generated by the coefficients is the field ℚ_ℓ(K ∪ {a_n}), which is the compositum of K with the completion of K_f at
  the chosen prime above ℓ. It equals that completion only when K lies inside it.
- **The conjugating matrix.** Requiring the conjugating g to have entries in K′ is equivalent to conjugacy over ℚ̄_ℓ.
  The eigenlines are cut out by K′-linear equations, so they are K′-rational.
- **Both sentences of (e)** are present, with ε in both.
- **∃χ is not stronger than the print.** Values in ℚ̄_ℓ^× are no stronger than values in (K′)^×. A continuous χ trivial
  on inertia is determined by its value at Frobenius, whose powers are dense in G_{ℚ_p}/I_p ≅ Ẑ (p. 50), so its values
  lie in the closed subfield K′.
- **∃χ and ∀χ together** say that the unique such χ satisfies (e).
- **The character ψ.** p. 84 defines ψ_f "by mapping d to the eigenvalue of ⟨d⟩ on f". On pp. 26–27,
  "⟨d⟩f(τ) = (cτ + d)⁻²f((aτ + b)/(cτ + d))" for (a b; c d) ∈ Γ₀(N), and a form of character χ satisfies
  "f((aτ + b)/(cτ + d)) = χ(d)(cτ + d)²f(τ)". So ψ is the eigenvalue of the weight-two slash by a matrix of Γ₀(N) with
  lower-right entry d, not its inverse.
- **The character ψ′** is ψ composed with the mod-N cyclotomic character σ ↦ a(σ), where σζ = ζ^{a(σ)}. This is forced
  by (a) and (b), since det ρ(Frob_p) = pψ(p) and ε(Frob_p) = p (p. 50).

**The existence of χ, step (v′) (the one split).** The fidelity and skeptic lenses read existence, and uniqueness, from
the definite description. The red team does not accept a presupposition as an assertion, so existence is a named
reading step. It was a strictest residual until it was proved in Lean, as
`ZInQ.Manuscript.PoleS12.HRankTwist.LocalChiGeneral.DDTThm31ae_existsChi_forall` (#298).

What the print gives:
- p. 34, Theorem 1.27, which cites "lemma 3.2 of [Hi2]":
  - "(b) If p||N_f and p does not divide N_χ then a_p² = χ₀(p) where χ₀ is the primitive character associated to χ."
  - "(c) If p divides N_f and p does not divide N_f/N_χ then |a_p| = √p."
- p. 32: "the sublattice Λ of V is stable under the action of all the Hecke operators T_n, and of the diamond operators
  ⟨d⟩" (cf. [Kn], props. 11.23, 11.24).
- p. 29, after Definition 1.16: a_n(f) = a₁(f)λ(T_n).
- p. 50: G_{𝔽_p} ≅ Ẑ.

How existence follows:
- For p ∥ N, case (b) is the first sentence of (e): there a_p is a root of unity.
- Case (c) is the second sentence. There a_p is an algebraic integer with a_p·ā_p = p and p ≠ ℓ, so a_p is an ℓ-adic
  unit.
- A unit of the ring of integers of K′ defines a continuous character of Ẑ ≅ G_{ℚ_p}/I_p.

The pages read do not state explicitly that a_p is an algebraic integer, and they do not state the continuity step.

**Other items.** MAJOR (skeptic): the library side of the dictionary is not verified in this reading. That covers
newforms, characters, diamond operators, conductors and the Galois, inertia and cyclotomic transports.

**Proof.**
- (a): "Part (a) was established by Shimura ([Shi2], [Shi3]). The key ingredient is the Eichler-Shimura congruence
  relation, theorem 1.29." (p. 86)
- (e): "Parts (d) and (e) follow from a deep result of Carayol [Ca1], Thm. (A), building on the work of Langlands [Ll1],
  Deligne and others." (p. 87), with Deligne–Rapoport [DR] for p ∥ N.

**Conventions.** Arithmetic Frobenius; the homological Tate module 𝒯_ℓ(A_f) ⊗ ℚ_ℓ (p. 85); ε on the sub-line.

**Numbering.** Thm 3.1 is read in the 2007 revision. Its number in the printed volume is confirmed by an independent
refereed citation, as for row `carayolThmAFrob`: Wake and Wang-Erickson, *Adv. Math.* 380 (2021) 107543, cite
"[DDT94, Thm. 3.1]" for clauses (a), (c), (e) and (f) (read in arXiv:1804.06400v3, p. 16; entry [DDT94], p. 48).

**Rating.** (Corrected on 2026-11-30: strict LEAF, strictest GLUE. At one level with textbook facts known, clause (e) follows, by DDT's precise citation on p. 87, from Carayol's Théorème (A), whose proof at F = ℚ takes Théorème (B′) from Deligne's unpublished letter [D.2], after Langlands [L.1] (Carayol, p. 412); and the steps DDT's proof of (e) leaves implicit count as well, under the decisions of 2026-11-28 on implicit steps and of 2026-11-29 on proof and outline, as for `carayolThmAFrob`: the local Langlands correspondence, which p. 87 names without a reference ("this result and the local Langlands correspondence characterize ρ|G_p in terms of ψ|G_p and the L- and ε-factors at p of twists of f"), at p ∥ N, where Casselman's a(π_p) = v_p(N) fixes the type of π_{f,p}: special when p does not divide the conductor of ψ and a principal series with one ramified character when it does, matching the two forms of (e); and the identification of ρ_f with Carayol's σ^λ(π_p). The comparison of the Galois and Weil–Deligne conductors concerns (d), which the row does not state. DDT's next sentence, "The descriptions in the case of p∥N are based on the analysis of Deligne-Rapoport of the reduction mod p of J₁(N) (see [DR], [Ll1])" (p. 87), cites whole works without a locator, so it discharges none of these steps. In the strict column (a precise citation suffices), Carayol's outline and [D.2] do not count; the special π_p of the first sentence of (e) is covered by Carayol 6.6 (pp. 431–432) with the accepted reading step that σ^λ(χ⁻¹.Sp(2)) is the non-split λ-adic extension (p. 432, Remarque; trimmed 2026-11-30), and the scout note for `carayolThmAFrob` (docs/research/y3-adversarial-readings.md §14.3) closes the principal-series case of the second sentence there, so no implicit step remains in that column. At one level the special π_p is covered in the same way; what remains is local–global compatibility at p through Carayol's Théorème (A) at F = ℚ ([D.2]), the lemma of Brylinski's appendix that the second sentence inherits (see the paragraph on a lawful route below), and the steps for the other local type. In either column a step leaves the residual, and the row is re-rated, if a reading shows it to be a standard textbook fact; in the strict column, also if it is covered by the precise citation of Théorème (A). The rating of 2026-11-29 follows.) LEAF in both readings: Thm 3.1 (a) and both sentences of (e) in the printed existence form, after the
stated reading steps, with (v′) proved in Lean as
`ZInQ.Manuscript.PoleS12.HRankTwist.LocalChiGeneral.DDTThm31ae_existsChi_forall` (#298). Before that proof the row
counted GLUE in the strictest reading.

**Known lawful route for (e) at F = ℚ (2026-11-30).** Carayol's Théorème (A) at F = ℚ rests on [D.2] (see the rating
above); Casselman (Math. Ann. 201, p. 313) also notes that the case is "apparently taken care of by the unpublished
results of Deligne". [L.1] (Antwerp II, LNM 349) was not read: no lawful copy was reachable. A lawful route that avoids
[D.2] and [L.1] is recorded here as an unprinted assembly:
- (S1) Choose a totally real cyclic cubic field L in which p splits completely, and let Π = BC_L(π_f). Π is cuspidal by
  Langlands, *Base Change for GL(2)*, Lemma 11.3(b) and Prop. 11.4 (split places, §8, pp. 87–89), read in the author's
  retypeset copy.
- (S2) Apply Carayol's Théorème (B) over L. There F ≠ ℚ, so §§1–11 apply without [D.2]; use it at a prime p′ | p, where
  L_p′ = ℚ_p and Π_p′ = π_p.
- (S3) Chebotarev density compares the result with ρ_f and gives local–global compatibility at p up to
  semisimplification.
- (S4) For η ∉ {1, ε} and ℓ ≠ p, H¹(G_ℚp, K′(η)) = 0, which forces both printed shapes of (e). This is a textbook fact
  (DDT, Thm 2.17, p. 60, with a limit step).
- (S5) The dictionary ρ_f ≅ (σ^λ)^∨ and χ(Frob_p) = a_p: a local U_p/Iwahori computation, not printed in the sources
  read.

Three independent AI lenses found S1–S4 supported after stated steps. On S5 they split: two judge it an elementary local
computation, one a research gap. Under the reading standard the route does not change the rating: (i) the assembly is
not a printed theorem, so it would have to be closed in Lean; (ii) S5 is contested; (iii) the second sentence of (e),
with ψ ramified at p, inherits through Carayol's 10.6 and 11.1(a) a lemma of Brylinski's appendix whose proof was
omitted at the referee's request (p. 463), while the first sentence uses 11.1(b), which rests only on 5.6.1 and 6.7;
(iv) the type of π_p at p ∥ N rests on Casselman's conductor facts, and Casselman begins one proof, calls another "quite
classical", defers the rest to Jacquet–Langlands and gives Theorem 4 as an outline: research facts, not textbook ones.
Also unprinted: Π_∞ = D_{2,0}^{⊗3} and the λ bookkeeping. The conductor compatibility of the local Langlands
correspondence, like the comparison of the Galois and Weil–Deligne conductors recorded above, bears only on (d), which
the row does not state.

## 8. R5 · `alThm3` ([AL] Thm 3)

**Print, p. 147.** Theorem 3, verified against the image. Every clause is stated:
- (i), (ii), and (iii) with λ(q) = ±1;
- "Further⁵, if α ≧ 2, then a(q) = 0, while if α = 1 we have a(q) = −q^{k−1}λ(q)";
- (i)′ and (ii)′.

**Reading steps.**
- [AL]'s weight k is classical weight 2k: "We now fix, once for all, an even positive integer 2k, … f|L =
  (ad − bc)^k (cτ + d)^{−2k} f(Lτ)" and "Thus "weight" k is "dimension" −2k in another notation." (p. 135).
- **Newforms.** On p. 145 the oldforms C⁻(m) are spanned by g_j|B_d from proper divisors m′ of m, and C⁺(m) is their
  orthogonal complement. Lemma 18 gives a basis F_i(τ) of C⁺(m) consisting of eigenforms of all T_p with (p, m) = 1, and
  "We define a newform on Γ₀(m) as any one of the forms F_i(τ)." A newform is normalised a(1) = 1 ((4.1), p. 146). The
  row reads such a form as a normalised newform of level m and trivial character.
- **T_p and U_q** are those of (3.1), p. 141, "With a(α) = 0 when α is non-integral".
- **W_q** is any matrix (q^α x, y; m z, q^α w) of determinant q^α ((2.3), p. 139). f|W_q is independent of the choice
  (Lemma 10, p. 139), which justifies quantifying over all such matrices.
- **The eigenvalue λ.** For the slash det^{2k−1}(cτ + d)^{−2k}, the W_q-eigenvalue is (q^α)^{k−1}λ(q), and the same λ
  appears in the α = 1 clause.
- **Quantifiers.** The p-clauses and the q-clauses are quantified separately, so level 1 is not vacuous.

**MAJOR (skeptic, first reading).** Make the newform and operator dictionary explicit; the docstring does so.
Identifying C⁺(m) with the trivial-character part of the new space on Γ₁(m) remains a reader's acceptance.

**The newform match.** The match between library newforms of trivial character and Atkin–Lehner's newforms on Γ₀(m)
is by printed definitions — the library new space is the Petersson orthogonal complement of the span of level raises
from proper levels, which contains Atkin–Lehner's C⁻(m) (p. 145) — together with Atkin–Lehner's Lemma 21 (p. 146) and
(4.1); no further multiplicity-one input is used.

**Proof.** Printed in full on p. 147, ending "this completes the proof of Theorem 3".

**Rating.** LEAF in both readings: every clause of Theorem 3, after the stated reading steps, with the proof printed in
full.

## 9. R6S′ · `serre1972Sec41Rem2Trace` ([S72] §4.1, Remarques 2), the trace clause)

Together with R6a, this row is the trace dictionary at primes of good reduction: R6S′ gives the characteristic
polynomial of Frobenius, and [T74] Theorem 2 (R6a) gives the point count.

**Print.**
- **[S72] p. 294.** "Plus précisément, si v ∈ Σ − S_E, et si l ≠ p_v, la représentation ρ_l est non ramifiée en v, et
  le polynôme P_{v,ρ_l}(T) correspondant est donné par P_{v,ρ_l}(T) = 1 − Tr(F_v) T + Nv T²; dans cette formule, F_v
  désigne l'endomorphisme de Frobenius de la courbe elliptique Ẽ_v déduite de E par réduction en v, et Tr(F_v) est la
  trace de F_v."
- **[S72] pp. 290–291.** "… le polynôme P_{v,ρ_l}(t) = det(1 − t F_{w,ρ_l}) ne dépend que de v et l."
- **[S72] p. 296.** "(Rappelons que F_v désigne l'endomorphisme de Frobenius de Ẽ_v sur le corps fini k_v.)"

The remark opens "On sait (MG, p. I−11, IV−5) que les représentations l-adiques ρ_l sont rationnelles et forment un
système strictement compatible; l'ensemble exceptionnel correspondant est l'ensemble S_E des places de K où E a mauvaise
réduction (cf. [30], ainsi que MG, p. IV−5)." It ends with the point count, "Card Ẽ_v(k_v) = 1 + Nv − Tr(F_v)", which
has no citation of its own; by ruling, the count is sourced to [T74] Theorem 2 (row R6a), and this row keeps the
trace clause.

**Statement read.** Take K = ℚ, an integral Weierstrass equation that is minimal at every prime, a prime p of good
reduction, and a prime ℓ ≠ p. Then:
- (i) inertia at every place above p acts trivially on T_ℓ(E);
- (ii) at every arithmetic Frobenius σ above p, det(1 − T·ρ_ℓ(σ)) = 1 − Tr(σ_p | T_ℓ(Ẽ_p))·T + p·T².

Here Ẽ_p is the reduction mod p of the given coefficients, and σ_p is the Frobenius automorphism x ↦ x^p of the
algebraic closure of 𝔽_p. Not stated: the point count (row R6a), rationality, strict compatibility, and that the
exceptional set is exactly S_E.

**Reading steps (accepted by all three lenses).**
- **The specialisation to ℚ.** Nv = p_v = p and k_v = 𝔽_p (pp. 284–285).
- **The polynomial.** It is read as det(1 − t·M) for the matrix M in any basis. This is independent of the basis, of
  the place above p, and of the lift of Frobenius, since inertia acts trivially.
- **The Frobenius sign.** The Frobenius element is read as the image of the arithmetic Frobenius on the homological
  Tate module T_l = lim.← E_{l^n} (p. 293). The sign is fixed by four printed facts:
  - the quadratic coefficient Nv (p. 294) is the determinant;
  - "le composé des applications ρ_l : G → GL(T_l) et det : GL(T_l) → Z_l* est le caractère l-adique χ_l : G → Z_l*
    qui donne l'action de G sur les racines l^n-ièmes de l'unité" (p. 300, §4.4);
  - the roots of unity of order prime to p are identified with those of the residue field by reduction (p. 263, §1.3);
  - so the arithmetic Frobenius has determinant Nv, and its inverse has determinant Nv⁻¹ ≠ Nv.
- **The reduction.** Ẽ_p is the reduction of an integral equation whose discriminant is a unit (p. 273). It is
  isomorphic to the reduction of Serre's standard model (p. 303).

**Definitional check: the trace in this row and the trace in [T74] Theorem 2.** [S72] does not define "endomorphisme de
Frobenius" or the trace of an endomorphism. Identifying its Tr(F_v) with the trace of σ_p on T_ℓ(Ẽ_p) takes three named
steps, each supported by a printed page. All three lenses agree.
- **D1. F_v is the Frobenius endomorphism relative to the residue field, with q = Nv.** [T74] p. 187: "the map
  (x₁, …, x_n) ↦ (x₁^q, …, x_n^q) induces a rational map π_{V/k} of V into itself, called the Frobenius endomorphism of
  V relative to k".
- **D2. Its trace is the trace of the endomorphism it induces on the Tate module.** [T74] p. 186: "An endomorphism
  φ : E → E induces an endomorphism φ_l of T_l(E) which can be represented by a 2 × 2 l-adic matrix, once a base for
  T_l is chosen, and which has a determinant, trace, and characteristic polynomial independent of that choice", and
  "Hence f_l(X) = X² − (Tr φ) X + (deg φ) has coefficients in Z, independent of l."
- **D3. That endomorphism acts as the arithmetic Frobenius.** [T66] p. 138: "The effect of π on A(k̄), and therefore on
  V_l(A), is the same as that of the Frobenius automorphism of k̄/k, which is a topological generator of G." This is the
  same step that R6a uses. Serre–Tate [30] print it as well, at a place of good reduction (read on 2026-11-29): by
  Lemma 2 (p. 495) the reduction map is an isomorphism of the inertia invariants A_m^I onto Ã_m that "commutes with the
  action of D(v̄)", and p. 499 concludes that "the action of σ on T_l(A′) = T_l(A) is transformed by r into the action of
  the Frobenius endomorphism of the k-abelian variety A′" (the print has A′ there for the special fibre Ã′).

D1 and D2 are reading steps of this row. With these steps, the trace in this row and the trace in [T74] Theorem 2 are
the same notion. Specialise Theorem 2 to the field 𝔽_p and the curve Ẽ_p, using the same Frobenius and the same basis:
its trace is then the same term, on the same Tate module, as the trace in R6S′. Two facts align the hypotheses: 𝔽_p has
p elements, and ℓ is nonzero in 𝔽_p. The two rows therefore compose:
- R6S′ gives tr ρ_ℓ(σ) = tr(σ_p | T_ℓ(Ẽ_p)) and det ρ_ℓ(σ) = p;
- Theorem 2 gives #Ẽ_p(𝔽_p) = 1 − tr(σ_p | T_ℓ(Ẽ_p)) + p.

**Proof.** [S72] gives citations, not a proof: it states the remark under "On sait (MG, p. I−11, IV−5)" and "(cf. [30],
ainsi que MG, p. IV−5)", and "Plus précisément" carries these into the formula for P. The definition of the Frobenius
element is cited to MG, p. I−7.

**The earlier reading.** The statement was first read in an unsplit form that also asserted the point count. Its three
lenses read MATCHES (MINOR), MATCHES (MAJOR) and MATCHES (MAJOR); the MAJOR items concerned the docstring's Frobenius
argument and the citation of the point count, neither a mismatch. On the Frobenius convention the lenses split on
whether the cited definition in MG, not read, still counts as a residual for the formal definition (two said no, one
said yes). The ruling split the count out and named MG p. I−7 in the strictest residual, with the note that the sign is
fixed by the printed pages. The split statement read here raised MINOR items only.

**Serre–Tate [30], read 2026-11-29.** The three lenses of §6 also read the remark's citation of [30]. "(cf. [30],
ainsi que MG, p. IV−5)" is attached to the exceptional set S_E, and its precise form, "Plus précisément, si v ∈ Σ − S_E,
et si l ≠ p_v, la représentation ρ_l est non ramifiée en v", is [30] §1, Theorem 1, (a)⇔(c), p. 493: "(a) A has good
reduction at v. … (c) T_l(A) is unramified at v.", for a perfect residue field and l different from its characteristic,
proved on pp. 494–496 (note added on 2026-11-30: both directions of that proof use the sentence of p. 494, "The abelian variety A has good reduction at v if and only if A_v is proper over O_v, i.e., is an abelian scheme over O_v (cf. [13, loc. cit.])", which [30] cites to Mumford's Geometric Invariant Theory [13] without proof: (a)⇒(b) through "if A has good reduction at v, Ã is an abelian variety", and (b′)⇒(a) through "To prove (a), it remains to show that A_v itself is proper over O_v" (both p. 495); [13] was not read). The row's first conjunct is (a)⇒(c); the converse, that S_E is exactly the exceptional set, is
not stated. [30] does not print the polynomial 1 − Tr(F_v)T + NvT², which the remark cites to MG, nor its determinant:
its Theorem 3, p. 499, gives integral coefficients independent of l and roots of absolute value (Nv)^{1/2}, using
Weil. It does print D3 at a place of good reduction (above). Verdicts: fidelity CLEARS the [30] part; skeptic and red
team CLEAR PARTLY, the remainder being MG.

**From unit Δ to [30]'s good reduction.** Theorem 1 (a)⇒(c) needs good reduction in [30]'s sense, and the row gives
an equation that is minimal with a unit discriminant at p. The dictionary (c) of §6 is not printed, but this direction
needs only the discriminant criterion and the reading step on 𝒢_p0 (§6). A unit discriminant gives nonsingular
reduction, by `ZInQ.SerreTate.weierstrass_isUnit_Δ_iff_reduction_nonsingular` (#311, landed in b95e5907). So the equation is in
[N64]'s case a) (p. 92), its group is the curve itself (Prop. 3 a), p. 93), and it is "elle-même p-simple
p-minimale" (p. 101; note added on 2026-11-30: p. 101 calls case a) "évident" and cites nothing for it; the corollary of Prop. 2 (n° 3), which the text uses for m = 1 on p. 103 and for (c1) on p. 106, supports it; see also the note on [N64] in §6, (a)). By the reading step its identity component is [30]'s Ã°, an elliptic curve, and [30] Lemmas 1
and 2 (pp. 494–495) make every E_m with p ∤ m unramified, which is Theorem 1 (b), so (a) holds. (Note added on 2026-11-30: "so (a) holds" is Theorem 1 (b)⇒(a), whose printed proof ends with the sentence of p. 494 cited to [13], which was not read, and going on from (a) to the row's conclusion through (a)⇒(b) uses the same sentence in the other direction. The conclusion, ρ_l unramified at v, also follows from (b) directly: p. 494 prints "Hence (b) ⇒ (c) ⇒ (b′)", which does not use that sentence.) The three lenses of
the reading argument in §6 read this route, which narrowed to the discriminant criterion and the reading step.

**Rating.** Strict LEAF: the trace clause of §4.1, Remarques 2) at K = ℚ, after the stated reading steps. Strictest
GLUE: the cited material of MG was not read, and no lawful copy of MG was found, the definition of the Frobenius
element (MG, p. I−7) included. [30] is now read, the passage from unit Δ to its good reduction is closed
(#311), and the arithmetic sign itself is fixed by the printed pages above.

**Later (2026-11-29): proved in Lean.** The row is no longer an assumption.
`ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2` (`ZInQKernel/Contrib/OneProof/SerreTate/TraceOfTate.lean`,
#320) proves it from R6a (`tate1974Thm2`, §10). Torsion of order prime to p is integral at any place v of ℚ̄ above p
and reduces injectively (Tau Ceti's reduction lemmas), bijectively by counting, and compatibly with the Galois
action. The residue field at v is an algebraic closure of 𝔽_p, on which an arithmetic Frobenius acts as σ_p.
Intertwined maps have the same reversed characteristic polynomial, and R6a's display (28) at k = 𝔽_p gives that
polynomial. Inertia above p acts trivially by the same reduction. The trace fold removes the binder from
`frozenTarget` (39 → 38 open), and the readings above stand as records. Three lenses had also read, the same day, a
reading argument from printed statements that avoids MG (Serre–Tate Theorem 1 and Lemma 2, [T74], Néron): two
concurred and one narrowed it to the steps this proof supplies. The Lean proof supersedes it.

## 10. R6a · `tate1974Thm2` ([T74] Thm 2 and display (28))

**Print, p. 187.**
- "Let E be an elliptic curve over k. Then π = π_{E/k} is a purely inseparable isogeny of degree q of E. Theorem 2. The
  order of the group E(k) is |E(k)| = 1 − Tr π + q. (26) It differs from 1 + q by at most 2√q."
- After the theorem, in the paragraph on the zeta function: "f_{E/k}(X) = det(1 − πX) = 1 − (Tr π)X + qX² =
  (1 − πX)(1 − π̄X), (28)".

**Reading steps.**
- **D3 (accepted).** π_l is the action on T_l of the arithmetic Frobenius x ↦ x^q. π is defined by the coordinate
  q-power map on p. 187, and [T66] p. 138 confirms the identification: "The effect of π on A(k̄), and therefore on
  V_l(A), is the same as that of the Frobenius automorphism of k̄/k".
- T_l is taken over the algebraic closure (k is perfect), with l ≠ char k.
- Tr is the trace of the matrix in any ℤ_l-basis (p. 186: "independent of that choice"), and (26) is read in ℤ_l.
- The bound is read in ℝ.

**Display (28).** It is printed, but outside the theorem. Its first identity is justified on the page: for a 2 × 2
matrix, det(1 − MX) = 1 − (tr M)X + (det M)X². The ingredients are:
- det φ_l = deg φ (p. 186: "Naturally φ′ is adjoint to φ with respect to the e_m-pairings, so we have φ_l t₁ ∧ t₂ = t₁ ∧ φ′_l t₂ in the sense of (24). Replacing t₂ by φ_l t₂ and using φ′φ = deg φ gives φ_l t₁ ∧ φ_l t₂ = (deg φ)(t₁ ∧ t₂), i.e., det φ_l = deg φ"); here (24) is the identification Λ²_{Z_l} T_l(E) ≃ T_l(μ), obtained by passage to the limit over m = lⁿ from Weil's e_m-pairing e_m: E_m(K_s) × E_m(K_s) → μ_m(K_s) (23); p. 186 states the pairing, (24) and the adjointness without proof or reference, and φ′φ = deg φ is one of the rules (22) of p. 185, which the print grants (Corrected on 2026-11-30: the quote formerly began "… gives", which dropped the adjointness sentence and the use of φ′φ = deg φ);
- f_l(X) = X² − (Tr φ)X + (deg φ);
- deg π = q (p. 187).

The fidelity and skeptic lenses keep the identity. The red team (MAJOR) keeps it only under the declared locator
"Theorem 2 and display (28)", which the row uses. The factorisation (1 − πX)(1 − π̄X) is not stated.

**Library conventions (red team, MAJOR).** The library's Galois action on the Tate module must be the covariant one;
with the inverse action both (26) and (28) would fail, since the determinant would be q⁻¹. The reversed characteristic
polynomial must be det(1 − XM).

**Proof.** A sketch: "It is an immediate consequence of the considerations at the end of the last section. Indeed, π
being purely inseparable has differential 0, so 1 − π has differential the identity and is separable." This uses (25),
N_φ = deg(1 − φ) = 1 − Tr φ + deg φ, and (Tr φ)² − 4 deg φ ≤ 0 (p. 186). The surrounding facts are granted, not proved:
"All these rules are easy consequences of the theory of divisors on the product E₁ × E₂, i.e., of "correspondences"."
(p. 185).

**Conventions.** π acts as the arithmetic Frobenius. T_l(E) = lim← E_{lⁿ}(K_s) "plays the role of H₁(E, Z_l)"
(p. 186), so it is homological. (28) uses det(1 − πX).

**Definitional check.** Three further lenses, on three model families, found Serre's Tr(F_v) of row R6S′ and Tr π here
the same notion after the steps D1–D3 of §9, so that the two rows compose.

**Rating.** LEAF in both readings: Theorem 2 and display (28) as printed on p. 187, (28) under the declared locator; D3
([T66] p. 138) is the row's accepted step.

## 11. Other definitions read with these rows

Two further definitions of `LocalPrints.lean` were read with R2–R6a. Neither is an argument of `frozenTarget`.
- **`TateThm4`** ([T74] Thm 4, p. 190: good reduction and unramified torsion, with the reduction isomorphism on
  torsion). The three lenses read MATCHES (MINOR), MATCHES (MAJOR) and MATCHES (MAJOR), the MAJOR items on the library
  side (the reduction homomorphism, the integral-model hypotheses, the inertia subgroup). R6S′ with R6a replaces it as
  the trace dictionary at good primes.
- **`Serre1972Sec56a3`** ([S72] §5.6 a₃), p. 312: for p = 2, Φ₂ embeds in SL₂(𝔽₃) and has order 2, 3, 4, 6, 8 or 24), an
  optional sub-case of R3. The three lenses read MATCHES (MINOR), MATCHES (MAJOR, inherited from R3) and MATCHES
  (MAJOR); the step to SL₂(𝔽₃) rests on "la structure connue des groupes d'automorphismes des courbes elliptiques",
  with no proof or citation in the print.

## 12. Quote checks

| reading | quoted strings checked | exact up to typography | punctuation or footnote mark | word or symbol difference | not found |
| --- | --- | --- | --- | --- | --- |
| BCDT | 57 | 56 | 0 | 1 | 0 |
| R2–R6a, `TateThm4`, `Serre1972Sec56a3`, with the [S72] trace remark | 376 | 356 | 16 | 4 | 0 |
| R6S′, unsplit form | 92 | 90 | 0 | 2 | 0 |
| R6S′, split form | 99 | 97 | 0 | 2 | 0 |

None of the differences changes the meaning. The symbol differences of the first reading were in the drafter's notes
and earlier docstrings (the p. 56 inverse-limit arrow of R2, κ for α in R5's p. 141 quotation), both corrected, and in
lens transcriptions. All docstring quotations of the split R6S′ were exact. The one BCDT difference is the
docstring's lowercase fraktur 𝔥 for the printed capital ℌ; the row's quotations are exact. For R1 the fidelity lens found the drafter's
transcriptions word for word on the scan; the one difference is in line numbering (p. 310, ll. 6–11 are ll. 5–10
unless the "n ≥ 1" subscript is counted as a line).

The quotations of [AL], [BFH], [W85] and [GZ] added on 2026-11-29 (§4) were checked against the page images by the
lenses that read them and again by the drafter; no checker on a fourth model family has compared them.

The quotations of [30], [O74] and [N64] added on 2026-11-29 (§§6, 9) were checked against the page images by the
lenses that read them and again by the drafter; no checker on a fourth model family has compared them.

## 13. What a later edition should change

1. **BCDT.** Compare the text of the version of record with the copy read: Theorem A and its label, the
   Introduction's conditions and condition (2). The cusp-form step (#301) and the docstring corrections the readings
   asked for (the capital ℌ for the lowercase fraktur 𝔥, three times, and E_{/𝐐} for E/ℚ) are landed.
2. **R2.** The docstring's attribution of the 2007 revision to a named book edition is not shown on the copy's first
   page.
3. **R6a.** Say that the factorisation in (28) is not stated, and record that the printed proof is a survey sketch.
4. **R1.** (i′): a printed repair of [BFH]'s reduction on p. 544, or the reduction in Lean, with Atkin–Li [1] read at a
   locator; or a lawful copy of Waldspurger [37]. (ii′): a printed proof of π∘w_N = π + T with T torsion, or a Lean
   proof. D𝕋: a lawful copy of a source that proves it in GZ's generality, such as the page of Shimura's book that
   Ribet cites. The step on p. 308: a printed repair, or a Lean proof.
5. **R3.** Read [N64]'s Ch. II definition of 𝒢_p(A), which would make the reading step on 𝒢_p0 explicit (a note, not a
   residual).
6. **R6S′.** Find a lawful copy of MG (pp. I−7, I−11, IV−5).
