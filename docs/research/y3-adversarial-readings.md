# Adversarial AI readings: the eight `y3FullThreeRepZ30` inputs (2026-11-26)

**Result.** All eight Lean statements are implied by their printed sources, read from page images
of hashed copies. Each of the 21 readings returned FAITHFUL WITH CAVEATS. None returned NOT
FAITHFUL, none found a BLOCKER, and no reader found a Lean clause stronger than the print. The
one definitional difference, that `FEC` lacks Buzzard's injectivity condition on ι, is harmless:
injectivity is automatic over a nonempty base (B-1), and over the empty base every statement holds
trivially. The caveats are of three kinds:

* steps that the prints do not contain and that the authors' notes (README B-1 to B-6) left
  incomplete; every reader who raised one also gave a fix, collected in section 4;
* one convention the print leaves open: Buzzard does not define a polarization over a base;
* standing hypotheses the notes did not check in writing (Buzzard's conditions (i) to (iii) at
  `V₁(5)`); the readers checked them.

The three Milne rows (`MilneProp207 3`, `MilneProp207 5`, `GeomCard3`) drew MINOR caveats only.
`ZeroPreservingIsHomLN` drew one MAJOR, about the scope of Milne's printed proof rather than of
his statement. The four remaining rows stay consequences: they rest on unprinted steps, now
checked and repaired, and, for `ProjectiveFEC`, on the polarization convention.

No person has read these pages. The maintainer ruled on 2026-11-26 that, with no human reader
available, an adversarial AI reading can stand in for the human reading; whether it does for
these rows, and which, is the maintainer's call. The evidence stays AI-READ.

## 1. Method

Twenty-one independent AI readings: seven units (`MilneProp207 3` and `MilneProp207 5` were read
together) times three lenses. The three readers of a unit were configured with three different
model families, so that they would not share blind spots. Lenses as in
`docs/research/pb-adversarial-readings.md`:

| Lens | Task |
| --- | --- |
| Fidelity | Unfold the Lean statement into atomic clauses and map each clause to the printed text: MATCH, MATCH AFTER A STATED IDENTIFICATION, DIRECT INSTANCE, MISMATCH, STRONGER or WEAKER THAN THE PRINT. |
| Skeptic | Try to break the match: hidden standing hypotheses, conventions, quantifiers, vacuity, base and characteristic conditions, whether each Lean definition means the printed notion, and whether each unprinted step is correct as written. |
| Red team | Read the source cold before the Lean, state what it asserts and under which hypotheses, then list every difference with the Lean. |

Every reader read the page images (150 dpi, rendered from the PDFs below), with the PDF text
layer as a secondary aid, and the Lean files at the fold head
`0184f542796ba6fee3743d7fed058ae6bbf9b919`. Each returned verbatim quotes with printed page
numbers. All quotes were then checked mechanically: 503 source quotes against the text layer of
the cited page (or of the whole PDF, where a reader cited a page outside its list), and 447 Lean
quotes against the Lean files. Every source quote was found: 400 exactly after normalization and
103 by fuzzy matching where the text layer garbles mathematics (subscripts, hats, script letters);
one short formula, "(i) det(U) = Ẑ^×", where the text layer reads "bZ×", was confirmed by hand.
Every Lean quote was found, three of them with small transcription slips by the reader. No verdict
rests on a quotation that is not in the source.

Definitions outside the reading files were settled by kernel queries on the built tree and given
to the readers: `LeafQM.B = QuaternionAlgebra ℚ 2 0 (-3)`; `LeafQM.O` is the image of
`ofInt n = (n₀ + n₂/2) + (n₁ + n₃/2) i + (n₂/2) j + (n₃/2) k`, that is `ℤ⟨1, i, (1+j)/2, (i+k)/2⟩`,
with `i² = 2`, `j² = -3`, `ij = k` kernel-checked; `Y3RouteA.Z30 = Localization.Away 30`, so
`Z30Base = Spec ℤ[1/30]`; `GeometricallyConnected` is Mathlib's class (connected fibres over every
field-valued point, equivalent to connected geometric fibres); `actS` and `actT` are the action
leg and the projection leg on `∐_G Z`.

Sources (legal copies; SHA-256):

| Source | URL | SHA-256 |
| --- | --- | --- |
| K. Buzzard, *Integral models of certain Shimura curves*, Duke Math. J. 87 (1997); author's preprint | https://www.ma.imperial.ac.uk/~buzzard/maths/research/papers/shimura.pdf | `4854cb4adc99fec7eac47596dea86832e2e468f3c80d78726afeb98d2404b915` |
| J. S. Milne, *Abelian Varieties*, in Cornell and Silverman (eds.), *Arithmetic Geometry* (Springer 1986); author's retyped edition (2022) | https://www.jmilne.org/math/xnotes/AVs.pdf | `bffdf81c57c77420b5454b31270007989d12f332abea62424be15c424079fc7c` |
| J. S. Milne, *Abelian Varieties*, course notes v2.0 (2008) | https://www.jmilne.org/math/CourseNotes/AV.pdf | `f5ca4e63e5092a4b102daad1470e4cbed5fe8f82115e3a28c8881e3f67f6aaef` |
| K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Harvard thesis (2008) | http://www.kwlan.org/articles/cpt-PEL-type-thesis-single.pdf | `9d6a2014cd39b5e74047b893c1410ffbe43b579e24aa4ddf5da119340e9e2a4a` |
| the same thesis, revised 14 March 2021 | http://www.kwlan.org/articles/cpt-PEL-type-thesis-revision.pdf | `a7a454f5d0735f4bf11f00a8afc14c361c5fc2cefd691d7466f7620ab4c3a079` |
| J. Voight, *Quaternion Algebras*, GTM 288; author's PDF | https://jvoight.github.io/quat-book.pdf | `a9316b834dbd500c52cd3a981c3205c9f4145b217042b213d23f696aee84b0f0` |
| The Stacks Project, tags 01VT, 0C4K, 0B45, 02GW, 025G (HTML pages of 26 Nov 2026) | https://stacks.math.columbia.edu/tag/ | below |

Stacks HTML pages, SHA-256: 01VT `00834372cfa3a2ef7afb82ffd1580aa5c4ae0d5bca8a679691abaa315c0a809f`,
0C4K `441e44c5d503eedd1cfb8540b8704108838daa9c52b7bc5fdbe3f90f9f97b335`,
0B45 `d3057d3998eeec4460af5c5f4cac7be7e9d3f8683ffde265108cb76d3f2523f2`,
02GW `5cf83828f4345e78ce147be947c30f4a0f9fe558b047f962a68fe27814713050`,
025G `5a0a1fa5b437ce4b43c8dd4e02530b4d2bd85c40f9684540ec3875a9ba2fd40f`.

Page numbers below are printed page numbers of these copies: the preprint's for Buzzard and the
retyped edition's for Milne 1986. The journal pages and the 1986 printing's pages are UNVERIFIED.

## 2. Verdicts

| Unit | Lean | Print | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- | --- | --- |
| U1 | `BuzzardThm21Cor23V15'` | Buzzard Thm 2.1 (p. 5), Lemma 2.2 (p. 6), Cor. 2.3 (p. 7), at `U = V₁(5)` | FWC, MAJOR | FWC, MAJOR | FWC, MAJOR |
| U2 | `BuzzardFrameRepTorsor 5` | Buzzard §1, the sentence after Def. 1.1 (p. 4) | FWC, MAJOR | FWC, MAJOR | FWC, MAJOR |
| U3 | `MilneProp207 3`, `MilneProp207 5` | Milne 1986 Prop. 20.7 (p. 44) | FWC, MINOR | FWC, MINOR | FWC, MINOR |
| U4 | `GeomCard3` | Milne 1986 Rem. 8.4 (p. 14), §20 (p. 42) | FWC, MINOR | FWC, MINOR | FWC, MINOR |
| U5 | `ZeroPreservingIsHomLN` | Milne 1986 Cor. 20.2(a) (p. 43); Lan Cor. 1.3.1.6 | FWC, MINOR | FWC, MAJOR | FWC, MINOR |
| U6 | `SerreRigidityLevel3'` | Milne 1986 Cor. 2.2 (p. 3), Prop. 17.5(b) (p. 37); Buzzard §1 (p. 3) | FWC, MAJOR | FWC, MINOR | FWC, MAJOR |
| U7 | `ProjectiveFEC` | Buzzard §1 (p. 3); Lan Prop. 1.3.2.15 (2021); Stacks 01VT, 0C4K, 0B45 | FWC, MAJOR | FWC, MAJOR | FWC, MAJOR |

FWC is FAITHFUL WITH CAVEATS; the second entry is the highest severity the reader found (BLOCKER:
not implied; MAJOR: implied only through a step that is missing or incomplete as written, or a
convention the print does not fix; MINOR: citation, page or wording).

## 3. The units

**U1, `BuzzardThm21Cor23V15'`.** Theorem 2.1, p. 5: "X_D(U) is an algebraic stack over
Z[1/M_U d]. Moreover, the morphism X_D(U) → Spec(Z[1/M_U d]) is proper and smooth of relative
dimension 1." Corollary 2.3, p. 7, for U satisfying (i) to (iii): "X_D(U) is the stack associated
to a regular scheme, and the morphism X_D(U) → Spec(Z[1/M_U d]) is projective." All three readers
mapped every clause: properness, smoothness of relative dimension 1 and the closed immersion into
`PN N` over the base (projective over an affine base; Stacks 0B45) are direct; the universal
property and the uniqueness of the comparison square are the representability of the stack by a
scheme, with uniqueness of the square from the absence of automorphisms in the proof of
Cor. 2.3 (p. 7: "to show that the objects of the category X^D(U) have no non-trivial
automorphisms"). The MAJOR caveats:
* the notes never check Buzzard's hypotheses (i) to (iii) at `V₁(5)`; the readers did (section 4);
* `FEC` has no injectivity field (B-1), and the empty base needs a sentence;
* `V15` is the étale-sheafified `V₁(5)`-structure for a choice of κ (B-5);
* `V15Fibre` does not ask the comparison map to be a homomorphism; it is one, because it preserves
  the zero section (ι(0) = 0) and a zero-preserving morphism of abelian schemes is a
  homomorphism over any base (Lan Cor. 1.3.1.6).

**U2, `BuzzardFrameRepTorsor 5`.** Buzzard, p. 4, for M prime to d and S a Z[1/Md]-scheme: "Then
F_{A/S,M} is represented by a closed subscheme of A[M], and this representing scheme is an étale
(O_D ⊗ Z/MZ)×-torsor"; the paper gives no proof. The Lean is that sentence at M = 5 through the
dictionary of B-4 (a full level structure α is determined by P = α(1)); the torsor condition is
the kernel-pair square of `actS` and `actT`, which the readers checked against their definitions.
The MAJOR caveat, raised by all three: B-4 as written does not show that the closed immersion of
the representing scheme into A is evaluation at 1. The fix is in section 4.

**U3, `MilneProp207 3` and `MilneProp207 5`.** Prop. 20.7, p. 44: "Let 𝒜 be an abelian scheme of
relative dimension g over S, and let n_𝒜 be multiplication by n on 𝒜. Then n_𝒜 is flat,
surjective, and finite, and its kernel 𝒜_n is a finite flat group scheme over S of order n^{2g}.
Moreover n_𝒜 (and therefore its kernel) is étale if and only if n is not divisible by any of the
characteristics of the residue fields of S." Direct instances at g = 2, n = 3 and n = 5; ι(n) is
multiplication by n by the `FEC` axioms; no residue characteristic of a ℤ[1/30]-scheme divides 3
or 5. The only caveats were the definitions now settled by the kernel queries.

**U4, `GeomCard3`.** Rem. 8.4, p. 14: "If k is separably algebraically closed and n is not
divisible by its characteristic, then the theorem says that the kernel A_n(k) of n : A(k) → A(k)
has n^{2g} elements." Direct instance at g = 2, n = 3 on the geometric fibre, an abelian surface
by §20 (p. 42) and `SmoothOfRelativeDimension 2`. MINOR: the dimension comes from the `FEC`
field, not from p. 42.

**U5, `ZeroPreservingIsHomLN`.** Cor. 20.2(a), p. 43: "Every morphism of abelian schemes carrying
the zero section into the zero section is a homomorphism." The Lean is the special case over a
locally noetherian base. The 2021 revision of Lan's Cor. 1.3.1.6 states it over a base scheme for
a separated target. The skeptic's MAJOR: Milne's proof applies Prop. 20.1, which is stated for a
connected base, and Lan fixes conventions on schemes (separated preschemes in 2008,
quasi-separated in 2021). The fidelity and red-team readers rated this MINOR: the statement as
printed has no connectedness hypothesis, and the 2021 corollary covers the case directly. Two
remarks that are not from the readings (BACKGROUND): the connected components of a locally
noetherian scheme are open, so Milne's proof applies on each component; and locally noetherian
schemes are quasi-separated, which meets the 2021 convention.

**U6, `SerreRigidityLevel3'`.** Cor. 2.2, p. 3: "Every morphism f : A → B of abelian varieties is
the composite of a homomorphism with a translation." Prop. 17.5(b), p. 37: "For any integer
n ≥ 3, an automorphism of (A, λ) acting as the identity on A_n(k̄) is equal to the identity."
Buzzard, p. 3: a false elliptic curve has "a unique principal polarisation on A such that if s is
a geometric point of S, then the corresponding Rosati involution on End(A_s) induces ∗ on O_D".
The Lean follows on the geometric fibre through B-2 and B-3. MAJOR (fidelity and red team): B-3
invokes Buzzard's polarization before establishing that the fibre satisfies Buzzard's hypotheses
(d invertible, ι injective); both hold, and the fix is in section 4. Prop. 17.5(b) is applied at
n = 3 in characteristic other than 3, as its proof (via 12.6) requires. In characteristic p,
Buzzard's uniqueness is printed with a sketched proof.

**U7, `ProjectiveFEC`.** The chain of B-6: Buzzard's principal polarization, read in Milne's sense
(p. 46: at every geometric point of the form φ_L with L ample), is symmetric, hence a polarization
in Lan's sense (2021 revision, Def. 1.3.2.16), and Prop. 1.3.2.15, (1) ⇒ (3), with base X, makes
(Id, λ)*P relatively ample over X; Stacks 01VT, 0C4K and 0B45 give a closed immersion of the total
space into projective space over ℤ[1/30], which is more than the Lean asks (the Lean does not ask
the immersion to lie over the base). MAJOR, all three readers: Buzzard does not define a
polarization over a base, so the first step is a convention.

## 4. Fixes to the unprinted steps

These complete the README's steps; none changes a Lean statement.

* **Standing hypotheses at `V₁(5)` (U1).** O is maximal: its reduced discriminant is 6, the
  discriminant of (2, -3)_ℚ (Voight Thm 15.5.5, p. 241). (i) det(V₁(5)) = Ẑ^×: at the split primes
  use diag(u, 1); at 2 and 3 the reduced norm is surjective on local units. (ii) V₁(5) is maximal
  at 2 and 3 by definition. (iii) holds with N = 5, which is at least 4 and prime to 6.
  M_U = 5: V_5 ⊆ V₁(5), and V_M ⊄ V₁(5) when 5 does not divide M. So Z[1/M_U d] = Z[1/30].
* **B-1.** Over the empty base the statements are not vacuous, since `FEC ∅` is inhabited; they
  hold trivially, because the total space is empty and every map is unique. The injectivity
  argument is correct; an alternative clears denominators of a⁻¹ to get b with ab = n > 0. (A
  Lean proof of B-1 from Milne 1986 Rem. 8.4 at g = 2, for every n prime to the characteristic,
  now exists outside this pull request; it is not used here.)
* **B-2.** Add that θ⁻¹ is also a homomorphism (Cor. 2.2) and that λ is an isomorphism. The
  pull-back formula λ_{u*L} = u^∨ λ_L u is Milne 2008, p. 64 (unrefereed).
* **B-3.** First base-change to the geometric point: A_s is an abelian surface over Spec k, on
  which 6 is invertible because char k is not 2 or 3, and ι_s is injective (B-1 on the fibre, or
  because B is a division algebra and End(A_s) ⊗ ℚ is nonzero). Then θ_s(0) = 0, Cor. 2.2, B-2,
  `IsGenAt` clause 2, and Prop. 17.5(b) at n = 3.
* **B-4.** The closed immersion is evaluation at 1: the universal frame gives e : Z → A[5], a
  monomorphism (a frame is determined by its value at 1), étale (Stacks 02GW), hence an open
  immersion (Stacks 025G); a finite open immersion is closed; compose with the closed immersion
  A[5] → A. Also: α_P(ā) = ι(a)P does not depend on the lift a (it changes by ι(b)[5]P = 0);
  injectivity on geometric fibres gives universal injectivity; the torsor square uses the action
  leg first, matching `actS`; over the empty base take Z = ∅.
* **B-5.** State that the theorems are applied for a κ with κ(e5) ≡ diag(1, 0) mod 5 (Buzzard fixes
  κ arbitrarily, p. 2), add that α ↦ α(E₂₂) is natural in S, and obtain the local lift from the
  printed torsor: étale locally a section Q is a matrix with zero first row and nonzero second
  row, which completes to an invertible matrix.
* **B-6.** Use the 2021 wording ("relatively ample over S") of Prop. 1.3.2.15 with base X. Cover
  N = 0 (then X is affine and O_X is ample). 0C4K needs O_X(1) ample relative to Spec ℤ[1/30],
  which 01VT gives. The polarization convention stays a convention.

## 5. What the readings do not establish

* **Copies.** Buzzard was read in the author's preprint and Milne 1986 in the author's retyped
  edition; the journal text and the 1986 printing were not read. Lan's thesis and its revision and
  Milne's 2008 notes are unrefereed; they carry only supporting steps.
* **Printed without proof.** Buzzard's representability sentence (U2) and his uniqueness of the
  polarization in characteristic p (U6, U7).
* **Convention.** Buzzard's polarization over a base (U7).
* **Proof scope.** Milne's proof of Cor. 20.2(a) goes through Prop. 20.1, stated for a connected
  base (U5); the statement has no such hypothesis.
* **Compilation.** The readers did not build the Lean; the build and the discharge check are
  recorded on the pull request.

## 6. Effect on the board

Proposed, for the maintainer:

* `milneProp207At3`, `milneProp207At5`, `milneTorsionCount3`: direct instances, MINOR caveats only;
  candidates for LEAF under the 2026-11-26 ruling.
* `milneZeroPreservingHomLN`: the statement is a special case of the printed one; one MAJOR on the
  printed proof's scope. The maintainer's call.
* `buzzardThm21Cor23V15`, `buzzardFrameRepTorsor5`, `serreRigidityLevel3`,
  `projectiveFalseEllipticCurve`: remain consequences (GLUE). Their unprinted steps are checked and
  repaired above; `projectiveFalseEllipticCurve` also rests on the polarization convention.

## 7. Addendum: unit U8, `MilneRem84` and `GeomCard5`

A follow-up contribution (#215, folded into this pull request) proves `BuzzardFrameRepTorsor 5` in Lean from `MilneProp207 5` and
`GeomCard5` (`buzzardFrameRepTorsor5_of_milne`), and both counts `GeomCard3` and `GeomCard5` from
`MilneRem84` (`geomCard3_of_rem84`, `geomCard5_of_rem84`). Its new input, `MilneRem84`, was read
the same way as U1 to U7: three independent lenses on three model families, from the page images
of the hashed copies above, with every quote checked mechanically.

| Unit | Lean | Print | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- | --- | --- |
| U8 | `MilneRem84`, `GeomCard5` (Defs.lean at `034e0cedd3de0e5a935bcf8ead74044524a0850c`, SHA-256 `09201b4da9a1a55331fc668cbb104577f6f15b153f5a727aaf2900281ecc51b6`) | Milne 1986 Thm 8.2 (p. 13), Rem. 8.4 (p. 14), §20 (p. 42) | FWC, MINOR | FAITHFUL | FWC, MINOR |

Rem. 8.4, p. 14: "If k is separably algebraically closed and n is not divisible by its
characteristic, then the theorem says that the kernel A_n(k) of n : A(k) → A(k) has n^{2g}
elements." `MilneRem84` is its instance at g = 2 on the geometric fibres of an `FEC` over a
ℤ[1/30]-scheme, for every n with `(n : k) ≠ 0`, which is the printed hypothesis (n > 0 from
Thm 8.2, and n not divisible by the characteristic); `x ^ n = 1` in the group of k-points of the
fibre is the kernel A_n(k). `GeomCard5` is the instance n = 5. The caveats are MINOR and concern
the docstring: it should also cite Thm 8.2, which Rem. 8.4 refers to, and the dimension g = 2
comes from the `FEC` field `SmoothOfRelativeDimension 2`, not from p. 42, which supplies only that
geometric fibres are abelian varieties. All 42 source quotes and 46 Lean quotes were found; one,
the Milne 2008 Rem. 7.3 display "A_n(k) ≝ Ker(n : A(k) → A(k)) has order n^{2g}", whose text layer
reads "An.k/ dfD Ker.nW A.k/ ! A.k// has order n2g", was confirmed by hand.

Both docstring fixes were applied after the reading, comments only, at commit
`7c408638d7e5ed45abc03bcb40a216809e4b5a39` (Defs.lean SHA-256
`0f96770c343ae739d48830dfb60127f324041d9840d07a371b211448abf266e1`; the code is identical after
stripping comments). The Thm 8.2 quotation added there matches p. 13 of the retyped edition.

Effect (folded in this pull request at the owner's request): `milneTorsionCount3` and
`buzzardFrameRepTorsor5` leave the board and one row, `milneTorsionCount` (`MilneRem84`), enters,
so the count is 28 rather than 29. The unit U2 reading (Buzzard's sentence printed without proof)
is no longer relied on. In section 6, `milneTorsionCount` takes the place of `milneTorsionCount3`
among the LEAF candidates, and `buzzardFrameRepTorsor5` leaves the consequence rows.

## 8. Addendum: units U9 and U10, `BuzzardLemma22Full5` and `MilneThm125Pts`

A further contribution (#222) proves, in Lean, the rigidity statement the construction uses on
geometric fibres over ℤ[1/30] (`SerreRigidityFibreZ30`) from two printed statements, so that
`SerreRigidityLevel3'`, a consequence row resting on Buzzard's principal polarization (steps B-2
and B-3), is no longer an input. The proof: θ preserves the zero section, so it is a homomorphism
(`ZeroPreservingIsHomLN`); a generator of the 5-torsion has a finite orbit under θ, so some power
θ^m fixes it, and `BuzzardLemma22Full5` gives θ^m = 1; an elementary 3-adic argument on
A[3^n](k) ≅ (ℤ/3^n)^4 (from `MilneRem84`) shows θ is the identity on all 3-power torsion; and
`MilneThm125Pts` gives θ = 1. The two new inputs were read the same way as U1 to U8: three
independent lenses on three model families, from the page images of the hashed copies in
section 1, with every quote checked mechanically.

| Unit | Lean | Print | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- | --- | --- |
| U9 | `BuzzardLemma22Full5` | Buzzard Lemma 2.2 at N = 5 (preprint p. 6), with Def. 1.1 (p. 3) and the V₁(N)-structures (pp. 4-6) | FWC, MINOR | FWC, MAJOR | FWC, MAJOR |
| U10 | `MilneThm125Pts` | Milne 1986 Thm 12.5 (p. 21), with Rem. 8.4 (p. 14) and Cor. 2.4 (p. 3) | FAITHFUL, MINOR | FWC, MINOR | FAITHFUL |

Lean: `SerreRigidityZ30/Leaves.lean` at `094b793426ed5eb2d10be6b100d47be2ab2f2e45` (SHA-256
`976318d65cb1abdb41747ad284ae3bc8b268128d8d65e62ce37e5beea32020a6`), as read.

**U9.** Lemma 2.2, p. 6: "Let N ≥ 4 be an integer prime to d, and let k be an algebraically closed
field of either characteristic 0 or of characteristic p prime to Nd. Let (A/k, i) be a false
elliptic curve over k, and let α be a V1(N)-structure on A/k. Then the only automorphism of
(A/k, i) which fixes α is the identity." The Lean statement takes N = 5 (at least 4 and prime to
d = 6), k algebraically closed with (30 : k) ≠ 0, ι injective (Buzzard's definition), θ a group
automorphism commuting with ι, and a point P such that x ↦ ι(x)P is a bijection from O/5O onto
the 5-torsion; if θ fixes P, then θ = 1. No reader found a mismatch. The two MAJOR caveats were
about the docstring: it did not say why the bijection on k-points is an isomorphism of k-schemes,
as Def. 1.1 asks (A[5] is finite étale because 5 is invertible, Milne 1986 Prop. 20.7, hence
constant over the algebraically closed k), and it did not verify Buzzard's standing hypotheses
for `O` (B = (2, −3)_ℚ indefinite and non-split with d = 6; `O` maximal by Voight Thm 15.5.5).
The red team also noted that the leaf is Lemma 2.2 applied to the V₁(5)-structure generated by
the full level-5 structure x ↦ ι(x)P, so its hypothesis is weaker than "fixes α" only in form:
θ fixing P gives θβ = β. Both docstring points were then added, comments only, at
`27bbe32ff4008df1f3a3fc065af8ba9cb844d8f6` (Leaves.lean SHA-256
`df73487256a4c874a094fe195f1a8162dc8173c71210cedd2f7a28de36eb1a04`; the code is identical after
stripping comments).

**U10.** Thm 12.5, p. 21: "For all abelian varieties A and B, Hom(A,B) is a free Z-module of
finite rank ≤ 4 dim A dim B; for each prime l ≠ char(k), the natural map Z_l ⊗ Hom(A,B) →
Hom(T_l A, T_l B) is injective with torsion-free cokernel." The Lean statement: over an
algebraically closed k, two endomorphisms of a false elliptic curve that agree on every point of
l-power order, for a prime l ≠ char k, are equal. All three readers confirmed the derivation uses
only the printed statement: f − g vanishes on every A_{l^n}(k), so T_l(f − g) = 0 (T_l A as in
Rem. 8.4, p. 14); injectivity gives 1 ⊗ (f − g) = 0; End(A) is free (printed in the same
theorem), so f = g; the difference is taken in the commutative End(A) (Cor. 2.4, p. 3). The
MINOR caveats were citations (Rem. 8.4; the exact commutativity reference), added in the same
comment-only edition.

All 109 source quotes and 67 Lean quotes of U9 and U10 were found in the text layers and the Lean
files; five, which join separated passages with ellipses or carry LaTeX markup, were confirmed by
hand (Buzzard p. 3 Def. 1.1; p. 4 the action of (O_D ⊗ Z/MZ)^× and the definition of u_M and
V₁(M); Voight p. 234 the discriminant).

Effect, if the contribution is folded: `serreRigidityLevel3` leaves the board, and two rows enter,
`buzzardLemma22Full5` and `milneThm125Pts`, both direct instances of single printed statements
(after the stated identifications), candidates for LEAF under the 2026-11-26 rulings.

## 9. Addendum: unit U11, `BuzzardXDV15Lit`

A further contribution (#225) replaces the consequence input `BuzzardThm21Cor23V15'` (unit U1,
which rested on the unprinted dictionary B-5 between Buzzard's level structures and the
generator-encoded `V15` record) by Buzzard's Thm 2.1 with Cor. 2.3 at U = V₁(5), stated with his
own definitions, and proves `BuzzardThm21Cor23V15'` from it in Lean (with `MilneProp207 5` and
`GeomCard5`, both already inputs). The leaf, `XDV15.BuzzardXDV15Lit`, uses:
- literal full level-5 structures (`LitFrame`): O-linear isomorphisms (O_D ⊗ ℤ/5ℤ)_T ≅ A[5]_T of
  T-schemes, recorded by their restrictions to the copies of T (Def. 1.1, p. 3);
- the left action α ↦ α ∘ r_δ (pp. 3-4), the group H = κ⁻¹{(a b; 0 1)} ⊂ (O/5O)^× for a fixed
  κ (`kappa5`, built from matrix units), the orbit spaces H\F_{A/S,5}(T) and their étale
  sheafification on S-schemes (p. 4), level structures as elements of F_{A/S,H}(S) (Def. 1.2);
- the morphisms of X^D(U) (p. 5) and Thm 2.1 with Cor. 2.3 in fine-moduli form (a universal
  object, unique base maps, unique comparison maps); "algebraic stack" and "regular" are dropped,
  and "projective" is a closed immersion into ℙ^N over ℤ[1/30] (EGA II (5.5.4)(ii)).

It was read like U1 to U10: three lenses on three model families, from page images of hashed
copies (Buzzard's preprint as in section 1, and EGA II, Publ. Math. IHÉS 8 (1961), open-access
copy, SHA-256 111834efffe9e90d068389d418f08925a82b4a54ae2957f080712d4180e032eb, pp. 103-105).

| Unit | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- |
| U11 `BuzzardXDV15Lit` | FWC, MINOR | FWC, MAJOR | FWC, MAJOR |

Lean as read: `BuzzardXDV15/Leaf.lean` at `7d89d72022503077a6357b3ac7bc2117567b0e33` (SHA-256
`35606160239543302d6147340321c243cdfc96356df0cfb9625a282108b41ab5`), with `LitFrames.lean`
(`8e36bf5c2d9d0f05e3f91e731b72f13286e5253ce9c13821523e99911a7d7073`) and `Kappa5.lean`
(`d463db48e86f60e75d78432b8404567c08f55a049c5678cf512acbd6a0e2ac14`).

No reader found a mismatch. The two MAJOR findings were unstated steps:
- **Comparison maps** (red team). Buzzard's first two bullets ask that A → B_S be an isomorphism
  compatible with i; the leaf asks for a cartesian square with an O-linear h and no separate
  homomorphism condition. They agree: O-linearity at a = 0 makes h preserve the zero section, and
  a zero-preserving morphism of abelian schemes is a homomorphism (Milne 1986 Cor. 20.2(a),
  p. 43, stated in §20 for abelian schemes over any scheme S; Milne proves it through the rigidity
  of Prop. 20.1, and a proof over an arbitrary base is in Mumford's GIT, Cor. 6.4, not read here).
  So the uniqueness clauses quantify over exactly Buzzard's morphisms.
- **The empty base** (skeptic). Buzzard's i is injective, which excludes S = ∅, while `FEC`
  admits the empty curve; over ∅ every clause of the leaf holds trivially, so the leaf is not
  stronger than the print.

The MINOR findings: the docstring's "Buzzard fixes his isomorphism κ arbitrarily" paraphrased
"Fix once and for all an isomorphism κ" (p. 2), and its lifting argument for `kappa5` omitted two
steps (an automorphism of M₂(F₅) is F₅-linear, hence inner; extend the lift by the identity at the
other primes of R = ∏_{p∤6} ℤ_p); a header said "S-schemes" for "T-schemes"; the projectivity
encoding should cite EGA II (5.5.4)(ii) with the ampleness of O_Y on an affine scheme. All three
readers confirmed the remaining identifications: `LitFrame` is Def. 1.1; the action is Buzzard's
left action; `V15Group` is the image of V₁(5) (u₅ is surjective) and V₁(5) satisfies (i)-(iii)
with M_U = 5; `LevelPreLit` is the étale sheafification of the orbit presheaf; `LevelFibreLit`
expresses the third bullet, with ψ determined by its constraint; the fine-moduli form is "the
stack associated to a scheme" together with the absence of non-trivial automorphisms; dropping
"algebraic stack" and "regular" only weakens the statement.

All findings were addressed in the docstrings, comments only, at
`ec7ac6e020c45b9701b5f17bd71beed4362b837f` (`Leaf.lean` SHA-256
`ff2fecb0cb62f510b8549c3a882a2a189522032df5e8f06f518fcec1d7fa1865`, `LitFrames.lean` SHA-256
`7744ed08e05a9a8a92db489b8576f4f618c2882e786e3ffe67abae7409254d63`; the code is identical after
stripping comments).

All 91 source quotes and 79 Lean quotes were found in the text layers and the Lean files; one,
"(i) det(U) = Ẑ×" (Buzzard p. 4, where the text layer renders the hat as "bZ"), was confirmed by
hand.

Effect, if folded: `buzzardThm21Cor23V15` (a consequence row) is replaced by
`buzzardXDV15Lit`, a direct instance of Buzzard's Thm 2.1 with Cor. 2.3 after the stated
identifications, with no new inputs and the count unchanged.

## 10. Addendum: unit U12, `EGAIV17_5_7`

A further contribution (#226) proves, in Lean, that every local ring of the level-V₁(5) moduli
scheme is an integrally closed domain, and that the ring of every affine open is a finite product
of integrally closed domains, from one printed statement: EGA IV₄, Prop. (17.5.7), in its
"intégralement clos" case, in the direction from the base to the source, for a smooth morphism.
The base Spec ℤ[1/30] is handled in Lean (localizations of ℤ). It is the normality input for the
route to the projectivity of the universal false elliptic curve through Raynaud, *Faisceaux amples
sur les schémas en groupes*, Thm XI 1.4, whose text has not been read yet.

Sources read: EGA IV₄, Publ. Math. IHÉS 32 (1967), open-access copy, SHA-256
b4277fb99c6edf8feec5b01f54368e4b8521bcd52871316c0edf6ff4ae69389e, pp. 56-59, 61, 62, 70; EGA IV₂,
Publ. Math. IHÉS 24 (1965), SHA-256 c3e960aa1c5c37046e8892d8a3cac098e2738164136b5cdaa5d5d893f89931da,
pp. 108, 133, 143; EGA I, Publ. Math. IHÉS 4 (1960), SHA-256
9aba23020217535977e279bdd06a0413f48da703086865ba4c00766c85df4ae6, p. 37; and kernel printouts, at
the pinned Mathlib, of `Smooth`, `Algebra.Smooth`, `Algebra.FormallySmooth` with its lifting
criterion, and `IsIntegrallyClosed`.

| Unit | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- |
| U12 `EGAIV17_5_7` | FWC, MINOR | FAITHFUL, MINOR | FWC, MINOR |

Lean as read: `SmoothNormal/Normal.lean` at `b11a545b20832b0ff2dd9153aa3762be2e841011` (SHA-256
`f824c485f79e8d6f2d42b13c342e6e1020ea8e1f1d545581e515fe860af19e2a`).

Prop. (17.5.7), p. 70: "Soit f : X → Y un morphisme localement de présentation finie, lisse en un
point x ∈ X; posons y = f(x). Alors, pour que l'anneau 𝒪_{X,x} soit réduit (resp. intégralement
clos, resp. géométriquement unibranche), il faut et il suffit que 𝒪_{Y,y} le soit." The Lean
statement: for f smooth (Mathlib's `Smooth`) and every point x, if the local ring at f(x) is an
integrally closed domain, so is the local ring at x. All three readers found it a direct
instance, weaker than the print: one of three cases, one of two directions, smoothness at every
point instead of at x. Mathlib's `Smooth` gives EGA's hypotheses: locally of finite presentation
by instance, and formally smooth because on affine opens the ring maps are smooth, hence have the
lifting property along nilpotent ideals (a theorem in Mathlib, whose definition of formal
smoothness is cotangent-theoretic), which is EGA's (17.1.1) for affine schemes by Remark
(17.1.2)(i), and formal smoothness is local (17.1.6); so f is lisse (17.3.1) at every point
(17.3.7). "Intégralement clos" for a local ring includes "intègre" in EGA's usage, Bourbaki's
convention: EGA 0_I (4.1.4) defines normal ring sheaves by "un anneau intègre et intégralement
clos", (5.13.5) defines normal rings the same way, and the proof of (5.8.6), p. 108, reads "X
normal" as "𝒪_x est un anneau local noethérien intégralement clos" and then uses that 𝒪_x is
intègre. The Lean asks for `IsDomain` and `IsIntegrallyClosed` together, which is needed since
Mathlib's `IsIntegrallyClosed` alone does not imply domain.

The MINOR findings were all in the docstring: the quotation was not verbatim (O_x for 𝒪_{X,x},
a comma for the semicolon), the formal-smoothness step was not argued, and Bourbaki's definition
itself is not in the kit. The first two were fixed, comments only, at
`8a45b60031f9e6cdaac0ca2ee5bfd42c3013455a` (`Normal.lean` SHA-256
`3f037a1ad46d80750e4e0bd46cbb340ea76a77485b0dd208a862d3531d4e933f`; the code is identical after
stripping comments).

All 84 source quotes and 64 Lean quotes were found; three quotes that the skeptic took from pages
of the EGA IV₄ copy outside the kit's page list (p. 140 and the errata, pp. 352 and 355) were found
by an exact search of the whole copy.

## 11. Addendum: unit U13, `RaynaudLNM119Normal`

A further contribution (stacked on #226) replaces the input `ProjectiveFEC` (a consequence row resting
on Buzzard's polarization, Lan's thesis and the Stacks Project through step B-6) by a statement printed
in M. Raynaud, *Faisceaux amples sur les schémas en groupes et les espaces homogènes*, Lecture Notes in
Math. 119, Springer (1970), and proves in Lean (`locProjNormal_of_raynaud`) the form the construction
uses: finite subsets of the universal false elliptic curve lie in affine opens, through closed
immersions into projective space over the affine opens of the moduli curve, whose rings are noetherian
and normal by unit U12. The leaf, `SmoothNormal.RaynaudLNM119Normal`: for every noetherian ring R whose
localizations at primes are integrally closed domains, every false elliptic curve over Spec R has a
closed immersion into some P^N_R over R.

Sources read: the publisher's free preview of Ch. XI (pp. 159-160; SHA-256
3263d919ad13c3a777a2b0ffeb8b73ceafdc2a4ae109339170afa564f0fd9960) and of Ch. XII (pp. 185-186; SHA-256
4d4926d534b86997d761054c0f7d03d9656fe7d63bb6aaa9f3f57b64f618423a); the chapter-opening pages carry no
printed number, which is read from "- 160 -" and "- 186 -" on the following pages. The page on which
Théorème XI 1.4 itself is printed was not available and was not read. Also EGA II (Publ. Math. IHÉS 8,
1961; SHA-256 111834efffe9e90d068389d418f08925a82b4a54ae2957f080712d4180e032eb), pp. 71, 94, 103-105;
EGA I, p. 37; EGA IV₂, p. 133; Milne 1986, p. 42 (copies as in sections 1 and 10).

p. 159, the opening of Ch. XI, §1: "Soient S un schéma normal, G un S-schéma en groupes lisse, à fibres
connexes. Nous savons que G est localement quasi-projectif sur S (VI 2.4), mais dans deux cas
importants on peut même affirmer que G est globalement quasi-projectif sur S : en effet, si les fibres
maximales de G sont affines, on a vu que G était quasi-affine sur S (VII 2.2) ; d'autre part, si G est
un S-schéma abélien, Grothendieck a montré que G était projectif sur S (cf. XI 1.4 ci-dessous)". p. 185
recalls it: "on a vu également (XI 1.4) que A est projectif sur S si S est intègre et géométriquement
unibranche".

| Unit | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- |
| U13 `RaynaudLNM119Normal` | FWC, MINOR | FWC, MINOR | FWC, MAJOR |

Lean as read: `SmoothNormal/Raynaud.lean`, SHA-256
`f8082b5d0198b1438b5f5f2eb9134e57ea37317a41fe2c242c63ad6e23aabe9f`, with `IsNormalNoeth`
(`SmoothNormal/Normal.lean`), `PNR` and `PNR.toSpec` (`SmoothNormal/ProjectiveGlue.lean`),
`LocProjNormal` (`SmoothNormal/Projective.lean`) and `FEC`. No reader found a mismatch.

The points the readers settled:
- **Global, not local.** p. 159 sets the global statement against the local quasi-projectivity of
  VI 2.4; "projectif sur S" is the global notion, which is what the leaf asks.
- **Normal.** `IsNormalNoeth` is EGA's normality of Spec R (0_I (4.1.4), IV₂ (5.13.5)) plus
  noetherian, which only weakens the leaf. Spec R may be disconnected: p. 159 has no integrality
  hypothesis; p. 185's form (integral, geometrically unibranch) covers the leaf component by component,
  since a noetherian normal ring is a finite product of normal domains (IV₂ (5.13.5)), a normal local
  domain is geometrically unibranch (background), and immersions over the components glue
  (EGA II (5.5.5)-(5.5.6)).
- **Abelian scheme.** `FEC` (proper, smooth of relative dimension 2, a group, geometrically connected,
  with an O-action that plays no part) is an abelian scheme in Milne's sense (p. 42).
- **"Projectif".** In EGA II's sense ((5.5.1)-(5.5.2)), over the affine base, (5.1.1)-(5.1.2) c') and
  (5.5.4)(ii) give a closed subscheme of some P^r over the base, and P^r = P(O^{r+1}) = Proj of the
  polynomial ring in total degree ((4.1.1)) is `PNR`. The red team's first MAJOR was that Raynaud's
  "projectif" is not defined on the pages read and p. 185 passes from an S-ample sheaf to "projectif":
  under that reading the conclusion still follows, through (5.5.3)(ii) (proper and quasi-projective over
  a quasi-compact base is projective) or (5.5.4)(i) (proper with a relatively very ample sheaf, over a
  locally noetherian base). Its second MAJOR was the disconnected base and the unread XI 1.4, as above.
  Both were docstring bridges.
- **Nothing stronger.** One closed immersion over the whole base, for each given family; the empty base
  is trivial.

The MINOR findings were wording: "proved there as XI 1.4" for "attributed to Grothendieck, cf. XI 1.4";
"connected fibres" for Milne's "geometric fibres … connected"; the missing page-number and edition
notes; and the uncited identification of P^r with `PNR`. All were addressed, comments only, in the
edition with SHA-256 `050fae3d9619b753385bc8ec016293f2ce9a030099d153033efe90bd85153621` (the code is
identical after stripping comments).

All 100 source quotes and 62 Lean quotes were found; the Raynaud quotes are matched against a poor OCR
text layer, and the three that fell below the matching threshold ("Alors L est S-ample dans chacun des
cas suivants", twice, and the heading "2.- Exemple d'un schéma abélien sur une base locale intègre de
dimension 1, qui n'est pas projectif") were confirmed by hand on the page images. One red-team run
stopped before finishing its quote list (it quoted long passages) and was rerun with short quotes; the
rerun is the reading recorded here.

Whether a statement printed in a Lecture Notes monograph, in the volume that proves it, counts as a
published source is the maintainer's ruling.

Effect, if folded: `projectiveFalseEllipticCurve` (consequence) leaves; `egaIV1757SmoothNormal`
(unit U12) and `raynaudLNM119Normal` (this unit) enter; count +1; y3FullThreeRepZ30 is then
`Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud` of nine rows, each a printed statement or
a direct instance of one.

**Later (2026-11-29): the copy is withdrawn.** The preview pages read above (Ch. XI, SHA-256 3263d919…; Ch. XII,
SHA-256 4d4926d5…) were fetched from a host whose robots rules disallow the AI agents. Under the source-access
decision of 2026-11-29 they are no longer cited, and since LNM 119 is not openly licensed the row's rating reverts to
GLUE in both counts until a lawful copy is read. A custody search found none: GDZ has no copy of the volume;
Étesse, Ann. Sci. ENS 35 (2002), p. 599, cites XI 1.4 by number but applies it only over smooth bases of finite type
over a field; Moret-Bailly, Astérisque 129 (numdam), II.3.3 and VI.3.1 suggest a derivation over a normal noetherian
base that is not printed as such, and VI.3.1 itself cites Raynaud XI 1.13. The readings above stay as records.

**Substitute search at the one-level standard (2026-11-30).** The row stays GLUE. It uses Raynaud, LNM 119, Ch. XI, Thm 1.4 (credited to Grothendieck): an abelian scheme over a normal base is projective, with no polarization given, applied at S = Spec R with R noetherian and normal. Moret-Bailly, Pinceaux de variétés abéliennes (Astérisque 129, 1985), states no projectivity result: VI.2.1 (p. 134) and VI.3.1 (p. 141) only cite Raynaud VIII.2 and XI 1.13, and its symmetric-extension theorem over normal bases (II.3.3(ii), p. 53) also rests on XI 1.13; only the extension over a regular base (II.3.2.2(ii) and 3.2.3(ii), p. 51) cites EGA IV 21.13.9–10 alone. Murre, Séminaire Bourbaki exp. 294 (1965), prints the theorem on p. 258 for a normal variety, with a one-paragraph argument. Three lenses rate it GLUE: the key step "one shows that for a normal S such a rational section is a section" is announced; Thm 4 gives only "some indications for the proof" (the openness of NS_{A/S} and the formal properness are not proved); and a normal variety does not reach normal noetherian rings over ℤ[1/30]. A Lean route would have to supply Murre's three announced steps: the extension of the rational section to a section over a normal base, the openness of NS_{A/S}, and the formal-properness step.

## 12. Addendum: the Deligne row, units U14-U18

The open row `Y3Hodge.DeligneCanonicalModelY3EveryPrint` (Shimura's Main Theorem I for Y₃, stated for every witness of
the polarization-free fine moduli problem `Y3Fix.R1fpPropsAbP`) is reduced by a further contribution
(`DelignePrintShaped/`) to four print-shaped statements and one labelled GLUE:

- T2a `DelignePS.VoightQMComplexModuliPrint`: the complex moduli of QM abelian surfaces in lattice form, at level 1
  (Voight, *Quaternion Algebras*, §43.6: 43.6.12, Main Theorem 43.6.14, Proposition 43.6.28);
- T2b `DelignePS.CornutVatsalCMReciprocityPrint`: Shimura's canonical model at level K₃, its complex points and the
  reciprocity law at CM points (Cornut-Vatsal, Doc. Math. 10 (2005), §3.1.1, Lemmas 3.7 and 3.11);
- T2c `DelignePS.BoutotCarayolModuliPrint`: the moduli ℚ-scheme of the polarization-free problem at level U(3) and
  its complex points (Boutot-Carayol, Astérisque 196-197 (1991), Ch. III, §§0-1);
- T2c′ `DelignePS.BoutotCarayolPolarizationPrint`: the principal *-polarization of a complex QM surface
  (Boutot-Carayol, Prop. (1.5));
- W-a `DelignePS.FineModuliCanonicalModelGlue`, GLUE: the fine moduli ℚ-scheme at K₃ with its moduli uniformization is
  Shimura's canonical model. No legally readable refereed print read for this row states it.

The row is proved in Lean from T2a, T2b and W-a; the moduli clauses from T2a, T2c′ and the existing textbook field
`GAGAMorphism`.

Sources read: Voight, the author's corrected edition v1.0.7u (SHA-256
a9316b834dbd500c52cd3a981c3205c9f4145b217042b213d23f696aee84b0f0), pp. 796-811, which states that it differs from the
printed edition (errata fixed, addenda, pages and numbering slightly different), compared with the version of record
(open access, CC BY-NC 4.0; SHA-256 f6c56f6ca7b4bee139b88865a3cf045f899da59d0217618c4dc81daf19ef1ad4), fetched on
2026-11-29 from archive.org (item quaternion-algebras, uploaded by a private account, byte-identical to the publisher's
file; archive.org's robots.txt allows the fetch); in Ch. 43 the print's pages run about 14 higher;
Cornut-Vatsal, the EMS Press open-access copy (47ff862cffc6980c79a63ef041762397dcdf5b71155ce4d7d09d65e16507b109),
pp. 263, 291-302; Boutot-Carayol, numdam's scan of the volume (2a9aa0b0a046cb37e4d6b6ccc06dfaa00f10d90223ac9d2cb94918d069295119),
pp. 1-2, 45, 125-132. Lean read with kernel printouts of every constant used (`#print` with docstrings on the built
world; SHA-256 b74221a0…586e and 42511a3e…5cc2) and a printout fixing the Artin map's normalization (913b1b0b…77ca).

Comparison of the version of record with the author's edition (2026-11-29): every item below carries the same number
and the same statement in both copies, typography aside. The version of record's series and copyright pages identify
Graduate Texts in Mathematics 288 (Springer, 2021), ISBN 978-3-030-56692-0 (eBook ISBN 978-3-030-56694-4),
DOI 10.1007/978-3-030-56694-4, open access under CC BY-NC 4.0.

| Item | Version of record, page | Author's edition, page |
| --- | --- | --- |
| Theorem 43.4.6 | 810 | 796 |
| 43.6.12 | 819 | 805 |
| Main Theorem 43.6.14 | 819 | 805 |
| Lemma 43.6.16 | 819 | 806 |
| Remark 43.6.27 | 821 | 808 |
| Proposition 43.6.28 | 822 | 808 |

The one difference found lies outside the statements: the proof of Proposition 43.6.28 cites Exercise 7.6 in the version
of record and Exercise 7.3 in the author's edition. The version-of-record locators of the T2a docstring
(`DelignePrintShaped/Prints.lean`) match: the setting of §43.6 on p. 817, 43.6.12 and 43.6.14 on p. 819, the proof on
pp. 819-823 with the injectivity argument on p. 823, Remark 43.6.27 on p. 821, Proposition 43.6.28 on p. 822.

| Unit | Statement | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- | --- |
| U14 | T2a, first edition | FWC, MAJOR | FWC, MAJOR | FWC, MAJOR |
| U15 | T2b | FWC, MINOR | FWC, MAJOR (resolved) | FWC, MINOR |
| U16 | T2c | FWC, MINOR | FWC, MAJOR | FWC, MAJOR |
| U17 | T2a, second edition, with `HasPrincipalRiemannMu` | FWC, MINOR | FWC, MAJOR (Voight's proof) | FWC, MINOR |
| U18 | T2c′ | FWC, MINOR | FWC, MAJOR | FWC, MINOR |

No reader found a mismatch. What the readings settled:

- **U14, T2a clause (ii).** The first edition said that every complex abelian surface with an action of 𝒪 has a
  period, with no polarization. That is stronger than Proposition 43.6.28, which assumes a principally polarized
  QM surface; the only printed bridge, Remark 43.6.27, rests on Lemma 43.6.23, proved for A_τ only. All three
  readers found it. The clause was changed in code: it now takes 43.6.28's hypothesis (`HasPrincipalRiemannMu`), and
  the polarization is supplied by T2c′. U17 confirmed that the predicate is Voight's "principally polarized, with
  Rosati involution compatible with μ" (Definitions 43.4.9, 43.4.14, 43.4.16, 43.6.9, (43.6.10)), that n and the
  lattice are forced by integrality and positivity, and that clause (ii) is now a direct instance of 43.6.28. The
  skeptic's MAJOR in U17 concerns Voight's own proof: its half-plane step cites Lemma 43.4.17, which normalizes a
  period matrix and not the O-generator; a unit of norm −1 (43.7.1) repairs it, and the printed statement is
  unaffected.
- **U15, the reciprocity normalization.** Cornut-Vatsal's rec_K sends uniformizers to geometric Frobenius (§3.2.4);
  the kernel's `ArtinCondC` uses Tau Ceti's idele class Artin map, which kernel theorems
  (`of_ideleClassArtinMap`, `globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt`, standard axioms) show sends prime
  idele classes to arithmetic Frobenius. So σ = rec_K(λ) is `ArtinCondC κ σ λ⁻¹`, as written. The skeptic's MAJOR
  (normalization not shown in the first printout) was resolved by that printout. ε and δ are existential, so a sign
  slip would not have falsified the statement. The holomorphic identification of X with ℍ^± is CV's Remark 3.15
  (p. 301); the level-H forms are CV's own (pp. 295, 300, 302).
- **U16, T2c.** Properness and smoothness over ℚ come from §1.4's second sentence (the integral model, on its
  generic fibre). III.0.1, Theorem 1.1, 1.2, 1.3 and 1.4 are stated with citations ([De], [Mi], [Gi], [Bo]), not
  proved in the article; only Proposition 1.5 is proved there. The comparison of the kernel's `LevelPrint` with BC's
  ν, the identification of the moduli ℚ-scheme's complex points with S_U(ℂ) (Yoneda through Theorem 1.1), and
  holomorphy are background steps.
- **U18, T2c′.** μ = 2j + ij is an admissible choice of BC's t (t ∈ 𝒪_Δ, t² = −δ); the proof of (1.5) uses only
  that t is a unit at ℓ ∤ δ and a uniformizer at ℓ | δ (Sous-lemme 1.7 and the Remarque), which μ satisfies. In the
  article the existence of a *-polarization up to ℚ^× is cited; principality is proved in sketch.

Every finding was addressed in the editions that followed: the code change to T2a clause (ii) and the new T2c′ in the
second edition (SHA-256 3b1d7cc895916df4316b14a3e281bc6366e398655e7d403ce058cf681b7f524d), the docstring findings of
U17 and U18 in the third, comment-only (2d4fda888397d3a3d12869f56ee6b6295cfab4e6e032d9bb4dd5ae7d9b181055; the code is
identical to the second edition's after stripping comments).

Quote checks: 449 source quotes and 430 Lean quotes over the fifteen readings. All Lean quotes were found. The source
quotes not matched against the text layer were formula renderings and OCR-garbled lines, of which those relied on
were confirmed by hand on the page images (Λ_τ and E_τ on Voight p. 805, the computation (43.6.29) on p. 809, the
formula for S_U(ℂ) and Δ*(R) on BC p. 125, the level-H diagram on CV p. 300), and six quotes from CV pp. 295, 301 and
302, found in the PDF's text.

Board effect. The row `deligneCanonicalModelY3EveryPrint` is discharged by
`DelignePS.deligneCanonicalModelY3EveryPrint_of_prints`, which still assumes T2a, T2b and W-a (`#discharges` on main
43c4d0da with the contribution's files). T2c and T2c′ are not inputs to it: they carry the moduli clauses of the
bridge to the level-three classification (`LevelOnto`), and enter the board only if a later fold uses them. A fold
replaces the row by T2a and T2b (published, pending the maintainer's rating) and W-a (GLUE): count +2.

Rulings for the maintainer: Voight's *Quaternion Algebras* as a published source (a Springer GTM; the literature
lane read in the Springer print's preface, p. xi, "Special thanks to the anonymous referees for their constructive
feedback"; the author's edition read here does not carry that sentence); Cornut-Vatsal's Lemma 3.11 (a lemma of a
refereed article, printed on p. 299 after the norm computation that derives it from the reciprocity law for CM points,
"following [14] instead of [4]", §3.2.4); W-a stays GLUE until Shimura, Ann. of Math. 85 (1967), or Deligne, PSPM 33
(1979), is read. Whether Boutot-Carayol (Astérisque 196-197, a volume "issu d'un Séminaire") counts as published
matters only if T2c or T2c′ become rows.

## 13. Addendum (2026-11-28): the Deligne row by Milne's route, units U22-U24

The glue row `fineModuliCanonicalModelGlue` (W-a) and the print `cornutVatsalCMReciprocityPrint` (T2b) leave the board.
A further contribution (`DelignePrintShapedMilne/`) proves `Y3Hodge.DeligneCanonicalModelY3EveryPrint` from five
statements, on standard axioms (`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne`):

- T2a `DelignePS.VoightQMComplexModuliPrint` (section 12, units U14 and U17; unchanged);
- T2c′ `DelignePS.BoutotCarayolPolarizationPrint` (section 12, unit U18; unchanged);
- T2c″ `DelignePSMilne.BoutotCarayolRepresentabilityPrint`: Boutot-Carayol, Astérisque 196-197 (1991), III 1.4
  (p. 129), the moduli problem at `U(3) = K₃` representable over ℚ, read on field points and on families over proper
  smooth complex curves;
- M1 `DelignePSMilne.MilneShimuraFamilyPrint`: a proper smooth curve `T` over ℂ with a family of QM surfaces with
  full level-3 structure and a uniformization `ψ`, onto and holomorphic in τ, whose fibre at `ψ(z, g)` is the level
  object of `[z, g]`; from Milne, *Introduction to Shimura varieties*, Clay Math. Proc. 4 (2005), Thm 14.8 (p. 352)
  applied as on p. 354, which is Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), Rappel (4.4.3), p. 51,
  with Baily-Borel (Thm 3.12, pp. 291-292) and Prop. 3.8 (p. 290);
- M2 `DelignePSMilne.MilneCanonicalModelPrint`: Milne loc. cit. §14, the PEL paragraph (pp. 354-355), with Def. 12.8
  and (54) (p. 346): a proper smooth curve over ℚ uniformized by `B^× \ (ℍ^± × (B ⊗ 𝔸_f)^× / K₃)`, on which
  `Aut(ℂ)` acts as on the level objects, satisfies the reciprocity law at CM points.

`GAGAMorphism`, used by the moduli clauses, is proved on main (`ZInQ.Contrib.OneProof.GAGAMorphism.gagaMorphism_proof`).
The datum facts M2 needs (type C, `E(G, X) = ℚ`, positivity of `*`) are proved in Lean (`DelignePrintShapedMilne/Datum.lean`).

Sources read: Milne, the Clay volume as published (claymath.org; SHA-256
f57278711bf829491bae0e2fa510ecf0185d378fe8acc6105a7ac73878154e54), pp. 290-293, 319, 340-347, 352-355; Deligne,
*Théorie de Hodge II*, numdam (748edefb44fded8af67869abfed87062d66977d25b5d12f7d014f1810a063c3f), pp. 50-51;
Boutot-Carayol, numdam's scan of the volume (2a9aa0b0a046cb37e4d6b6ccc06dfaa00f10d90223ac9d2cb94918d069295119),
pp. 127-130. Lean read with kernel printouts of every constant used (SHA-256 475b8d9f…).

| Unit | Lean | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- | --- |
| U22 | `MilneShimuraFamilyPrint` (M1) | FWC, MINOR | FWC, MAJOR | NOT FAITHFUL, MAJOR |
| U23 | `MilneCanonicalModelPrint` (M2) | FWC, MINOR | FWC, MAJOR | FWC, MINOR |
| U24 | `BoutotCarayolRepresentabilityPrint` (T2c″) | FWC, MAJOR | FWC, MINOR | FWC, MINOR |

### 13.1 Unit U22: M1 is a consequence, not a direct instance

The three readers agree that M1 follows from the printed steps together with derived steps, and no reader found a
clause false: the red team checked each derived step and found it true (background). The red team's NOT FAITHFUL is
directed at the first edition's docstring, which called M1 "the print or weaker"; the comment-only edition calls it a
consequence and lists the derived steps:

1. properness: each `Γ_ε \ ℍ` is compact since `B` is a division algebra, and `π₀(Sh_{K₃})` is finite;
2. smoothness at `K₃`: `Γ_ε` is torsion free (for `γ ∈ Γ_ε`, `nrd(γ − 1) ∈ 9ℤ`, which no nontrivial root of unity
   satisfies) and `−1 ∉ Γ_ε`;
3. the PEL case from the Siegel outline ("The proof is similar to the Siegel case", p. 354), with the integral
   variation of Hodge structure on each component polarizable;
4. the action of `𝒪` on the family, by the full faithfulness in Hodge II 4.4.3 ("le S-schéma Hom_S(X₁, X₂) est non
   ramifié sur S, donc a mêmes sections algébriques ou holomorphes");
5. the level-3 sections: `Γ_ε` acts trivially on `Λ/3Λ`, which gives analytic sections, algebraic by Chow (Thm 3.11)
   applied to the finite étale `𝒜[3]`; the printed level condition then holds at every geometric point;
6. the fibre clause at every `(z, g)`: the reduction to a representative `(τ, u)` with `τ ∈ ℍ` and `u ∈ 𝒪̂^×`, which
   the readers took for an unprinted step (strong approximation, class number one), is a Lean theorem on main,
   `DelignePS.exists_unit_rep` (from `Y3Hodge.exists_upper` and `RayClassCFT.classNumberOneB_proof`), and the fibre of
   the family depends only on the point `[z, g] = [τ, u]`.

So M1 enters as a consequence (GLUE), on steps 1-5. Its LEAF path is a Lean proof of those steps. The edition read
is `DelignePrintShapedMilne/Prints.lean` SHA-256 cee34e61…; the comment-only edition that answers the readings is
8795a308102f19d6cad5f4600e0e0c1685937c18042af1947f7a2c4a7104e529 (code identical with comments stripped).

### 13.2 Unit U23: M2

M2 is Milne's PEL criterion in the case at hand: the reflex field is ℚ and the datum is of type C (`Datum.lean`), and
the model is read as a proper smooth curve over ℚ with a holomorphic uniformization (`UnifK3`), algebraic by Chow and
Cor. 3.16. The readers found no clause stronger than the print. Two readers checked the sign independently: with
`B^×` acting on `V = B` through right multiplication by `γ⁻¹`, `μ_x(w) = (w⁻¹, 1)` in `(κ, κ̄)` coordinates, so
`E(x) = κ(K)` and (52) gives `r_x(s) = s⁻¹`; with Milne's `art = rec⁻¹` ((51), p. 341; `rec` sends a prime element to
the Frobenius, p. 340), (54) is `CVReciprocityAt` with `(ε, δ) = (−1, true)`, which the Lean keeps existential.

The skeptic's MAJOR: the agreement hypothesis reads Milne's action on quadruples on the integral level objects through
a dictionary whose steps were unstated. The comment-only edition states them: Milne §8 with `ker¹(ℚ, B^×) = 1`; the
unique principal *-polarization (Boutot-Carayol 1.5); the lift of `η` to `η̂ : 𝒪̂ ≅ T̂(A)` (units of `𝒪₃` surject
modulo 3), two lifts differing by `K₃`; non-vacuity through strong approximation; rigidity for base change. It also
states the model steps (`ℍ⁻` through `γ = i`, `nrd i = −2`; `Γ_ε` torsion free and cocompact; a holomorphic bijection
of compact Riemann surfaces is biholomorphic) and that the PEL paragraph is an outline ("the Shimura-Taniyama theorem
shows that"), and corrects two transcriptions (`ℳ_K → M_K(ℂ)`, p. 353; "π a prime element of `O_{E_v}`", p. 340).

### 13.3 Unit U24: T2c″

T2c″ is Boutot-Carayol's 1.4 at `U(3)`, which is small enough by 1.3, read weakly: field points, base change, the
universal family, and classifying maps for families over proper smooth curves over ℚ and over ℂ. The readers found no
clause stronger than 1.4 read with its second sentence, which gives properness and smoothness (the generic fibre of
the curve over `ℤ[1/δN]`, `δ = 6`). The fidelity reader's MAJOR is the source status (stated in the print, the second
sentence cited to [Mi] and [Bo]); the maintainer ruled the volume published on 2026-11-28. The comment-only edition
quotes the second sentence for properness and smoothness and states the readings of "représentable sur ℚ" (on all
ℚ-schemes) and of `W ⊗ ℤ/3ℤ` (a constant group scheme).

Quote checks: every Lean quote was found mechanically. Source quotes containing formulas, and those from the
Boutot-Carayol scan, whose text layer is garbled, were checked by hand on the page images.

Ratings: T2c″ and M2 LEAF and T2c′ LEAF (the maintainer ruled the Clay volume and Astérisque 196-197 published on
2026-11-28, and the readings found no mismatch); M1 GLUE (a consequence).

**Re-sourcing search for M2 at the one-level standard (2026-11-30).** Since 2026-11-30 M2 (`milneCanonicalModelPrint`)
is GLUE in both columns: the cited PEL paragraph (pp. 354-355) is an outline (docs/one-proof/kinds.tsv). No published
print states and proves the row's statement.
- Deligne, *Travaux de Shimura* (Séminaire Bourbaki, exp. 389): Thm 4.21 (p. 152), "Le modèle M(Gp, h₀) construit en
  4.17 est un modèle canonique", is for the Siegel datum only, with a sketched proof. It rests on Thm 4.19
  (Shimura–Taniyama, p. 151: "On renvoie à [16] pour la démonstration") and on Mumford, Math. Ann. 181. Cor. 5.4, 5.5
  and 5.7 (pp. 155–156) give functoriality, uniqueness, and existence for subdata, with Prop. 5.3 left to the reader.
  Passing from 4.21 to the row would be a derivation (embedding the quaternionic datum into a Siegel datum at small
  level, the row's equivariance hypothesis, CM reciprocity pulled back), not a reading.
- Milne's own papers only assert the statement: Points on Shimura varieties mod p (1979), p. 172, "Moreover it is
  known that S_Q is the canonical model", with no citation; Milne–Shih, Conjugates of Shimura varieties (1982), Remark
  2.4, p. 296, pointing to Deligne's Corvallis paper; Canonical models of (mixed) Shimura varieties (1990), Example
  5.4(b), p. 339, a survey.
- Deligne's Corvallis paper has no lawful copy reachable.
- The main theorem of complex multiplication (Shimura–Taniyama) is a research theorem and is not exempt as textbook
  content, even where printed in monographs.

## 14. Addendum (2026-11-28): carayolThmAFrob against Darmon-Diamond-Taylor, units U26-U27

The row `carayolThmAFrob` (`CarayolRefold.CarayolThmAFrob`, `ZInQKernel/Contrib/OneProof/CarayolRefold.lean`) states,
for a weight-2 newform `f` of level `N` with coefficient field `K_f` a number field, a prime `ℓ` and a place `λ | ℓ`
of `K_f`, a continuous `ρ : G_ℚ → GL₂(K_{f,λ})` that is irreducible over `K_{f,λ}`, unramified at `p ∤ Nℓ` with
arithmetic Frobenius of trace `a_p` and determinant `p ψ(p)`, and of conductor exponent `v_p(N)` at every `p ≠ ℓ`
(codimension of the inertia invariants plus the integral of the upper-numbering codimensions). It was read against
Darmon-Diamond-Taylor, *Fermat's Last Theorem*, Current Developments in Mathematics 1 (1995) 1-157 (reprinted in
*Elliptic curves, modular forms & Fermat's last theorem*, International Press (1997) 2-140), Thm 3.1, in the authors'
2007 revision (McGill copy; SHA-256 254f6e29957f95219eff046c29478f5ee584615bee12c8aa8357f499c8cbe8b3; the printed
volumes' pages were not compared). Decisions R6 and R8 of 2026-11-28 (delegated; docs/DECISIONS.md) admit this copy
and this kind of reading.

Sources read: DDT 2007 revision pp. 1, 10, 26-27, 31, 33, 37, 46, 50-54, 84-87, 158-166; Pálfy, *Three remarks on
absolutely solvable groups*, Beiträge Algebra Geom. 50 (2009) 533-540, the journal's PDF from the EMIS mirror at
maths.tcd.ie (SHA-256 a78628070cbd90a820dded1eb0e418ae336eadc80a3531c58dfbbd185201ffc3), pp. 533-534 (14.4 records the copy it
replaces). Lean read at main 99177965, with
kernel printouts of every constant in the statement (SHA-256 7a62a863…), of the new subspace (SHA-256 40e99f50…), and
of the helpers it uses (SHA-256 3d71b9ca… and f2df9d55…).

| Unit | Question | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- | --- |
| U26 | the row against DDT Thm 3.1 (a)-(d), §2.1, §3.1 | FWC, MAJOR | FWC, MINOR | FWC, MAJOR |
| U27 | (A) Tau Ceti's new subspace against DDT Def. 1.21; (B) "absolutely irreducible" | FWC, MINOR | FWC, MINOR | FWC, MAJOR (A; MINOR after the follow-up printout) |
| U29 | "absolutely irreducible" re-sourced (replaces U27 item B) | FWC, MINOR | FWC, MINOR | FWC, MINOR |

### 14.1 Unit U26: no clause stronger than the print; two open points

All three readers found nothing in the row stronger than DDT 3.1 and no convention error:

- Frobenius is arithmetic on both sides: DDT's `Frob_p` "raises elements of F̄p to their pth power" (p. 50), and
  `IsArithFrob` asks `σx − x^p ∈ 𝔪_v`. Quantifying over every place `v | p` and every lift is covered by DDT pp. 51-52
  ("vary by conjugation"; the conjugacy class of `ρ(Frob p)` "is independent of the choice of vp").
- The character is `ψ_f = f.χ`, not its inverse: DDT's `⟨d⟩f(τ) = (cτ + d)^{-2} f((aτ + b)/(cτ + d))` (p. 27) and
  Tau Ceti's `diamondOpCusp` both slash by the matrix with lower-right entry `d`; `ψ_f` maps `d` to the eigenvalue of
  `⟨d⟩` (p. 84).
- Every `λ | ℓ` is reached: take DDT's `K = ℚ_ℓ` and an embedding `Q̄ → Q̄_ℓ` inducing `λ`; then `K′_f` is the
  completion `K_{f,λ}` as a topological field (p. 85: `K′_f` "contains the completion of Kf at the prime over ℓ
  determined by our choice of embeddings").
- The determinant clause, guarded by `b = p ψ(u)` in `K_f`, is equivalent to (a), since `ψ_f` takes values in `K_f^×`
  (p. 84).
- `inertiaSet` is `I_p`, `upperAbs p u` is `I_p^u` for `u > 0` (p. 51: Serre's `G^u_{Q_p}` "except that there,
  G^{-1} = G" ), and DDT's `u = −1` convention never enters. The Bochner integral is integrable because `ρ(P_p)` is
  finite (p. 54), so the clause is `m_p(ρ) = v_p(N)`, and the prime-by-prime form is equivalent to (d), "The
  conductor N(ρ) is the prime-to-ℓ-part of N", by the integrality of `m_p` and unique factorization.

The readers left two points open: (i) the definition of `TauCeti.cuspFormsNew` was not printed, and the conductor
clause depends on `Newform` being a DDT newform of level `N`; (ii) DDT's (c) is "ρ is absolutely irreducible", and
under the definition "irreducible over K̄" the row's irreducibility over `K_{f,λ}` needs a base-change argument (the
proved `CarayolDDT.irreducible_of_absIrreducible`), which the LEAF rule counts against a direct instance.

R6 proof check (pp. 86-87): (a) by argument and attribution to Shimura [Shi2], [Shi3] (the Eichler-Shimura relation,
Thm 1.29; "corollary 1.41", not read); (b) by argument (Chebotarev and `ψ(−1) = 1`); (c) by precise citation, "section
2 of [R3]" (Ribet, LNM 601); (d) by precise citation, "a deep result of Carayol [Ca1], Thm. (A)", with "this result
and the local Langlands correspondence characterize ρ|Gp". The readers split on (d) (passes the work-and-locator
check; a precise citation with a step implicit; an R6 gap); the decision of 2026-11-28 counts it as a proof by
citation for the strict reading and puts the implicit steps in the strictest residual.

### 14.2 Unit U27: both points settled

(A) `TauCeti.cuspFormsNew N k` is the Petersson orthogonal of `cuspFormsOld N k`, the span of the images of
`g ↦ g(dz)` from levels `M` with `dM | N`, `M ≠ N` (printouts). The three readers match this to Definition 1.21
(p. 31: "g(az), where g is in S2(Γ1(M)) for some M < N and aM divides N"; the new subspace is "the orthogonal
complement of the old subspace with respect to the Petersson scalar product"). The Lean pairing is conjugate-linear in
the other slot and may differ from DDT's by a positive covering factor; neither changes the orthogonal complement. A
`Newform N 2` is an eigenform away from the level, normalized `a₁ = 1`, in the new subspace; DDT's Theorem 1.22 (p. 31)
makes it an eigenform for all of `T`, so it is a DDT newform of level `N`. The first reading left the bodies of some
helpers unprinted (the source group of each level raise, the Petersson integral, the fundamental domain, the coset type);
the red team rated that gap MAJOR. A follow-up printout of those bodies (SHA-256 3d71b9ca… and f2df9d55…) closed it for
all three readers: each level raise runs from `Γ₁(M)` to `Γ₁(N)`; the pairing sums, over the left cosets of `Γ` with
the centre adjoined, the integral over the standard domain `ModularGroup.fd` of `conj(f)·g·y^k` against `dx dy / y²`
(with the inverse representatives, so the translates tile `Γ\ℍ` once, with no covering factor), which is DDT's product
up to conjugation; and the integrand of two cusp forms is integrable on `fd`, so the Bochner integral never takes its
default value (background; the tree has no lemma for it). Follow-up verdicts: fidelity, skeptic and red team all FWC,
MINOR. What stays open is minor: the reliance on DDT's Theorem 1.22 (cited in the print, not proved in Lean), and the
unprinted bodies of the Hecke and character-space operators and of `CuspForm.translate`.

(B) The definition of "absolutely irreducible" first read here, in Detinko-Flannery, was withdrawn with its copy
(see 14.4). Its replacement (unit U29) is Pálfy, p. 534: "a representation is called absolutely irreducible if it
remains irreducible over any extension field". Under this definition DDT's (c), with `ρ` valued in `GL₂(K′)` and
`K′ ≅ K_{f,λ}`, gives the row's clause as the case `E = K′` (no argument); under the other standard definition,
irreducibility over the algebraic closure, the step is the proved `irreducible_of_absIrreducible`.

### 14.3 Rating

Decisions of 2026-11-28 (delegated): (c) is read under the definition "irreducible over every extension field"
(Pálfy, Beiträge Algebra Geom. 50 (2009), p. 534), so the row is a direct instance with weakenings of DDT Thm 3.1 (a), (c), (d) with the
§3.1 set-up and §2's conductor (dropped: (b), (e)-(g) and integrality); DDT proves (d) by precise citation. Rated
published, LEAF (strict). GLUE under the strictest reading, with two residuals: Thm 3.1's number is not independently
confirmed for the printed volumes (zbMATH 0877.11035 gives no theorem numbers; Barnet-Lamb, Gee and Geraghty cite
"Theorem 2.47(b) of [DDT97]", matching the revision's numbering of §2); and the standard steps implicit in DDT's proof
of (d) (the conductor compatibility of the local Langlands correspondence; Casselman's `a(π_p) = v_p(N)`, which is not
in DDT's bibliography; the Galois conductor against the Weil-Deligne conductor). A later publication citing "[DDT],
Theorem 3.1" of the 1995 or 1997 printing clears the first residual.

Addendum (2026-11-29). The number of Theorem 3.1 in the printed volume is now recorded independently. Lilienfeldt,
Canad. Math. Bull. 66 (2023) 68-86, p. 75 (version of record), writes "[6, Theorem 3.1]" for the ℓ-adic Galois
representation attached to a weight-2 eigenform, with [6] the Current Developments in Mathematics 1995 article
(bibliography p. 86). Wake and Wang-Erickson, Adv. Math. 380 (2021) 107543, read in arXiv:1804.06400v3 (p. 16), write
"For (1)-(3) and (4a) see, for example, [DDT94, Thm. 3.1]" for clauses (a), (c), (e) and (f), with [DDT94] the same
article (bibliography p. 48). Citations of Lemmas 1.46, 4.11 and 4.17, Propositions 1.20 and 4.7, Theorem 1.22 and
Theorem 2.47(b) by further independent papers agree with the 2007 revision's numbering, and none contradicts it. Under
the journal-text decision of 2026-11-28 this clears the first residual; the printed pages were not compared. Clause
(d) is printed as "The conductor N(ρ) is the prime-to-ℓ-part of N" (p. 86 of the revision). Its unfolding through the
conductor exponents of section 2 (p. 54) is part of the reading, and the local Langlands characterization belongs to
DDT's proof (p. 87, from Carayol's Théorème (A)), so the second residual stands.

Correction (2026-11-29). The Lilienfeldt citation in the addendum above was read in a copy fetched from a
host whose robots rules exclude our agent, and it is withdrawn. Lilienfeldt's only arXiv version
(arXiv:2111.14727v1) has no citation of Theorem 3.1; it cites Lemma 1.46 of the 1995 article (p. 6,
"[5, Lem. 1.46]", with [5] the 1995 article, p. 14). The citations of Lemma 4.17 and one of the citations of
Lemma 4.11 rested on copies of the same kind and are withdrawn; Gee and Kisin, Forum Math. Pi 2 (2014) e1, read
in arXiv:1208.3179v5, cite "Lemma 4.11 of [DDT97]" (p. 12), with [DDT97] the 1997 reprint (p. 41). The number
of Theorem 3.1 now rests on Wake and Wang-Erickson.

Scout note (2026-11-29, one reader). The standard steps implicit in DDT's proof of (d) close at every prime p ≠ ℓ
where π_{f,p} is principal series or supercuspidal, from printed statements: Carayol, Ann. Sci. ÉNS 19 (1986), 0.5, p.
410 (σ(π_p) determined by the L- and ε-factors of all twists, citing Kutzko); Tunnell, Invent. Math. 46 (1978),
(3.2.1), p. 185 ("if π = π(σ) we have cond(π) = a(σ)"); DDT p. 54 (the exponents m_p); Casselman, Math. Ann. 201
(1973), Thm 1, p. 302 (any central character), the Remark on pp. 306–307 (the conductor as the ε-factor exponent), (M
2), p. 309, and Thm 4, p. 313. At the special π_p (N ≠ 0), the λ-adic realization of the Weil–Deligne representation
with its conductor, and the Weil–Deligne ε-factor/conductor identity, are in Tate, Number theoretic background (Proc.
Sympos. Pure Math. 33, part 2, §§4.1–4.2), whose only copy is on a host whose robots rules disallow our agent; the
residual stands. Copies read: Carayol, numdam, sha256 d4a5fb6b… (printed = PDF + 407); Tunnell, GDZ
PPN356556735_0046/LOG_0017, sha256 9f3e9485… (printed = PDF + 177); Casselman, GDZ PPN235181684_0201/LOG_0060, sha256
a4980e5b… (printed = PDF + 299); DDT, authors' 2007 revision, sha256 254f6e29….

Residual (2026-11-29, one reader). Two parts are added to the strictest residual from the same reader's page images of
Carayol's print. First, the identification of ρ_f with Carayol's σ^λ(π_p) (the a_p ↔ π_{f,p} dictionary) is implicit
in DDT's proof (p. 87). Second, as a named part, Deligne's letter: for F = ℚ, Carayol's proof of Théorème (A) (§12.3,
pp. 458–459) takes Théorème (B′) from Deligne [D.2], "Lettre à Piatetskii-Shapiro, 1973" (bibliography, p. 467), an
unpublished letter: "Dans le cas où F est le corps ℚ, la preuve du théorème (B′) est due à Deligne [D.2] à la suite
d'un travail de Langlands [L.1]" (p. 412), with [L.1] Langlands, Modular forms and l-adic representations, Antwerp II,
Lecture Notes in Math. 349 (1973), 361–500 (p. 468); Carayol's §§1–11 assume F ≠ ℚ ("Le corps F est supposé distinct
de ℚ", p. 413). The rating does not change: LEAF in the strict count, GLUE in the strictest.

Outline at F = ℚ (2026-11-29, three lenses). Read with the outline test of the same day, Carayol's proof of
Corollaire 0.8 and of Théorème (A) at F = ℚ is an outline: it rests on Deligne's unpublished letter [D.2] and on
modifications of its own arguments that it calls "faciles et toujours contenues dans [L.1]" (p. 419), with no
locator in [L.1] beyond "à la fin de l'article" for the proposition of 11.4 (p. 451). The row's print is DDT, whose
proof of (d) cites Théorème (A) precisely, so the strict rating stands; the outline belongs to the strictest residual.

Strict column (2026-11-30). In the strict column, where a precise citation suffices, Carayol's outline at F = ℚ and
Deligne's letter [D.2] do not count, and the steps that DDT's own proof of (d) leaves implicit remain, under the
decisions of 2026-11-28 on implicit steps and of 2026-11-29 on proof and outline: the conductor compatibility of the
local Langlands correspondence at the special π_p, and the identification of ρ_f with σ^λ(π_p). At one level with
textbook facts known (the reading of 2026-11-30, pending the maintainer's confirmation), the outline and [D.2] count
as well, and so do the implicit steps at every π_p, since the scout note's closures rest in part on works that DDT
does not cite (Tunnell, Casselman). The rating stays LEAF in the strict count and GLUE in the strictest. A step leaves
the residual, and the row is re-rated, if a reading shows it to be a standard textbook fact (for instance Casselman's
conductor theorem as printed in a standard text), or, in the strict column, covered by the precise citation of
Théorème (A). Row R4 (`ddtThm31ae`), whose clause (e) DDT proves on the same page, carries the same citation and the
same steps as they bear on (e); the comparison of the Galois and Weil–Deligne conductors concerns (d), which R4 does
not state (docs/research/hrank-twist-readings-1129.md, §7).

Narrowing (2026-11-30). For the special case of (d), the conductor computation (1 if χ is unramified, 2a(χ) if χ is
ramified) is a reading argument: Carayol 6.6 (pp. 431–432) prints the correspondence χ.Sp ↦ χ⁻¹.Sp(2), and Casselman,
p. 306, completes it. The identification of σ^λ(χ⁻¹.Sp(2)) with the non-split λ-adic extension is accepted as a
reading step (Carayol's usage, p. 432, Remarque). At one level the residual is therefore Carayol's Théorème (A) at F =
ℚ, an outline resting on Deligne's unpublished letter [D.2], together with the implicit steps outside the special case
(the identification of ρ_f with σ^λ(π_p), and the other local types). A lawful route that avoids [D.2] is recorded as
an unprinted assembly, not yet scoped (docs/research/hrank-twist-readings-1129.md, §7). The rating does not change:
LEAF in the strict count, GLUE in the strictest.

### 14.4 Unit U29 (2026-11-29): the definition re-sourced

The definition of "absolutely irreducible" in 14.2(B) was first read in Detinko-Flannery, *Computing in nilpotent matrix
groups*, LMS J. Comput. Math. 9 (2006) 104-134, p. 106, in a copy fetched once from the publisher's site on 2026-11-28
against that site's robots rule. The article is not openly licensed (© the authors), so the copy was withdrawn on
2026-11-29 and the definition re-sourced to P. P. Pálfy, *Three remarks on absolutely solvable groups*, Beiträge zur
Algebra und Geometrie / Contributions to Algebra and Geometry 50 (2009), no. 2, 533-540 (Heldermann Verlag): the
journal's PDF as served by the EMIS electronic library mirror at maths.tcd.ie, fetched once after reading that host's
robots.txt (SHA-256 a78628070cbd90a820dded1eb0e418ae336eadc80a3531c58dfbbd185201ffc3; printed page = PDF page + 532).
On p. 534: "As it is well known, a representation is called absolutely irreducible if it remains irreducible over any
extension field."

| Unit | Question | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- | --- |
| U29 | Pálfy's definition, and DDT 3.1(c) read under it, against the row's clause | FWC, MINOR | FWC, MINOR | FWC, MINOR |

All three readers find that the sentence states the every-extension definition ("any" read universally, as the paper's
own use on the same page requires), that the copy is the journal's typeset version (header and publisher's footer on
pp. 533-534), and that DDT's (c) under this definition gives the row's irreducibility over `K_{f,λ}` as the case
`E = K′`, with `K′ ≅ K_{f,λ}` from U26 and no further argument. The row never mentions the algebraic closure, so the
equivalence of the two standard definitions is not needed; it would be needed only to call the tree's fuller
transcription `CarayolDDT31` equivalent to (c). The caveats, all minor: the sentence is a recalled standard definition
in the introduction rather than a numbered one; counting `K′` as an extension of itself is the usual convention (and
the proved `irreducible_of_absIrreducible` covers a reader who allows only proper extensions); the paper works with
finite groups over prime fields, while the sentence itself carries no restriction on the group or the field; and that
the journal is refereed is not shown on the two pages (it is a refereed journal). Quotes were checked against the text
layer; the publisher's © and one elided Lean quote were checked by hand.

## 15. Addendum (2026-11-29): the family row against Milne's Corvallis paper, unit U28, and the merge into the moduli-map row

The row `milneShimuraFamilyPrint` (M1; section 13, unit U22: a consequence) was read again, for a LEAF route, against
J. S. Milne, *Points on Shimura varieties mod p*, Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc. (1979),
165-184: the author-hosted scan of the version of record (SHA-256
433f81b7abcfa699efedc0891024ba0f03c25f08302674e98fc8715187f07e9c; the p. 165 header reads "Proceedings of Symposia in
Pure Mathematics Vol. 33 (1979), part 2, pp. 165-184"; printed page = PDF page + 164), pp. 165-173 and 183-184.
Boutot-Carayol, Astérisque 196-197 (1991), Ch. III, pp. 125-130 (numdam's scan, SHA-256
2a9aa0b0a046cb37e4d6b6ccc06dfaa00f10d90223ac9d2cb94918d069295119), which cites this paper as [Mi] for its 1.1-1.4, was
read as companion. Decision of 2026-11-28 (delegated; docs/DECISIONS.md): a paper in a published proceedings volume
counts as published for the statements whose proof it contains; clauses it only outlines or asserts are argument
steps.

Three rows were read:

- (a) M1 as it stands;
- (b) the conclusion of `DelignePSMilne.holFamily_of_prints`, now `DelignePSMilne.ModuliMapHolomorphic`: for every
  fine moduli curve `(Y, Φ)` over ℚ (`Y3Fix.R1fpPropsAbP`), the moduli map `Ψ(·, g)` is holomorphic in τ
  (`ShimuraSplit.IsHolFamily`);
- (c) the smallest form of (b): one fine moduli curve with a holomorphic chart on ℍ and the right classes.

| Unit | Row | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- | --- |
| U28 (a) | `MilneShimuraFamilyPrint` | MISMATCH, NO | MISMATCH, NO | MISMATCH, NO |
| U28 (b) | `ModuliMapHolomorphic` | MISMATCH, NO | MISMATCH, NO | MISMATCH, NO |
| U28 (c) | one fine moduli curve with a holomorphic chart | MISMATCH, NO | MISMATCH, NO | MISMATCH, NO |

### 15.1 What the paper proves

Let `B` be the indefinite quaternion division algebra over ℚ of discriminant 6, `𝒪` a maximal order, and
`K₃ ⊂ 𝒪̂^×` the kernel of reduction modulo 3. Milne proves the bijection between the complex double quotient
`B^× \ (ℋ^± × (B ⊗ 𝔸_f)^×) / K₃` and the isomorphism classes of abelian surfaces with an `𝒪`-action and a full
level-3 structure (Lemma 1.1 and Theorem 1.2, pp. 169-170). He gives the surface attached to `g` explicitly: its
lattice is `g_f V(Ẑ) ∩ V(ℚ)`, its complex structure is `g_∞ h g_∞⁻¹`, and its level structure is multiplication by
`g_f⁻¹`. With the action written as right multiplication by `g⁻¹`, the surface at a representative `(τ, u)` with
`u ∈ 𝒪̂^×` is `ℂ²/ι(𝒪)(τ, 1)ᵀ`, and its level points are `ι(aw)(τ, 1)ᵀ/3` with `w ≡ u⁻¹ (mod 3)`; this agrees with
`DelignePS.IsLevelPoint`. The conventions (the opposite algebra and the right action, which give
`Θ(x) = (x⁻¹)^opp`; Milne's base point `h(i)` at `−i` in the tree's coordinates; `φ_g = g_f⁻¹` against
`w ≡ u⁻¹`) are consistent with the tree; one reader checked them on `u = (1 + j)/2`, `γ = 3 + 2i`, where dropping the
inverse or using `+i` fails.

The analytic family over the quotient (Remark 1.4(b), pp. 170-171) is constructed in outline, and its algebraicity is
asserted ("In fact 𝒜 → S_C is an algebraic family", p. 171). The proper smooth model over `ℤ[1/6]` and its
identification with the analytic quotient after base change to ℂ (§2, p. 172) are asserted on the basis of Artin's
representability criteria ("Artin's criteria may be checked"; an algebraic space, "almost certainly" a scheme;
"S(C) = 𝒮(C) = S_C(C)"; "S_C → S × spec C which is an isomorphism"). The reference paragraphs (pp. 171, 173) are
general pointers, not precise citations.

### 15.2 Clause by clause

Status: P proved; O outline or construction only; A asserted; U unprinted.

| Clause (rows that need it) | Milne 1979 | Boutot-Carayol III |
| --- | --- | --- |
| `T` a proper smooth scheme of relative dimension 1 (a) | A (§2, p. 172; an algebraic space); relative dimension 1 U; smallness at `K₃` U | A (1.4, citing [Mi], [Bo]) |
| the family an abelian scheme (a) | O (Rem. 1.4(b)); algebraicity A (p. 171) | A (Thm 1.1, "décrit dans [Mi] et [Gi]") |
| the `𝒪`-action (a) | P on each fibre (proof of Thm 1.2); O/A on the family | A |
| the level structure as global sections, at every geometric point (a) | P as a level-3 structure on complex fibres (p. 169); U as global sections at `K₃` (§2 defines it only étale-locally) | A (1.2(a), after [Bo]) |
| `ψ` onto `T(ℂ)` (a) | P for the bijection of the double quotient with the classes (Thm 1.2); A for `T(ℂ) = S_C(ℂ)` (p. 172) | A (0.1) |
| holomorphy, `IsHolFamily` (a), (b), (c) | U ("its usual complex structure", p. 171; no step identifying regular functions with holomorphic ones) | U |
| the fibre at `ψ(z, g)` (a) | P pointwise (p. 170); O in the analytic family; A in the algebraic family; U as a scheme pullback | U |
| the comparison with an arbitrary fine moduli curve (b), (c) | U | U |

So none of the three rows is a LEAF through this paper. Narrowing in `g` (to `u ∈ 𝒪̂^×`, or one representative per
component) does not help: `Sh_{K₃}` has two components, since `π₀ = ℤ₃^×/(1 + 3ℤ₃)`.

### 15.3 The merge, and the steps that remain

On the live path the chain reads M1 and `boutotCarayolRepresentabilityPrint` (T2c″) only together, in
`holFamily_of_prints`, whose conclusion is (b). The fold replaces the two rows by (b), the field
`moduliMapHolomorphic`. Lean proves it from the two (`DelignePSMilne.moduliMapHolomorphic_of_prints`), and proves
`Y3Hodge.DeligneCanonicalModelY3EveryPrint` from it with T2a, T2c′ and M2
(`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol`). The new row is a consequence (GLUE): T2c″'s print
(unit U24) stands behind one of the two statements it follows from, and M1's derived steps (unit U22) behind the other.
The count falls by one. For (b) or (c) to become a LEAF, a further source or Lean must supply:

1. algebraization: the analytic family of Rem. 1.4(b) is an abelian scheme over an algebraic curve;
2. the model: a proper smooth fine moduli scheme, with `S_C ≅ S × Spec ℂ`;
3. holomorphy compatibility: regular functions on the algebraic model are holomorphic for the quotient complex
   structure (in the literature, Baily-Borel or GAGA);
4. the level structure as global sections at `K₃`, at non-closed geometric points included;
5. relative dimension 1 and smallness at `K₃` (torsion freeness is proved in Lean,
   `DelignePSMilne.Freeness.stabilizer_trivial`);
6. the convention bridge of 15.1 (consistent, but not printed).

(b) and (c) need only steps 2 and 3 for one fine moduli curve; the comparison isomorphism (`compare_iso_P`) then
transfers the holomorphic charts to every other one.

A proof in Lean is not proportionate for this row. Mathlib has the upper half-plane as a complex manifold with the
holomorphic Möbius action, quotient charts and proper discontinuity of arithmetic groups, genus-1 theta functions and
the Weierstrass function, and group objects over schemes; it has no analytification of schemes, GAGA, classical
topology on `X(ℂ)`, complex tori, Riemann forms, genus-2 theta functions, abelian schemes or quaternion orders. A
route through analytification and GAGA is estimated at 60k-150k lines; one through theta coordinates at 20k-60k lines,
with an auxiliary level 12 and a descent step, since theta-null embeddings want a level divisible by 4. Making
`Γ \ ℍ` a Riemann surface on Mathlib's quotient charts is only about 0.5k-1.5k lines.

Quote checks: 108 quotes from the print and the Lean files were checked by an independent checker on the page images;
102 are verbatim, and the six slips are one symbol or one word each (`φ` for `ψ`, a dropped "may", plain letters for
script `𝒜` and `𝒮`), none of them changing a finding. Not read: Shimura, Ann. of Math. 70 (1959) and 78 (1963) (no
open copy); Deligne, Séminaire Bourbaki 389 (the comparison is asserted there); Kottwitz 1992 (no open copy reached);
Boutot and Giraud, Publ. Math. Univ. Paris 7, 6 (no open copy). An earlier note that called a 1979 paper of Milne
unrefereed concerned *Étude d'une classe d'isogénie* (Publ. Math. Univ. Paris 7, 1979, 73-81), which completes the
mod-p theorem of §§5-6 of this paper, not the §§1-2 read here.

Ratings: M1, (b) and (c) are not LEAFs through Milne 1979; M1 stays a consequence until the merge, and
`moduliMapHolomorphic` enters as a consequence (GLUE), strict and strictest, with the named steps above.

## 16. Addendum (2026-11-29): the moduli-map row against Milne's Handbook chapter, unit U30

The row `moduliMapHolomorphic` (section 15: a consequence, GLUE) was read for a LEAF route or a re-root against
J. S. Milne, *Shimura varieties and moduli*, in *Handbook of Moduli*, Vol. II (G. Farkas, I. Morrison, eds.), Adv.
Lect. Math. 25, International Press (2013), 467-548 (zbMATH Zbl 1322.14012): the publisher-typeset PDF on the
author's site, which the author's page describes as the published version (SHA-256
7237c2a4dda0727923d4ec3d9c6ca8aac6e618ed90be3fa3c6ba34f79b94aaaa; printed page = PDF page + 466), pp. 467, 473-475,
487-489, 504-506, 508-509, 523, 536 and 541-543. Also read: Milne, *Introduction to Shimura varieties*, Clay Math.
Proc. 4 (2005), pp. 285-286 and 291-293 (SHA-256 f5727871…4e54); Serre, *Géométrie algébrique et géométrie
analytique*, Ann. Inst. Fourier 6 (1956), pp. 13 and 29-30 (numdam); Deligne, *Théorie de Hodge II*, Publ. Math.
IHÉS 40 (1971), pp. 50-51 (numdam). Under the decision of 2026-11-28 on proceedings volumes (delegated;
docs/DECISIONS.md), applied on 2026-11-29 to this collection volume, the chapter counts as published for the
statements it proves. The folios 473-543 and the contents fit the published pagination; p. 467 carries no publisher
line, and p. 548 was not read.

| Unit | Row | Fidelity | Skeptic | Red team |
| --- | --- | --- | --- | --- |
| U30 | `ModuliMapHolomorphic` against Thm 11.18(a), and a re-root at the row's datum | NOT FAITHFUL, BLOCKING | FWC, MAJOR | NOT FAITHFUL, BLOCKING |

### 16.1 What the chapter proves, and what it does not

Theorem 11.18 (pp. 542-543), for a Shimura datum of abelian type: "(a) for any smooth algebraic variety S over C,
and ξ ∈ F(S), the map s ↦ α(ξ_s): S(C) → Sh_K(C) is regular". The row's datum (`G = B^×`, `X = ℍ^±`, `K = K₃`) is of
abelian type (`G^der = SL₁(B)`, simply connected of type A₁; Thm 10.21(a), p. 536), and the proof of (a) does not use
the clause "Z(ℚ) is discrete in Z(ℝ)", which fails for the centre `𝔾_m`; the fine-moduli clause and part (b) are
therefore not available here. The three readers found:

- The proof of (a) is three sentences, each resting on citations outside the chapter: p. 523 (a family of abelian
  motives defines a polarizable variation of Hodge structure: "When M can be represented in the form (A, p, m) on S,
  this is obvious", the general case cited to [54], [9], [26] and [38], 2.40); Thm 7.8 (p. 506: "Same as that of
  Theorem 7.3", which cites [23], 4.3.3); and Borel's theorem, Thm 4.3 (p. 487, citing Borel 1972, with Baily-Borel
  1966 for the algebraic structure of `Sh_K`). The map α rests on Lemma 11.17 ("The proof involves only routine
  checking") and on an asserted bijection `F_K(ℂ) → H_K(ℂ)/≈`. For the compact curve here, Serre's Prop. 15 (GAGA,
  p. 29, read) can stand in for Borel's extension step; the algebraic structure of `Sh_{K₃}` still rests on the unread
  Baily-Borel.
- The standing hypothesis "t₀ is a polarization of (V, ρ_R ∘ h) for all h ∈ X" (p. 541) fails literally for
  `X = ℍ^±`: one pairing polarizes one half-plane. The theorem has to be read on `X⁺`, as the `G(ℚ)₊` of Lemma 11.17
  suggests. The torsion freeness that Thm 4.2-4.3 need is not a hypothesis of 11.18; at `K₃` it is proved in Lean
  (`DelignePSMilne.Freeness.stabilizer_trivial`).
- The theorem concerns Milne's functor `F_K` (families of abelian motives with tensors, a polarization among them,
  and an adelic `K`-orbit of markings satisfying condition (**)), not the row's polarization-free families.

### 16.2 From Theorem 11.18(a) to the row

A re-root would state 11.18(a) at the row's datum and derive the row from it. The derived steps:

| Step | Status |
| --- | --- |
| (i) the row's family (`R1famAbPropsP`) as an element of `F_{K₃}(Y_ℂ)` | neither printed nor in Lean: the row's family carries no polarization (Lean has a principal Riemann form only fibrewise) |
| (ii) Milne's `α(ξ_s)` against the row's `[z, g]` and `IsLevelPoint` | neither (the base point, homology against cohomology, the inverse in the level, `G(ℚ)₊` against `B^×`) |
| (iii) a bijective regular map of smooth proper curves over ℂ is an isomorphism | asserted in Milne (p. 475; Clay Cor. 3.16, citing AG 8.19); Serre's Prop. 15 with a standard argument covers it; not in Lean |
| (iv) the inversion of p. 475 | printed for elliptic modular curves only (Prop. 1.2 and Thm 1.4) |
| (v) from `Π⁻¹ ∘ (ℍ → Sh_{K₃}(ℂ))` to `IsHolFamily` | ingredients printed (Clay Prop. 3.1; GAGA p. 13) and the composition step in Lean (`isHolFamily_comp`); the identification of `Sh_{K₃}^an` with `⊔ Γ\ℍ` rests on the unread Baily-Borel |

A re-root would also need Lean vocabulary the tree does not have: abelian motives or polarized QM families with
tensors, adelic level orbits, `Sh_K` as a variety, and α. Decision of 2026-11-29 (delegated): no re-root; the row stays
GLUE, parked with `modularHTCoeff`, with its recorded LEAF path (Lean proofs of the named steps).

### 16.3 What the chapter adds

Two of the row's named steps (section 15) are now printed in a read, published source. Step (1), algebraization:
Thm 7.13 (pp. 508-509) proves that over a smooth complex `S`, families of abelian varieties are equivalent to
polarizable integral variations of Hodge structure of type {(−1,0),(0,−1)}. Step (3), holomorphy and then regularity
of the classifying map: Thm 11.18(a), modulo the unread Borel 1972. Neither suffices to flip the row: steps (2), (4),
(5) and the convention bridge remain, and 11.18(a) reaches the row only through (i)-(v) above.

**Classifying-map search at the one-level standard (2026-11-30).** The row stays GLUE. Every printed classifying-map result runs from S(ℂ) to Sh_K(ℂ), so the row's map τ ↦ Ψ(τ, g), from ℍ into the algebraic Y(ℂ), always needs an inversion step. Milne's Clay notes, Introduction to Shimura varieties, are pointwise in §§5–8 (6.8, p. 319; 6.11, p. 320; 8.17, p. 327); the coincidence of M_K with Sh_K is asserted (pp. 328–329), and the only holomorphy step is on p. 354, inside an outline. Milne's Handbook, Thm 11.18(a), rests on Borel 1972, a research paper with no lawful copy available to the project, and has further gaps (Lemma 11.17's "routine checking"; the family F_K against the row's polarization-free family). Deligne, Séminaire Bourbaki exp. 389: 4.15 asserts the comparison, 4.16 is for the Siegel case only, and 4.17 has no proof. Milne 1990, Thm 3.11 (p. 335), is proved only by "follows from the main theorem of Mumford (1965)". The row is not pursued further unless a lawful copy of Borel 1972 appears.
