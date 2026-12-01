# hCT: adversarial readings of Cassels IV, Theorem 1.1 (2026-11-29)

**Result.** The row `ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic` states Theorem 1.1 of J. W. S. Cassels,
*Arithmetic on curves of genus 1. IV. Proof of the Hauptvermutung*, J. reine angew. Math. 211 (1962), 95–112, p. 95, as
printed, at k = ℚ for every elliptic curve over ℚ. It has been on main since 2026-11-26 (commit a068c913) and was read
on 2026-11-29. It replaces the statement of `hCT`, the Cassels–Tate hypothesis of `ZInQ.OneProof.frozenTarget`, which
was a direct instance of Poonen–Stoll's report of Cassels's theorem without proof (Ann. of Math. (2) 150 (1999),
Introduction; re-cited at the maintainer's request, 11-21, #125).

Three adversarial AI lenses (fidelity, skeptic, red team) on three model families read the row's clauses against page
images of a hashed scan of the journal. They read a draft of the row with the same clauses (§2). All three found MATCHES
AFTER STATED READING STEPS, with no blocking finding and nothing stronger than the print. A delta note by the fidelity
lens checked the row as stated on main: the same verdict, with no blocking or major finding. A fourth model family
checked every quote against the page images: 22 quotes, 20 exact, 2 minor, 0 major. The rating is LEAF in the strict
count and GLUE in the strictest (§7).

The two statements are incomparable (§9), so this is a re-root at the same count. The fold keeps the binder's name,
changes its type, and proves pole completeness through `HRankV1.poleCompleteness_of_rows_casselsIV`.

## 1. The row (main, 8675f38a)

- **Row** (`ZInQKernel/Contrib/OneProof/CasselsIV/Row.lean`):
  - `SelmerTwoPower.CasselsIVThm11 E` (ll. 70–73): there is `l : sha E →+ sha E →+ QZ` with `∀ ξ, l ξ ξ = 0` and,
    for every `m : ℕ` with `0 < m` and every `η : sha E`, if `l ξ η = 0` for every `ξ` with `m • ξ = 0`, then
    `η = m • H` for some `H : sha E`.
  - `SelmerTwoPower.CasselsIVThm11Elliptic` (ll. 78–79): `∀ E : WeierstrassCurve ℚ, E.IsElliptic → CasselsIVThm11 E`.
    This is the row. The helper's docstring says that the helper is meaningful only for an elliptic curve.
  - `QZ` is `abbrev QZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` (`ZInQKernel/Contrib/OneProof/CasselsTatePairing.lean`
    l. 45, in the namespace `ZInQ.Manuscript.SelmerTwoPower`). Row.lean imports that module and opens the namespace.
- **Edition.** At 8675f38a, Row.lean has SHA-256 `7954d8fb28cd3a800ceffb0bc1c9ced67a428f1d478cd74daa1480e6000c3809`.
  The body of `CasselsIVThm11` (ll. 70–73) has SHA-256
  `811c1946bd8f2fa96d5c3808e82c45851cbc6e8a0b0be9a56bfa41f0114d0e16`, and that of `CasselsIVThm11Elliptic` (ll. 78–79)
  `bfaf4702d71edaa09543949ab38a65ca8afb4addac84be4b8bc9ac2f8f6c1f7c`. Row.lean, CasselsTatePairing.lean and
  SelmerTwoPower.lean are the same files at 8675f38a and at the head of pull request #302 (9f70dff1).
- **The route on main** (additive files, no statement changed):
  - `SelmerTwoPower.casselsTatePairingPS_of_casselsIV` (`CasselsIV/Glue.lean` l. 38) proves
    `CasselsIVThm11 E → CasselsTatePairingPS E`, with the same pairing. Alternation is stage (viii). The pairing kills
    the maximal divisible subgroup: every class has finite order N, an element of the maximal divisible subgroup is N
    times a class, and biadditivity does the rest. A kernel element is infinitely divisible, by skew-symmetry (from
    alternation) and the m-criterion at every m > 0. No finiteness of Ш/qШ or of Ш[q] is used.
  - `SelmerTwoPower.CasselsTatePairingPS E` (`CasselsTatePS/Basic.lean` l. 60) is the form printed by Poonen–Stoll
    (Theorem 8 with Corollary 12 at g = 1, and the element-wise definition of Ш_div on p. 1112). It asks for an
    alternating biadditive pairing into `QZ` that kills the maximal divisible subgroup and whose kernel consists of
    infinitely divisible elements.
  - `PoleS12.casselsTatePairingCurvesPS_of_casselsIV` (Glue.lean l. 65) gives that form at the curves E_ℓ, which are
    elliptic for ℓ > 0. From it, `PoleS12.lemma54At_of_casselsTatePairingPS` (CasselsTatePS/Basic.lean l. 249) gives
    Lemma 5.4, and `SilvermanRank.poleCompleteness_of_rankOne_casselsIV` (Glue.lean l. 77) gives pole completeness
    with an earlier rank input.
  - `CasselsIV.frozenTarget_with_casselsIV` (`CasselsIV/FoldCheck.lean` l. 31) is additive evidence: frozenTarget at
    an earlier base with `hCT` of the new type, and the same number of hypotheses.
- **The fold** changes the type of frozenTarget's binder `hCT` from `PoleS12.CasselsTatePairingCurves` to
  `SelmerTwoPower.CasselsIVThm11Elliptic`. It proves pole completeness through
  `HRankV1.poleCompleteness_of_rows_casselsIV` (`CasselsIV/RowsFold.lean`, pull request #306), with the eight printed
  rows of the rank fold.
- **What the route uses:** only alternation, biadditivity with torsion, and the m-criterion (Glue.lean).

## 2. The text read and the row as stated

The three readings and the quote check were made on 2026-11-29 on a draft of the row in pull request #302
(`CasselsIV/Thm11Row.lean`, read at its commit 504db677; the same clauses at its head 9f70dff1). #302 is closed,
superseded by the row on main. The clauses are the same. Main's statement differs from the draft in three ways. The
fidelity lens's delta note checked each on the row as stated, at 8675f38a, and found MATCHES AFTER STATED READING
STEPS, with no blocking or major finding:

- **Difference (i), the codomain.** Main writes `QZ`, which is `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` by a reducible
  definition (§1); the draft wrote the quotient out. This is a definitional identity. The type is Cassels's Q/Z of the
  rationals modulo 1 (p. 95 and footnote 4).
- **Difference (ii), the orientation.** Main writes `∃ H : sha E, η = m • H`, which is the printed "then η = mH for some
  H ∈ Ш" (p. 95) literally; the draft wrote `m • H = η`. The two are equivalent by the symmetry of equality, under the
  same binder.
- **Difference (iii), the scope.** Main's row is universal over elliptic curves over ℚ; the draft's was the curves E_ℓ.
  - At k = ℚ these are exactly Theorem 1.1's objects. On p. 97 an abelian variety of dimension 1 over k is a curve of
    genus 1 with a distinguished point 𝔬 defined over k, with the group law given by divisors and 𝔬 as zero. Every
    elliptic Weierstrass curve over ℚ is such a curve, with 𝔬 the point at infinity, and every such curve over ℚ has a
    Weierstrass model with nonzero discriminant.
  - The row adds no hypothesis: no finiteness of Ш, no condition on reduction, and no uniformity across curves.
  - It gives the draft's statement at the curves E_ℓ by instantiation, since their discriminant is 2304ℓ⁶ ≠ 0.

So the readings of the draft's clauses apply to the row at each elliptic curve over ℚ, with reading step (v) taken for
an arbitrary elliptic curve (§5).

## 3. Copy and custody

- **Copy:** the GDZ scan of the article in the printed journal, `PPN243919689_0211/LOG_0012.pdf`
  (https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0211/LOG_0012.pdf), SHA-256
  `660a9e4fd00cd6447108464d47600d667330ff1d1e1128985e3bec215b0f31fc`. PDF page = printed page − 93: PDF p. 1 is the
  archive's information sheet, and the running heads were checked on the page images.
- **Lawful copy.** GDZ's robots.txt was fetched first and allows every agent (an empty Disallow). Scans served by GDZ
  count as lawful copies (DECISIONS, 2026-11-28).
- **Method.** The quotes were typed from 200-dpi page images, with 400-dpi crops for the glyphs Ч and Ц and for the
  heading of stage (vii). The scan has no usable text layer, and no OCR was used. The fourth-family quote check
  re-read every quote against the page images, rendering pp. 107, 108 and 112 itself.
- **Also consulted,** in the same series and from the same host: Cassels VII, J. reine angew. Math. 216 (1964), p. 151
  and its footnote 3; Cassels VIII, ibid. 217 (1965), p. 184.

Notation below: Ш, Ч and Ц are the printed bold sans glyphs, Cyrillic-shaped; Fraktur letters are written 𝔊, 𝔬 and
𝔭. Footnote markers are omitted from quotes unless they are shown.

## 4. Print

- **Theorem 1.1, p. 95** (italic in print):

  > Theorem 1. 1. Let k be an algebraic numberfield, C an abelian variety of dimension 1 and Ш the corresponding
  > Tate-Šafarevič group of classes of principal homogeneous spaces for C defined over k which are everywhere locally
  > trivial. Then there exists a naturally-defined skew-symmetric form l(ξ, η) defined for ξ, η ∈ Ш and taking values
  > in the group Q/Z of the rationals modulo 1 which has the following property:
  >
  > Let m be a natural number and suppose that l(ξ, η) = 0 for all ξ ∈ Ш such that mξ = 0; then η = mH for some
  > H ∈ Ш.

- **The roman text after it,** p. 95, outside the enunciation: "In other words, l sets Ш / Ч in complete duality with
  itself, where Ч is the group of infinitely divisible elements of Ш." Problem (a), p. 95, follows: "Can Ч contain
  elements of Ш other than 0?"
- **Footnote 4, p. 95:** "I follow old Nick Bourbaki and write Z, Q for the rational integers and the rationals
  respectively."
- **Ш, p. 98:** the intersection of the kernels of the maps WC(k) → WC(k_𝔭), "where k_𝔭 runs through all the local
  completions of k." Also on p. 98: "We give WC the group structure of H¹(Γ, 𝔊̄), so WC becomes a commutative torsion
  group." Footnote 12: "i. e. arising from continuous cocycles when Γ has the Krull topology and 𝔊̄ the discrete
  topology."
- **The form, p. 101:** "We shall show that l(ξ, η) is bilinear in ξ, η and that l(ξ, ξ) = 0 for all ξ."
- **Stage (viii), p. 104:** "l(ξ, η) is skewsymmetric, i. e. l(ξ, ξ) = 0 for all ξ." §4 opens: "We have completed the
  construction of the bilinear form l(ξ, η) (ξ, η ∈ Ш) and shown that it is skew-symmetric."
- **Lemma 4.1, p. 104:** "Let q be a prime. A necessary and sufficient condition for a ξ ∈ Ш to be divisible by q in Ш
  is that l(ξ, η) = 0 for all η ∈ Ш with qη = 0." It is followed by: "Lemma 4. 1 is substantially Theorem 9. 1 of
  Paper III in a very different notation," and Cassels then gives another proof of the lemma later in the paper (§6).
- **The proof of Theorem 1.1, p. 105:** "Clearly l(ξ, η) = 0 if either ξ or η lies in the group Ч of infinitely
  divisible elements of Ш. Hence l may be regarded as a bilinear form on the quotient group Ц = Ш / Ч. As is
  well-known²⁶), the quotient group Ш / qШ is finite. Hence the q-primary part Ц(q) of Ц is a finite group." The
  duality of Ц(q) is first shown on the elements of order q, and then: "It now readily follows that it is an
  isomorphism of the complete group Ц(q) onto X(Ц(q)). But this is just the assertion of Theorem 4. 1."
- **Footnote 26, p. 105:** "This is essentially a step in the proof of the Mordell-Weil finite basis theorem: see e. g.
  Lang-Tate (6)."
- **Citations in §6** (the proof of Lemma 4.1). On p. 107: "To prove this we shall require the “approximation theorem”
  7. 1 of Paper III which we shall first explain." On p. 108 IV restates that theorem as Lemma 6.2 and leaves the
  sufficiency computation to Paper III. Footnote 33, p. 108: "Lemma 3. 1 of Paper III, already proved by Tate and by
  Šafarevič."
- **References, p. 112:** "(3) J. W. S. Cassels, Arithmetic on curves of genus 1: I. On a conjecture of Selmer. Crelle
  202 (1959), 52—99. II. A general result. Crelle 203 (1960), 174—208. III. The Tate-Šafarevič and Selmer groups. Proc.
  London Math. Soc. (3) 12 (1962), 259—296." "(6) S. Lang and J. Tate, Principal homogeneous spaces over abelian
  varieties. Amer. J. Math. 80 (1958). 659—685."

## 5. Reading steps

All three lenses accepted these steps, and the delta note carried them to the row as stated. Each makes the row weaker
than the print or reads a printed definition.

- (i) "skew-symmetric" is `∀ ξ, l ξ ξ = 0`, by the paper's own definition in stage (viii), p. 104. This is alternation.
  It is stronger than l(ξ, η) = −l(η, ξ) in Q/Z, which has 2-torsion, and it is what the print defines and proves.
- (ii) "form … defined for ξ, η ∈ Ш" is a biadditive map, as on p. 101. Additivity in η is stage (v), p. 102, and in ξ
  the body of stage (vii), pp. 103–104 (see §8).
- (iii) "natural number" is m > 0. With m = 0 the criterion would assert Ч = 0, which is the open Problem (a) of p. 95.
  VII, p. 151, footnote 3, uses the phrase in the same sense: divisible in Ш by every natural number.
- (iv) "naturally-defined" is dropped. The row is then weaker than the print.
- (v) k = ℚ, and C is an elliptic curve E over ℚ, every such curve: a specialization of the print's k and C (§2,
  difference (iii)).
- (vi) Ш is `sha E`: the classes of continuous H¹(Gal(ℚˢ/ℚ), E(ℚˢ)), with the Krull topology and discrete
  coefficients, that vanish at every completion, ℝ included. Cassels identifies classes of homogeneous spaces with
  continuous H¹ on p. 98 and in footnote 12. Restriction to the completions is his map (5.1), p. 105. In characteristic
  0, ℚˢ is the algebraic closure.
- (vii) Q/Z is `QZ`, that is `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` by definition (footnote 4; §2, difference (i)).
- (viii) The group law is the divisor law of p. 97, with zero 𝔬: a + b = c when the divisor a + b is linearly
  equivalent to c + 𝔬. On an elliptic curve this is the chord-and-tangent law of the library's points. The docstring on
  main does not state this step (§12).

**Not stated in the row.** The row does not state the roman gloss after the theorem, nor the finiteness of Ц(q) from
the proof on p. 105. The route needs neither (§1).

## 6. Verdicts

| lens | verdict | findings |
| --- | --- | --- |
| fidelity | MATCHES AFTER STATED READING STEPS | 0 BLOCKING, 0 MAJOR, 7 MINOR: the row is existential; the definition is stated for every Weierstrass curve; the group-law step (viii); the precision of the proof's citations; the accuracy of the 2026-11-18 sweep (§10); the stage (vii) heading; the terse step from Ш / qШ finite to Ц(q) finite |
| skeptic | MATCHES AFTER STATED READING STEPS | 0 BLOCKING; 1 MAJOR, of scope: the existential witness is not identified with Cassels's constructed pairing and is not asserted to be naturally defined (replacing a witness by its negative leaves the row's tests unchanged), so the row alone must not be used for properties of that pairing; MINOR: quantifiers and slots, "natural number", "form" and "skew-symmetric", which group and which curves, the precision of the citations |
| red team | MATCHES AFTER STATED READING STEPS | 0 BLOCKING, 0 MAJOR, 2 MINOR: the helper definition carries no ellipticity hypothesis; the precision of the citations; of eleven attacks (vacuity, slot and direction, m = 0, uniformity, alternation, the definition of Ш, the codomain, naturality, the curves, misprints, citations), ten were killed |
| fidelity, delta note on the row as stated (8675f38a) | MATCHES AFTER STATED READING STEPS | 0 BLOCKING, 0 MAJOR: the three differences of §2 confirmed; three MINOR notes on the docstrings (§12) |
| quote check (a fourth family) | 22 quotes: 20 EXACT, 2 MINOR, 0 MAJOR | the two MINOR items were the trailing comma after "notation" on p. 104 and the em-dashes and the period after "(1958)" in the references on p. 112; both are restored above |

All three lenses agree that the quantifiers are in the printed order: one form for all m, η in the second slot, ξ
ranging over the elements killed by m in the first slot, and H in Ш. The enunciation is one-way. Lemma 4.1 is an
equivalence for primes, with the slots the other way round. It is not the statement read.

The skeptic's MAJOR is met on main. The row's docstring says that "naturally-defined" is not formalised and that the
row is an existence statement, weaker than the print. The route uses only alternation, biadditivity with torsion and the
m-criterion (§1). The red team's MINOR on the unguarded helper is met by the row's guard `E.IsElliptic`.

## 7. Rating

**Strict LEAF.** The row is a direct instance of Theorem 1.1, p. 95, after the stated reading steps. The paper proves
it in §§3–6, citing Paper III precisely (Theorems 7.1, 8.1 and 9.1, Lemma 3.1); 8.1 and 9.1 are proved again in IV, as
Lemmas 6.1 and 4.1. The strict rating was conditional on the fourth-family quote check, which passed. It carries over
to the row as stated, by the delta note (§2).

**Strictest GLUE.** The residuals:
- Paper III (Proc. London Math. Soc. (3) 12 (1962)) was not read. This includes the sufficiency half of its Theorem
  7.1, which IV restates as Lemma 6.2 and does not reproduce.
- Footnote 26 backs the finiteness of Ш / qШ by "see e. g. Lang-Tate (6)" (Amer. J. Math. 80 (1958)). The reference
  gives no locator, and it was not read.
- The class field theory inputs are cited as well known (pp. 96, 101, 106, 107, 108, 110).
- The step from a prime q to a general m is the implicit "It now readily follows" (p. 105). A later Lean lemma could
  clear it (DECISIONS, 2026-11-29: a step that a print's proof leaves implicit leaves the strictest residual once it is
  a Lean theorem).

**Later (2026-11-29).** The fourth residual is closed: `ZInQ.CasselsIV.Readily.cassels_thm11_criterion`
(`ZInQKernel/Contrib/OneProof/CasselsIV/ReadilyFollows.lean`, #324, landed in ec1668d8) proves the criterion for
every m > 0 from Lemma 4.1 for every prime q (p. 104, the sufficiency direction), the finiteness of Ш / qШ
(footnote 26) and skew-symmetry. The strictest rating stays GLUE on the first three residuals.

The fidelity lens and the red team also note that the inference "Ш / qШ finite, hence Ц(q) finite" is terse; the red
team checks that it holds for a torsion group. This concerns the proof, not the row.

## 8. Misprints (none affects the row)

- **The heading of stage (vii),** p. 103, reads "(vii) l(ξ, η) is linear in η." Its proof shows l(ξ₁, η) + l(ξ₂, η) +
  l(ξ₃, η) = 0 for ξ₃ = −ξ₁ − ξ₂, that is, additivity in ξ. Linearity in η is stage (v). So both slots are additive, as
  p. 101 announces.
- **The last sentence of the proof,** p. 105, reads "But this is just the assertion of Theorem 4. 1." There is no
  Theorem 4.1, and the heading and the preceding paragraph show that Theorem 1.1 is meant.
- The red team lists further typographical slips on pp. 97, 98, 101, 102, 104 (the subscripts of (3.7)), 107 and 110
  (footnote 38). None is in the enunciation or in the steps above.

## 9. The replaced statement, and why the two are incomparable

The replaced statement (`PoleS12.CasselsTatePairingCurves`, from Poonen–Stoll's report) asks for an alternating
biadditive pairing on Ш with values in Q/Z whose kernel is the maximal divisible subgroup, at the curves E_ℓ.

- **From the new row to the old.** The literal row gives a kernel equal to Ч via torsion plus biadditivity, with
  alternation to move between the slots. Ч equals the maximal divisible subgroup only with the finiteness of Ц(q) that
  the proof asserts on p. 105, and the row does not state that.
- **From the old to the new.** A kernel equal to the maximal divisible subgroup does not give the criterion at a finite
  level m.

So neither statement implies the other as stated, and the count does not change. Both give the weaker form printed by
Poonen–Stoll (`CasselsTatePairingPS`, §1): the old one by `casselsTatePairingPS_of_casselsTatePairing`
(`CasselsTatePS/Basic.lean` l. 67), the new one by `casselsTatePairingPS_of_casselsIV`. Pole completeness reads only
that form.

## 10. Corrections to the 2026-11-18 sweep

The sweep `docs/one-proof/statement-checks/hCT-cassels-sweep-20261118.md` reviewed the replaced statement. On
re-reading the pages:
- (a) Its locator for Theorem 1.1 lists "complete duality after quotienting by infinitely divisible elements". That is
  the roman gloss after the theorem, outside the italic enunciation.
- (b) It writes χ and U for the printed glyphs, which it calls blackletter. They are the bold sans, Cyrillic-shaped Ч and
  Ц. Page 105 uses a Greek χ(ξ) separately, for the character attached to ξ.
- (c) It says that "the lemma's preceding sentence specifies that q is prime". Lemma 4.1 itself begins "Let q be a
  prime."
- (d) Its report that VII, p. 158, corrects "isomorphism" on IV, p. 106, to "injection" was not checked: VII, p. 158,
  was not among the pages read. The row does not rely on that sentence.

Its central claims hold: every completion, ℝ included; continuous H¹ with the Krull and discrete topologies; Q/Z;
alternation at stage (viii); H in Ш.

## 11. Parallel work

Pull request #158 is the parallel Lean decomposition, by the holder of the claim on `hCT` (claims.tsv). This record
does not depend on it, and it leaves the claim as it is.

## 12. What a later edition should change

1. A Lean lemma for the step from a prime q to a general m (p. 105), which would clear that residual (done: #324).
2. A reading of Paper III, Theorem 7.1 (the sufficiency half) and Lemma 3.1, and of Lang–Tate's finiteness step, from
   lawful copies.
3. The note in `cassels-tate-pairing.md` that Cassels 1962 was not read can point here.
4. A comment-only edition of `CasselsIV/Row.lean`. These are MINOR notes on its docstrings, and none changes the row:
   - D1. The header says that the row is stated on the cohomological side, the side on which Cassels builds the
     pairing. That is half right: in §3, p. 101, ξ is taken as a homogeneous space and only η as a continuous cocycle,
     so the construction uses the correspondence of p. 98 for ξ.
   - D2. The header's quote from p. 108 about the reals describes the local invariant inside the proof of Lemma 4.1. It
     corroborates that the real place counts; the defining text is p. 98 (all the local completions) and p. 105 (every
     valuation of k).
   - D3. The docstring of `CasselsIVThm11Elliptic` calls it the theorem as printed. Since "naturally-defined" is
     dropped, as the header says, "Theorem 1.1 as printed, without 'naturally-defined'" would be exact.
   - D4. The docstrings do not state the group-law step (viii) of §5, which the first fidelity reading asked for and
     the draft in #302 carried.

## 13. Addendum (2026-11-29): residuals 1-3 against Milne's Arithmetic Duality Theorems, unit U31

Residuals 1-3 of section 7 were read against J. S. Milne, *Arithmetic Duality Theorems*, second edition, BookSurge
(2006), ISBN 1-4196-4274-X (first edition Academic Press 1986): the author's PDF on jmilne.org (ADTnot.pdf, SHA-256
2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31; its modification date is 2008-01-26, so it may carry
corrections made after the 2006 print; printed page = PDF page − 8), Chapter I, section 6 (pp. 72-93) and section 9
(pp. 117-120). Also read: C. D. Gonzalez-Aviles, *Brauer groups and Tate-Shafarevich groups*, J. Math. Sci. Univ.
Tokyo 10 (2003), 391-419 (the journal's own PDF, SHA-256 f839d6ffb84120141cf1e4fd8ee40b7e7b9e349341e93a664d3fc029f10f9ff6),
pp. 391, 407-409 and 411-419; and Poonen-Stoll (the authors' version, SHA-256
3b9a619423358bc877fd2123b73a759157a728ec11e0f7b0aa48bd0333d7149a, not the journal's pagination), sections 3-5 and 12.
Under the decision of 2026-11-29 on books, the second edition counts as printed for the results it proves. Three
adversarial AI lenses on three model families read the page images against the four inputs of the Lean lemma for part
4 (`ZInQ.CasselsIV.Readily.cassels_thm11_criterion`, pull request #324: an alternating biadditive pairing, torsion,
Ш/qШ finite, and the prime-q criterion for elements of every order): fidelity and red team ROUTE DOES NOT CLEAR
(BLOCKING), skeptic ROUTE CLEARS WITH CAVEATS (MAJOR).

- **What carries over.** Remark 6.7 (p. 77) proves Ш(K, A)_m finite, which with standard arguments gives Ш/qШ finite
  (residual 2); it rests on ADT I (4.15), which was not read. The class field theory inputs of residual 3 become precise
  citations to ADT I, sections 3-4 (3.4-3.8, 4.10, 4.15, 4.18 and 4.21), which were not read. Either residual narrows
  only on a three-lens confirmation that these statements are exactly what Cassels uses.
- **What does not.** The prime-q criterion: Lemma 6.17 (p. 87) is stated for every element of Ш′, but its proof lifts
  to H¹(G_S, A_{m²}) (p. 88), which exists only for elements killed by m, while the Lean lemma needs the criterion for
  elements of every order. Corollary 9.6 (p. 120), used through Remark 6.18, applies Theorem 9.2 outside its
  ℓ-solvability hypothesis when q ≥ 5 and leaves the other case unprinted ("The remaining case can be proved directly").
  Theorem 6.13 (p. 82) with Ш/qШ finite would also give the criterion, but for the pairing (6.9), whose alternation is
  not printed (next item); the skeptic also notes that the proof of 6.13 (a) presupposes a compatibility it does not
  state.
- **The pairing identification.** Alternation is proved for the homogeneous-space pairing (Remark 6.11, and Poonen-Stoll
  Theorem 5 with c_λ = 0 for the polarization from the rational divisor (O)). ADT leaves its agreement with (6.9) to the
  reader (p. 81). Gonzalez-Aviles's Appendix compares Milne's II.5.7 (a) pairing, not (6.9), with Poonen-Stoll's
  Albanese-Picard pairing, and omits "some straightforward verifications" (p. 411). Poonen-Stoll's Appendix
  (Propositions 31-34) compares its Weil-pairing definition, which is (6.9) up to sign, with the homogeneous-space
  pairing, with steps left as "one checks".
- **Rating unchanged:** strict LEAF, strictest GLUE. Residual 1 (Paper III, the sufficiency half of Theorem 7.1) stays
  in any case.

## 14. Addendum (2026-11-30): Milne's Arithmetic Duality Theorems, Chapter I, as a re-root and for residuals 1-3

Chapter I of J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge 2006, ISBN 1-4196-4274-X, was read in the
author's posted copy described in §13 (printed page = PDF page − 8), for two questions: whether section 6 gives the row
as printed, so that the row could be re-rooted on it, and what the book prints for residuals 1-3 of §7. Three
adversarial AI lenses on three model families read the page images and agree on every verdict below; they differ only
in rating detail.

- **(a) Section 6 is not a printed re-root of Theorem 1.1 as formalized.** No result of §6 gives
  `ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`, and no combination of them does as printed:
  - The pairing that Theorem 6.13 (p. 82) shows nondegenerate is (6.9) (pp. 78-79), and its alternation is not
    proved. Remark 6.10(b) (p. 79) states it for the homomorphism φ_D of a K-rational divisor D and says only "See
    Tate 1962, Thm 3.3. This can be proved by identifying the pairing defined in (6.9) with that defined in (6.11)
    below". Remark 6.11 proves alternation for its homogeneous-space pairing and ends "We leave it to the reader to
    check that this pairing agrees with that defined in (6.9)." (p. 81).
  - (6.9) is constructed at one level m, on Ш(K, A)_m × Ш(K, A^t)_m (p. 79). No compatibility between the levels is
    printed, so no single pairing on all of Ш is constructed.
  - The proof of 6.13(a) (pp. 88-89) applies Lemma 6.17 to classes of every order and passes to the limit over the
    powers of m. The printed proof of 6.17 (p. 88) takes b₁ ∈ H¹(G_S, A_{m²}) mapping to a₁, where ma₁ = a; such a b₁
    exists only when ma = 0.
- **(b) Remark 6.18, as stated, fails for the finite S of Lemmas 6.15-6.17.** The remark (p. 89) reads "If A has
  dimension one and m is prime, then Ш²_S(K, A_m) = 0 (see 9.6)". In the proof of 6.13(a), S is any set satisfying
  the conditions of the first paragraph of §6, and "We always take it to be finite" (p. 86). For such an S the
  vanishing can fail:
  - Take K = ℚ, E: y² = x(x² + 39x + 2), m = 2 and S = {∞, 2, 17, 89}. The discriminant of E is 2⁶·17·89, so S
    contains ∞, the primes of bad reduction and the primes dividing m.
  - The points of order 2 other than (0, 0) have x² + 39x + 2 = 0, of discriminant 39² − 8 = 1513 = 17·89, so they
    are defined over ℚ(√1513) and exchanged by its non-trivial automorphism. With M₁ = ⟨(0, 0)⟩ ≅ ℤ/2, the sequence
    0 → M₁ → E[2] → ℤ/2 → 0 has connecting map 1 ↦ χ₁₅₁₃, the quadratic character of ℚ(√1513), which is unramified
    outside S.
  - Let c ∈ H¹(G_S, E[2]) be the image of χ₁₇ ∈ H¹(G_S, M₁), the quadratic character of ℚ(√17). Then c ≠ 0, since
    χ₁₇ is neither 0 nor χ₁₅₁₃.
  - At each v ∈ S the local image c_v vanishes as soon as 17 or 89 is a square in ℚ_v, because χ₁₇ then restricts to
    0 or to the restriction of χ₁₅₁₃. And 17 is a square in ℝ, in ℚ₂ (17 ≡ 1 mod 8) and in ℚ₈₉ ((17/89) = (89/17) =
    (4/17) = 1), while 89 ≡ 4 mod 17 is a square in ℚ₁₇.
  - So 0 ≠ c ∈ Ш¹_S(ℚ, E[2]). The Weil pairing identifies E[2] with its dual Hom(E[2], μ₂), so Theorem 4.10(a)
    (pp. 56-57) makes Ш²_S(ℚ, E[2]) dual to Ш¹_S(ℚ, E[2]), and Ш²_S(ℚ, E[2]) ≠ 0.
  - This computation was checked by hand, not by machine.
- **(c) Residual 2.** The book prints that Ш(K, A)_m is finite (Remark 6.7, p. 77), not that Ш/qШ is. The chain is
  Corollary 4.15 (p. 62), whose degree-one case rests on Lemma 4.9 (p. 56), proved by "a well known consequence of
  Hermite's theorem (see, for example, Serre 1964, pII-48)", which was not read; Proposition 6.4 (p. 75); and
  Corollary 6.6 (pp. 76-77), from Proposition 6.5 (pp. 75-76), which uses Proposition 3.8 (pp. 46-47) and Lemma 6.1
  (p. 73), both resting on further citations that were not read. Two algebraic steps from Ш(K, A)_q finite to Ш/qШ
  finite are not printed: the structure of Ш(K, A)(q), which Remark 6.7 asserts without proof ("Consequently, …
  extensions of finite groups by divisible groups"), and Ш/qШ ≅ Ш(q)/qШ(q) ≅ F/qF, with F the quotient of Ш(q) by its
  divisible part. Both could be proved in Lean.
- **(d) Residual 3.** Cassels's nine class field theory inputs (C1-C9, on pp. 96, 101, 106, 107, 108 and 110) against
  the book:
  - C1 (H² of the idele classes is Q/Z, pp. 96, 101) and C5 (the local invariant, p. 108) are stated without proof in
    Example 1.6 (c) and (b) (p. 19), which cite Tate 1967a, §11, and Serre 1967a, §1; neither was read.
  - C2 (a locally trivial class in H² is trivial, p. 106) follows from Example 4.11(i) (pp. 57-58), which uses
    Chebotarev's theorem without a citation and Theorem 4.10(a). C7 (the sum of the local invariants of a global
    cocycle, p. 108) follows from Theorem 4.10(b). C9 (l(ξ, η) = Σ γ_p, p. 110) follows from Example 1.6(c), with one
    unstated step.
  - C8 (the sufficiency half of Lemma 6.2, p. 108) is Lemma 6.15 (pp. 86-87); see (e).
  - C3 (the local cup product as the Hilbert norm residue symbol, pp. 106-107; Remark 2.5(b), p. 29, gives only the
    tame formula), C4 (the existence of β, p. 107) and C6 (the local pairing is trivial on M_p ⊗ M_p, p. 108) are not
    printed in the book as Cassels uses them.
  - Corollaries 4.18 and 4.21, listed in §13, are not used by Cassels; they serve the book's own pairings (6.9), (6.11)
    and (6.12). So the list in §13 is not the set of inputs that Cassels uses.
- **(e) Residual 1 narrows.** Lemma 6.15 (pp. 86-87) prints with proof, for a finite S, the sufficiency half of
  Cassels's Lemma 6.2 (Paper III, Theorem 7.1), after stated reading steps. Its proof rests on Theorem 4.10(b) and on
  a local compatibility between the Kummer maps and local duality that the book does not print (Paper III, Lemma 3.1).
  So residual 1 narrows, from Paper III to Lemma 6.15, Theorem 4.10(b) and that compatibility, but does not clear.
- **Rating unchanged:** strict LEAF, strictest GLUE.

## 15. Addendum (2026-11-30): substitute search at the one-level standard

The row stays GLUE, with no lawful substitute. It needs an alternating biadditive pairing l on Ш(E) with values in ℚ/ℤ and the one-directional m-criterion in its second slot (existential, no finiteness).
- **Flach**, J. reine angew. Math. 412 (1990). Thm 1 (p. 117) is perfect on ℓ-primary parts under his hypothesis (*). Thm 2 (p. 120) gives antisymmetry only ("square for l ≠ 2"), so the 2-primary part is not alternating. P. 119 also has an "as can be checked" step (via ADT I §4), and the self-orthogonality of W_v cites Bloch–Kato, then a preprint.
- **Poonen–Stoll**, Ann. of Math. 150 (1999), author copy. They prove alternation (Thm 5, p. 10; Cor. 7, p. 11; p. 14 for g = 1) for the homogeneous-space pairing defined through ADT Rem. 6.11, but cite nondegeneracy (Cassels IV; Tate, ICM) and give no m-criterion.
- **Tate**, ICM 1962 (pp. 288–295). An announcement that attributes Thms 3.2 and 3.3 to Cassels IV, without proofs.

Combining these would be an outline: Flach's Thm 1, an unprinted identification of Flach's pairing with Poonen–Stoll's, Poonen–Stoll's "One checks" propositions 32–34, and Thm 5.

The rating at the one-level standard is in docs/research/hct-one-level-reading.md (2026-12-01).
