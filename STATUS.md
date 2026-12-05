# Z is Diophantine in Q: status of the Lean formalization (2026-11-29)

The manuscript *Z is Diophantine in Q* (the November 5, 2026 text that the Lean statement was frozen against,
`diophantine_zq.pdf` in the fork; upstream has revised the manuscript since) constructs one polynomial P with integer
coefficients such that a rational number q is an integer exactly when P(q, w) = 0 for some tuple w of rational
numbers. This project checks that proof in the Lean 4 proof assistant, with the Mathlib library.

- Development fork: https://github.com/Deicyde/diophantine-z-q. This file describes the Lean state of fork main
  at b3d625f62 (2026-11-29), where a single Lean theorem, `ZInQ.OneProof.frozenTarget`, proves the manuscript's
  Theorem 1.1 from exactly the statements that are still open. The hypotheses of pole completeness changed three
  times on 2026-11-29: the rank fold (fork PRs #292, #293, #295 and #297–#301, commit 8fa746089) replaced
  Silverman's rank-one implication by eight printed theorems; the trace fold (fork PR #320, commit ed275e0e6) proved
  one of them, Serre's 1972 §4.1, Remarques 2), in Lean from another, Tate's 1974 Theorem 2; and the Cassels IV
  re-root (fork PR #306, commit f8f806da7) re-cited the Cassels–Tate input to Cassels's Theorem 1.1 of 1962 as
  printed, at the same count.
- Upstream: https://github.com/elliotglazer/diophantine-z-q. Its pull request #139 holds this fork as of c1e4ed1b,
  before the switch away from Route K (below).
- Start here to help: https://github.com/Deicyde/diophantine-z-q/issues/14 explains how to pick an open statement,
  claim it and prove it; docs/one-proof/OPEN.md lists every open hypothesis with its Lean statement, its kind, its
  source and who is working on it.
- Blueprint site: https://deicyde.github.io/diophantine-z-q/ (since fork PR #123, redeployed after each passing build
  of main that a push started).

The open statements of the current proof (generated from docs/one-proof/OPEN.md; the headline count, the strict count
and glue are defined in the Glossary at the end):

<!-- open-count:begin -->
**Headline count: 10 LEAF / 16 GLUE** of the 26 open hypotheses (7/14 in the H part, 3/2 outside it), under the reading standard of 2026-11-30 (docs/DECISIONS.md): a LEAF is a theorem printed with proof in a refereed published work read in a lawful copy, an author's copy included, whose cited results are read one level down or proved in Lean, standard textbook facts counting as known. Readings pending: `vonKanelLemma41Print`.

**21 hypotheses of the H part** (in the bundles `OpenAddedLeaves31`, `OpenResearchLeaves94`), plus five hypotheses outside the H part (`hRC`, `hCT`, `es24`, `gzThm73NonTorsionAtLevel`, `atkinLiTwistNewform`, from which Lean proves pole completeness, Theorem 5.2 of the 11/5 manuscript), listed at the end of docs/one-proof/OPEN.md.

* **Strict column** (kept for reference; a precise citation of a refereed source meets the proof condition): 18 LEAF / 8 GLUE (14/7 in the H part, 4/1 outside it).
* By kind: consequence 3, published 18.
* Generated from docs/one-proof/OPEN.md by scripts/one_proof/render_open.py.
<!-- open-count:end -->

## Status in three lines

- **Proved in Lean, with no gaps:** the manuscript's Theorem 1.1, in exactly the form frozen upstream, follows from
  two inputs: H, one instance of the manuscript's six-contact height estimate (Theorem 4.1), and pole completeness
  (Theorem 5.2) for the manuscript's own pole polynomial. Lean proves pole completeness from the restricted converse
  theorem (Theorem 5.3), Cassels's Theorem 1.1 of 1962 (a pairing on the Tate–Shafarevich group and its
  m-criterion, for every elliptic curve over Q; from it Lean proves the Cassels–Tate pairing on the manuscript's
  curves and Lemma 5.4), and three printed theorems (Ligozat's newform for Cremona's curve 24A1, Gross–Zagier's Theorem
  (7.3) and Atkin–Li's theorem on twists of newforms): Lean derives from Ligozat's and Atkin–Li's theorems a newform
  whose coefficients are those of L(E_ℓ, s) for every n, and Gross–Zagier's theorem, applied to it, gives a point of
  infinite order on each curve E_ℓ of analytic rank one. The construction is the manuscript's; the printed theorems
  replace the rank-one line of Silverman's *The Arithmetic of Elliptic Curves* (Appendix C, Evidence 16.5.5), which the
  proof used until the rank fold.
- **Reduced in Lean:** H follows from 21 statements that are still open, and Lean proves every step from them to H
  (`HDec.HSyn.sixContactMin_of_open116`, the H part of `ZInQ.OneProof.frozenTarget`). By the project's ratings, most of
  them are published theorems (some specialized or weakened) and the rest are consequences of published theorems. The
  block above gives the split, and how many are literature leaves under the headline count (the reading standard of
  2026-11-30) and under the strict count, kept for reference; both require that a reader has checked the statement
  against a named copy of its source. Since 2026-11-26, with no human reader available, an adversarial AI reading stands
  in for the human one (docs/DECISIONS.md).
- **Open:** the 21 statements behind H and the 5 other hypotheses from which Lean proves pole completeness: the
  manuscript's Theorem 5.3, Cassels's Theorem 1.1, and the three printed theorems.

These 26 statements are exactly the hypotheses of `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`).
Folding in a proof can remove a hypothesis from that theorem. The count block above is generated from the Lean type.

## How far to trust each part

| Part | Status |
| --- | --- |
| The construction of P and every finite computation about it (variables, degree, coefficients) | proved in Lean, no hypotheses |
| Theorem 1.1 from H and pole completeness | proved in Lean (`ZInQ.exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness`) |
| H, the manuscript's Theorem 4.1 (one instance) | unrefereed; its new arguments reviewed only by AI models; in Lean, derived from 21 open statements (next row) |
| H from 21 open statements | proved in Lean, in the module chain under `ZInQKernel/OneProof/H/` and `ZInQKernel/Contrib/OneProof/` (built with `ZInQKernel/OneProof/Main.lean`, outside the default library target) |
| Pole completeness, the manuscript's Theorem 5.2 | proved in Lean from five hypotheses, with the manuscript's Lemma 5.4 proved from Cassels's Theorem 1.1 (`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`) |
| Theorem 5.3 (restricted converse) of the manuscript | unrefereed; assumed |
| Cassels's Theorem 1.1 (1962) | published theorem; assumed; ratings in Pole completeness below |
| Seven printed theorems (the rank-one inputs) | published theorems; assumed; ratings in Pole completeness below |
| Theorem 1.1 from exactly the statements that are still open | proved in Lean (`ZInQ.OneProof.frozenTarget`) |

"Proved in Lean" means the Lean kernel checked it, with no `sorry` (unproved step), no `native_decide` (trusted
external evaluation), and only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. "Assumed" means stated
in Lean as a proposition and passed as a hypothesis, never as an axiom. A reader therefore needs to trust only the
open statements, not the rest of the manuscript's argument.

## The statement checked

`ZInQ.FrozenTarget` says: there is a polynomial P with integer coefficients in 292,890,231,905 variables, of total
degree below 2↑↑7 and with every coefficient below 2↑↑8 in absolute value, such that a rational number q is an integer
if and only if P(q, w) = 0 for some tuple w of 292,890,231,904 rational numbers. Here 2↑↑n is a tower of n twos
(2↑↑1 = 2 and 2↑↑(n+1) = 2^(2↑↑n)). `scripts/check_target.py` confirms that this statement is textually identical,
up to whitespace, to upstream's frozen statement of Theorem 1.1 in `lean/Frozen/BoundedIntegerPolynomial.lean`.
As a cross-check, `ZInQ.PrintedTheorem11.theorem11_iff_frozenTarget` (fork PR #151,
`ZInQKernel/Contrib/OneProof/PrintedTheorem11.lean`) proves `ZInQ.FrozenTarget` equivalent to Theorem 1.1 as written
from the manuscript's printed text.

The headline Lean theorem is
`ZInQ.exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness`
(`ZInQKernel/MainGreenTao.lean`), with the two hypotheses `hH : SixContactMin` and `hPC : PoleCompleteness`.
`ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) applies it to H and to pole completeness. It takes the
open statements of H as the fields of `HDec.HSyn.OpenResearchLeaves94` and `HDec.HSyn.OpenAddedLeaves31` (the third
bundle, `HDec.HSyn.OpenTextbookLeaves18`, has no open field left), and the other inputs of pole completeness as the
hypotheses `hRC` (Theorem 5.3), `hCT` (Cassels's Theorem 1.1 of 1962 for every elliptic curve over Q, from which
Lean proves the Cassels–Tate pairing on the curves of Theorem 5.3 and Lemma 5.4), and the three printed theorems
`es24`, `gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`, and nothing else.

## The open statements

### H, the six-contact height estimate (21)

docs/one-proof/OPEN.md gives each statement's Lean form, source, rating and holder. They come from these areas:

- the Shimura curve of discriminant 6 with level-three structure (6): Lean derives Deligne's canonical model from
  printed statements of Voight (Quaternion Algebras, §43.6), Boutot–Carayol (Astérisque 196–197, Ch. III) and Milne
  (Introduction to Shimura varieties, §14), with the holomorphy of the moduli map, a consequence of Milne's
  Theorem 14.8 and Boutot–Carayol III 1.4; it derives an integral model over Z[1/30] from two printed statements
  of Buzzard (Duke 1997), through the abelian-projective route (`ZInQKernel/Contrib/OneProof/AbelianProjective/`),
  which replaced EGA IV (17.5.7) and Raynaud (LNM 119), the route's five statements of Milne (Abelian varieties,
  1986: Remark 8.4, Theorem 12.5 on points, Proposition 20.7 at 3 and at 5, and Corollary 20.2(a)) being proved in
  Lean; and it derives the map to the projective line from these two;
- abelian varieties: Lean derives Faltings' semisimplicity and Tate theorems (1983, §5) from Gaudron–Rémond's
  Theorem 1.4 and Silverberg–Zarhin's Theorem 3.4, through their Theorem 3.5 and the existence of Néron models,
  which Lean proves (all below);
- Néron models and semistable reduction: Grothendieck's semistable reduction theorem as printed in SGA 7 I,
  Exposé IX, Théorème 3.6, with the Néron model given (Silverberg–Zarhin restate it as their Theorem 3.4, and Lean
  proves the two forms equivalent); Lean proves their inertia criterion for semistable reduction (Theorem 3.3,
  fork PR #177), Raynaud's criterion in their form (Theorem 3.5) from Theorems 3.4 and 3.3, the existence of Néron
  models over a Dedekind base, and Faltings' extension lemma for semiabelian schemes (1983, Lemma 1) over a discrete
  valuation ring; and EGA IV (9.7.7)(ii), the local constructibility of the locus of geometrically connected
  fibres, over the integers of a number field, from which Lean shows that the height of a semistable Néron model is
  a height of Gaudron–Rémond's semi-abelian model;
- Faltings heights: Gaudron–Rémond's Theorem 1.4 (Duke 2014) and the bound printed on p. 2101 of the Duke paper
  (which Lean proves equivalent to the former row, their Corollary 8.4 of Comment. Math. Helv. 2014 weakened to that
  bound), both over the height of a semi-abelian model as
  in their paper (with EGA IV (9.7.7), Lean derives from them the former rows over the Néron model; the converse
  is not proved),
  von Känel's Lemma 4.1 (Forum Math. Sigma 9 (2021)), which replaced Javanpeykar's Theorem 1.1.1, and Pazuki's
  Corollary 1.3;
- p-adic Hodge theory: Berger's p-adic monodromy theorem, Milne's Theorem 7.1 (every abelian variety is projective;
  Abelian varieties, 1986), and two theorems on the Tate module of an abelian variety over a p-adic field, Colmez's
  p-adic periods (1992, Théorème 5.2, on a proper model) and the Hodge–Tate theorem of Tate and Raynaud as printed by
  Fontaine (1982, Théorème 2);
- modular forms: the Galois representations attached to eigenforms (Conrad's Theorem 5.14 in the appendix to
  Ribet–Stein, which Lean proves equivalent to the field it replaced, `afCharpolyDS965`, itself a consequence of
  Diamond–Shurman's Theorem 9.6.5, the manuscript's citation; and Deligne–Serre), Carayol's local–global
  compatibility in the form of Darmon–Diamond–Taylor, Pan's theorem on the Fontaine–Mazur conjecture, and the Hodge–Tate
  weights of the Galois representations of modular forms.

None of them is a step of the manuscript itself: each is a printed theorem or a consequence of one. The Hodge numbers
in the manuscript's de Rham descent lemma, uncited there, now come from the Tate-module prints (Colmez 1992 on a proper
model, with Milne's Theorem 7.1, and Fontaine 1982), through `DeRhamScholze.TatePrints.vpDual_of_colmezFontaine`.
Each entry's Source line in docs/one-proof/OPEN.md names its print.

AI models have read the open statements against named copies of their sources (docs/one-proof/reviews.tsv; for some rows
the copy is an author version or a preprint, which the row's edition column names). A row with no reading on record,
such as one whose copy was withdrawn, is flagged unread in docs/one-proof/kinds.tsv and in OPEN.md. Several statements
were restated to their printed form after a reading (among them Gaudron–Rémond's Theorem 1.4). A statement counts as a
literature leaf, in the headline count or the strict count, only once a reader has checked it against a named copy of
its source; with no human reader available, an adversarial AI reading in three independent lenses stands in for the
human one (since 2026-11-26). Many ratings, among them most of the recent ones, were made by the project's AI agents
under the maintainer's delegation, which he confirmed on 2026-11-29 (docs/DECISIONS.md); the rated_by column of
docs/one-proof/kinds.tsv says which. Apart from the AI readings, contributors have posted statement checks on
https://github.com/Deicyde/diophantine-z-q/issues/14, which docs/one-proof/credits.tsv credits; two of them, of Fowler's
Proposition 2.7 (then the field `fowlerProp27`) and of `cmjDegree` against the publisher's PDF (2026-11-18), were made
by a person: an AI model proposed the passages and drafted the reports, and the reader read the print and checked each
quote and step. They were the first human readings recorded. docs/one-proof/reviews.tsv now records no human reading:
the one of Fowler's Proposition 2.7, whose field Lean now proves, the reading of `cmjDegree`, whose field the proof
no longer uses, and the later human readings of fields since replaced or removed are kept in
docs/one-proof/reviews-retired.tsv.

### Pole completeness (5)

Pole completeness is the manuscript's Theorem 5.2 for its own pole polynomial (whose solutions give points on its curves
E_ℓ: y² = x(x − ℓ)(x + 3ℓ); `diophantine_zq.tex` lines 976–986 and 1001–1004). Lean proves it from five statements:
`hRC`, the manuscript's Theorem 5.3 (the restricted converse), stated over the genuine 2-primary Selmer group; `hCT`,
Cassels's Theorem 1.1 as printed (Arithmetic on curves of genus 1. IV, J. reine angew. Math. 211 (1962), p. 95): an
alternating biadditive form on the Tate–Shafarevich group with values in Q/Z and the one-direction m-criterion, for
every elliptic curve over Q, from which Lean derives the Cassels–Tate pairing on the curves E_ℓ in the form Poonen and
Stoll print (Ann. of Math. 150 (1999), Introduction) and from that Lemma 5.4; and three printed theorems: `es24`
(Ligozat, Courbes modulaires de genre 1, Mém. Soc. Math. France 43 (1975), Theorem 2.2.3 with tables 3.1.3 and 6.3.4:
some newform of weight 2 and level 24 has the L-series coefficients of Cremona's curve 24A1, of which the curves E_ℓ are
quadratic twists), `gzThm73NonTorsionAtLevel` (Gross and Zagier, Invent. Math. 84 (1986), a consequence of clause 1) of
Theorem (7.3), in the form proved in Chapter V) and `atkinLiTwistNewform` (Atkin and Li, Twists of newforms and
pseudo-eigenvalues of W-operators, Invent. Math. 48 (1978), Theorems 3.1(ii)(b) and 3.2 and Corollary 3.1 at the prime
2, with the textbook fact on twists by characters of conductor prime to the level at the odd primes: the twist of a
newform of weight 2, level 24 and trivial character by the quadratic character of Q(√D), for D odd, squarefree and prime
to 3, is a newform). From `es24` and `atkinLiTwistNewform` Lean derives, for each curve E_ℓ, a newform of weight 2 and
trivial character whose n-th coefficient is the n-th coefficient of L(E_ℓ, s) for every n
(`ZInQ.Manuscript.PoleS12.HRankV1.allNNewformOfCurves_of_atkinLi`); Gross and Zagier's theorem, applied to it, gives a
point of infinite order on each curve E_ℓ of analytic rank one, which suffices for the pole construction
(`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`).

The rank fold (2026-11-29) replaced `hRank`, Silverman's forward rank-one implication (2nd ed., Appendix C,
Evidence 16.5.5, p. 453), by eight printed theorems; the trace fold the same day proved one of them,
`serre1972Sec41Rem2Trace`, from `tate1974Thm2`. The readings and ratings of `hRank` and of `serre1972Sec41Rem2Trace`
are retired (docs/one-proof/reviews-retired.tsv). The Cassels IV re-root (2026-11-29) re-cited `hCT` from Poonen and
Stoll, who report Cassels's theorem without proof, to Cassels's paper; the two statements are incomparable, so the
count did not change.
The twist fold (2026-12-02) replaced `bcdtThmAPrinted`, Breuil, Conrad, Diamond and Taylor's Theorem A, by `es24`,
Ligozat's identification of the newform of Cremona's curve 24A1, of which the curves E_ℓ are quadratic twists
(docs/research/leaf-fold-routec-1202.md); the readings of `bcdtThmAPrinted` are retired
(docs/one-proof/reviews-retired.tsv), and the headline went from 17 LEAF / 19 GLUE to 18 LEAF / 18 GLUE, with 36 open
hypotheses as before.
The C+ fold (2026-12-02) replaced `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3` and `tate1974Thm2` by
`atkinLiTwistNewform`, Atkin and Li's theorem on twists of newforms (docs/research/leaf-fold-cplus-1202.md); pole
completeness no longer uses `carayolThmAFrob`, which remains an open statement of H, or the trace clause. The readings
of the five are retired (docs/one-proof/reviews-retired.tsv); all five remain inputs of Appendix E, and `ddtThm31ae` and
`tate1974Thm2` are also inputs of the restricted converse, whose record counts them. The headline went from 18 LEAF / 18
GLUE of 36 to 15 LEAF / 17 GLUE of 32 open hypotheses.

All of the five but `hRC`, the manuscript's own theorem, are rated published theorems; docs/one-proof/OPEN.md gives each
one's strict and strictest rating. `hCT` is LEAF at the one-level standard: Cassels's paper was read in full, and the
steps it leaves to his Paper III are supplied by Milne's Arithmetic Duality Theorems
(docs/research/hct-one-level-reading.md); the step that the print leaves implicit ("It now readily follows", p. 105) is
a Lean theorem (`ZInQ.CasselsIV.Readily.cassels_thm11_criterion`, fork PR #324). The ratings of `hCT` and of the three
were made by AI agents under the maintainer's delegation (docs/DECISIONS.md), as the rated_by column of
docs/one-proof/kinds.tsv records; the readings are AI readings, and no human reading is recorded for any of the five.
Fork PR #110 reduces Theorem 5.3 in Lean to step-level hypotheses along
the manuscript's Sections 7–9 and Appendices E–G (`ZInQ.Manuscript.RC.Wiring.restrictedConverseGenuine_of_leaves`);
`frozenTarget` still takes it as one hypothesis, because some of those steps still state their conclusions directly.
A later reduction, through successive editions of one theorem (now
`ZInQ.Contrib.OneProof.Ms78Final.restrictedConverseGenuine_of_leavesMS78N6QEREFRUGS8PA`), is not yet valid at the
manuscript's instance (docs/research/hrc-one-level-ratings.md, Fidelity disclosure, the clearing source of `clrIn`).
Up to edition FRU that theorem's manuscript leaf `clrIn` could not be met at a base datum with a final family of the
kind the record describes, so that edition proved nothing there; this is proved in Lean
(`ZInQ.Contrib.OneProof.GuardUnused.not_clearingInputsE3`), and the manuscript's own final families with b ≥ 3 are of
that kind. Edition FRUG widened the leaf's source guard, which removes that obstruction, but that the widened leaf can
be met is not established. A design review indicates that, as typed, a clearing source alone cannot establish it,
because the theorem chooses its corrected coordinate separately at each address; a later edition that defines the
coordinate once, as the manuscript does, is planned. The gap moves no count: `frozenTarget` takes `hRC` as one
hypothesis.
Appendix E, which proves the even scalar (3.2) that those steps take as a leaf hypothesis, is in Lean on main
(`ZInQ.Manuscript.RC.Even.AssembledV2.evenScalar32_Ecurve_v220`, edition v2.20, fork PRs #437, #439 and #440, which
takes `ES24` in place of `bcdtThmAPrinted` and proves the Ribet input `hRib` in Lean; a Lean theorem derives that leaf
from it, fork PRs #447 and #453): of its 24 own printed inputs, 21 are LEAF and 3 GLUE at the one-level standard, two
more are shared with the main table and rated there, three more are shared with the restricted converse and counted
there, and eight more are proved in Lean; it also assumes its main hypothesis, which collects Kato's inputs (GLUE), and
one input awaiting the maintainer (docs/research/appe-one-level-ratings.md).

## What is proved in Lean with no hypotheses

The construction of the polynomial and every finite computation about it run in the kernel. Two steps of the
manuscript are replaced by proved ones:

- route AP replaces the manuscript's Proposition 6.2: Szemerédi's theorem in the primes (Vasily Ilin's Apache-2.0
  Lean proof of Green–Tao, vendored and extended to dense subsets of the primes) together with a density theorem for
  the good primes (Proposition D, proved with Mathlib's Chebyshev bounds and a Selberg sieve vendored from the
  PrimeNumberTheoremAnd project);
- the catalogue bound is proved in the weaker form CAT₈, which suffices.

Deriving H from the literature also re-sources some steps of the manuscript's Section 4 and replaces its last step;
docs/research/h-trust.md, a note from 2026-11-11 on an earlier route, follows the proof of Theorem 4.1 step by step.

An earlier proof, Route K, replaced pole completeness by an argument through Tian–Yuan–Zhang and Gross–Zagier for a
different pole polynomial. It is retired and kept at the tag `route-k-final` (bf691da2); docs/research/rs-pole.md
explains why it existed. No TYZ hypothesis remains, nor Route K's Gross–Zagier hypothesis; the rank fold brought in a
different Gross–Zagier input, a consequence of clause 1) of their Theorem (7.3) (`gzThm73NonTorsionAtLevel`). About 80
modules of that development still compile in the tree, because the H chain imports their Shimura and
complex-multiplication results (docs/research/lane74.md; docs/research/lane74b.md, items 2 and 7).

## How to help

Start at https://github.com/Deicyde/diophantine-z-q/issues/14, which a coding agent can follow as written to prove
exactly the Lean statement of an open hypothesis and open a pull request against the fork's main, where the proof is
folded into `ZInQ.OneProof.frozenTarget`. docs/one-proof/OPEN.md lists every open hypothesis of that theorem with its
exact Lean statement, its kind, its source and who is working on it; CONTRIBUTING.md is the guide for contributors, and
docs/one-proof/CONTRIBUTING.md the short contract for a proof, which `#discharges` checks. Claim a statement before
starting, in one place: comment `Claiming <field> at <commit>` on https://github.com/Deicyde/diophantine-z-q/issues/14
(older claims on the upstream topic issues stay valid). To check a statement against its printed source without Lean,
see docs/one-proof/STATEMENT-CHECKS.md, and docs/one-proof/pages-wanted.md for the pages to read. The status column of
docs/one-proof/OPEN.md shows who holds each statement. To build and check: `lake exe cache get`, then `lake build
ZInQKernel +ZInQKernel.OneProof.Main`; the build prints the axioms of `ZInQ.OneProof.frozenTarget`, which must be the
three standard axioms; then `lake env lean scripts/print_axioms.lean` (463 declarations: the headline
`ZInQ.exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness` and its variants, the
theorems that replaced former hypotheses up to 2026-11-17, and the glue lemmas of the decomposition of H; every one must
depend only on the three standard axioms; later replacements are covered by the axiom check of `frozenTarget`) and
`python3 scripts/check_target.py`.

## Verification

Every Lean change is built before it reaches main. GitHub's hosted runners also build the theorem after each push to
main that changes Lean files or the Lake configuration, in the main build cache workflow
(.github/workflows/main-build-cache.yml). The job fails unless the build finishes and the axioms of
`ZInQ.OneProof.frozenTarget` are among `propext`, `Classical.choice` and `Quot.sound`; any other axiom, `sorryAx`
included, fails it. The first such build finished on 2026-11-18 (run 44219370755, at be73b91c). After the run at
3078ae6a (run 44513481236, 2026-11-19), the runs on main failed or were cancelled by the next landing until 2026-11-20;
every failure, the last at 8579961f (run 44725033802), stopped at the workflow's disk-space guard, because the restored
build nearly filled the runner. Fork PR #171 fixed this: the workflow now deletes Lake's per-module setup files, which
were 48 of the build's 53 GB. Its merge at 75c937b0 passed (run 44739014494, 2026-11-20), and every later run that a
push to main started has passed or was cancelled by a later run; none has failed. The latest recorded here is run
46298113100 at b3d625f62 (2026-11-29): the build completed and `frozenTarget`, with its 38 open hypotheses, depended
only on the three standard axioms. A cold build takes more than one job, so each run saves its progress and the next one
resumes from it.

When the headline from H and pole completeness landed (lane74, fork main d435851d; docs/research/lane74b.md, section
6), all 463 declarations of `scripts/print_axioms.lean` depended only on the three standard axioms, with no `sorry`,
and `scripts/check_target.py` confirmed the statement. Since then the fold reports record a build and an axiom check
of `ZInQ.OneProof.frozenTarget` (docs/research/fold-b112.md, fold-b115.md, fold-b116.md, fold-c8.md, fold-cm.md,
nos-narrow-fold.md and cm-serre-tate-fold.md); hecke-sqrt.md, cm-port2.md, lem54-ct-check.md, faltings-dict2.md,
fowler-unique.md, cmj-bridges.md and j-descent5.md record dry runs or previews, and the landings of fork PR #133, of the
cmj-close fold, of fork PR #142 (BCDT Theorem A as printed) and of the outside-discharges fold of fork PRs #152, #153,
#155, #156 and #157 have no build record in a report. Nor do the later folds (fork PRs #176, #177 and #180, and the
swap to Silverberg–Zarhin's Theorem 3.4); the main build cache's passing runs are their build records, and also
those of the folds since, through the rank fold (run 46261682902 at 8fa746089), the trace fold (run 46282345797 at
ed275e0e6) and the Cassels IV re-root (run 46284710755 at 7757f8aa7, a comment-only commit on top of it). The commit
messages of the rank fold, the trace fold and the re-root also record a native build and an axiom check of
`frozenTarget`.

## AI caveat

The manuscript was written with AI models and audited by an AI model, and the project's Lean was written by AI coding
agents. The ratings of the open statements are by AI models, and so are the readings of their printed sources, apart
from the contributors' statement checks on issue #14 that docs/one-proof/credits.tsv credits (two of them, of
2026-11-18, made by a person with AI drafting the reports; docs/one-proof/reviews-retired.tsv keeps both, the one on
Fowler's Proposition 2.7 since Lean proves its field, and the later human readings of fields since replaced or
removed). Since 2026-11-26, with no human reader available, an adversarial AI reading in three
independent lenses stands in for a person's. Many of the recent ratings were made by the coordinating AI agent under the
maintainer's delegation, which he confirmed on 2026-11-29 (docs/DECISIONS.md), not by the maintainer. A person's reading
of a statement against its source counts for more: see docs/one-proof/STATEMENT-CHECKS.md.

## Where the details are

- README.md: the one-page summary, with a dated status block.
- `ZInQKernel/OneProof/Main.lean`: the whole proof in one theorem, `ZInQ.OneProof.frozenTarget`, whose hypotheses are
  exactly the open statements, with the history of the folds in its docstring.
- docs/one-proof/OPEN.md: every open hypothesis, with its Lean statement, kind, source and status, and the rule for
  counting a statement as published; docs/one-proof/kinds.tsv: the rating of each; CONTRIBUTING.md and
  docs/one-proof/CONTRIBUTING.md: how to prove one and check it.
- docs/DECISIONS.md: the maintainer's decisions, and the delegated rulings made under them.
- docs/research/lane74.md and docs/research/lane74b.md: the switch to the manuscript's route;
  docs/research/rs-pole.md: why Route K existed; docs/research/selmer-2infty.md: Theorem 5.3 over the genuine
  2-primary Selmer group; docs/research/cassels-tate-pairing.md, lemma54-ct.md and lem54-ct-check.md: Lemma 5.4 from
  the Cassels–Tate pairing; docs/research/fold-b112.md, fold-b115.md, fold-b116.md, fold-c8.md, fold-cm.md,
  hecke-sqrt.md, nos-narrow-fold.md, cm-port2.md, faltings-dict2.md, fowler-unique.md, fowler-bridges.md,
  bsh-family.md, cmj-bridges.md and j-descent.md to j-descent5.md: the folds since, with a check of the manuscript
  steps they touch; cm-serre-tate-fold.md records fork PR #132 without such a check, and the fold of fork PR #133,
  which replaced the triviality of wild inertia by Silverberg–Zarhin's Theorem 3.3, has no report there.
- The readings behind the later folds: docs/research/y3-adversarial-readings.md (the level-three Shimura curve and
  `carayolThmAFrob`), tate-prints-adversarial-readings.md (the Tate-module prints and Milne's Theorem 7.1),
  item-m-adversarial-readings.md (EGA IV (9.7.7) and Gaudron–Rémond), sga7-conrad-duke-readings-1128.md (SGA 7 IX,
  Conrad's Theorem 5.14 and the Duke bound), vonkanel-lemma41-readings-1128.md, berger-thm07-readings-1129.md and
  modularhtcoeff-adversarial-readings.md; for pole completeness, docs/research/hrank-twist-readings-1129.md (the rank
  fold's printed inputs) and hct-cassels-iv-readings-1129.md (Cassels's Theorem 1.1).
- blueprint/roadmap/height-decomposition/: the blueprint chapter with one article per open statement of H, giving
  its statement in mathematical terms, how it differs from the print, and its source.
- docs/research/h-trust.md: a dated note (2026-11-11, on an earlier route) that follows the proof of Theorem 4.1 step
  by step.
- docs/research/frontier.md: the project's dated survey of the open statements, with sources, ratings and history.
- docs/research/locators.md: the audit of the literature citations against primary sources.

## Glossary

- **Kernel-checked / proved in Lean:** accepted by Lean's kernel, with no `sorry` and only the axioms `propext`,
  `Classical.choice`, `Quot.sound`.
- **Hypothesis (assumed):** a Lean proposition passed as an argument to a theorem; nothing is added as an axiom.
- **Frozen statement:** upstream's quarantined copy of Theorem 1.1 in `lean/Frozen/`, which the project must not
  change.
- **H:** the instance of the manuscript's six-contact height estimate (Theorem 4.1) that the proof uses,
  `ZInQ.SixContactMin`.
- **Pole completeness:** the manuscript's Theorem 5.2 for its own pole polynomial, `ZInQ.PoleCompleteness`; Lean
  proves it from the manuscript's Theorem 5.3, Cassels's Theorem 1.1 of 1962 (from which it proves the Cassels–Tate
  pairing on the curves E_ℓ and the manuscript's Lemma 5.4) and three printed theorems (Ligozat's newform for Cremona's
  curve 24A1, Gross–Zagier Theorem (7.3), Atkin–Li's theorem on twists of newforms), through a point of infinite order
  on each curve E_ℓ of analytic rank one. Until the rank fold (2026-11-29) it used the rank-one line
  of Silverman's *The Arithmetic of Elliptic Curves*, 2nd ed., Appendix C, Evidence 16.5.5, p. 453.
- **Published / consequence:** a statement printed in the literature, possibly specialized, or one that follows from a
  printed theorem, or from the manuscript's own text, by an argument not yet in Lean.
- **Headline count:** the reading standard of 2026-11-30 (docs/DECISIONS.md), from the maintainer's ruling "Author
  copies are fine, but unread citations are not". A statement is a literature leaf (LEAF) when its own source, a
  refereed published work read in a lawful copy (an author's copy included), prints it with proof, and each citation
  that proof rests on is itself read in a lawful copy and states the cited result with proof there, or is proved in
  Lean. Taking this to mean one level of citations (the cited works' own citations are not followed), with standard
  textbook facts counting as known, is the coordinating AI agent's reading of the ruling, since confirmed by the
  maintainer. The generated block's headline gives this count, recorded in docs/one-proof/kinds.tsv, column
  `strictest`. In the index table of docs/one-proof/OPEN.md, the column headed "strict" shows the row's rating in this
  count; each entry's line gives the row's rating in both counts, labelled "strictest" (this count) and "strict" (the
  strict count).
- **Strict count:** kept for reference. It counts a statement as a literature leaf only if it is a refereed theorem in
  its printed form (or a direct instance of it), proved there or by a precise citation of a refereed source, and a
  reader has checked it against a named copy of its source; since 2026-11-26, with no human reader available, an
  adversarial AI reading in three independent lenses stands in for the human one. The block's "Strict column" line gives
  it, from docs/one-proof/kinds.tsv, column `strict`.
- **Glue:** in either count, every statement not counted as a literature leaf; as a kind, an argument connecting
  statements, which the project must prove in Lean (no open statement has this kind now).
