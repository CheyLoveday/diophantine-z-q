#!/usr/bin/env python3
"""C+ fold records: `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3` and `tate1974Thm2` leave the main table,
and `atkinLiTwistNewform` (LEAF) takes their place, right after `gzThm73NonTorsionAtLevel`. Named files only; every
substitution asserted (exact count); the pattern of the AbProj and route C folds. Run from anywhere, on the
post-route-C base, AFTER the restricted converse's record edition for C+ is applied in the same PR, and before
scripts/one_proof/render_open.py:

    python3 records_cplus_fold.py <repo-root> <contributing-pr>

Edits: docs/one-proof/kinds.tsv, STATUS.md (hand-written parts), README.md, docs/research/README.md,
docs/research/appe-one-level-ratings.md, docs/research/glue-consumer-census-1202.md, docs/one-proof/reviews.tsv,
docs/one-proof/reviews-retired.tsv, docs/one-proof/credits.tsv. Reads docs/research/hrc-one-level-ratings.md (not
edited). DECISIONS.md is not touched.

Counting (agreed with the integrator and the restricted converse's record): `ddtThm31ae` and `tate1974Thm2` become
inputs of the restricted converse's record and are counted once, there; main's kinds `hRC` clause and the research
README's hrc entry mirror that record's count line, read at run time. Appendix E's own inputs gain `ddtProp212a`,
`serre1972Sec56a` and `alThm3` (LEAF; all three reading sets are complete after quote-check batches E12 and E13;
R8_DONE below holds the integrator's rulings), and App E lists `ddtThm31ae` and `tateThm2` as shared with the
restricted converse's record. App E's other counts are read from its record, so the script runs
whether App E's record is at edition v2.18 (after the route C fold) or v2.20.
"""
import re
import os
import sys
import textwrap

ROOT, PR = sys.argv[1], sys.argv[2]
NS = 'ZInQ.Manuscript.PoleS12.HRankV1.'
BRIDGE = NS + 'allNNewformOfCurves_of_atkinLi'
POLE = NS + 'poleCompleteness_of_rows_casselsIV_cplus'
LEANFILES = ('`ZInQKernel/Contrib/OneProof/HRankV1/RouteC/AtkinLiRow.lean` and '
             '`ZInQKernel/Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean` (fork PR #435), with '
             '`ZInQKernel/OneProof/Main.lean`')
FIVE = ['ddtProp212a', 'serre1972Sec56a', 'ddtThm31ae', 'alThm3', 'tate1974Thm2']
REVIEW_ROWS = {'ddtProp212a': 3, 'serre1972Sec56a': 2, 'ddtThm31ae': 1, 'alThm3': 1, 'tate1974Thm2': 1}


def die(msg):
    print('records_cplus_fold: ' + msg)
    sys.exit(1)


def rd(rel):
    with open(os.path.join(ROOT, rel), encoding='utf-8') as f:
        return f.read()


def wr(rel, s):
    with open(os.path.join(ROOT, rel), 'w', encoding='utf-8') as f:
        f.write(s)


def sub(s, old, new, rel, count=1):
    c = s.count(old)
    if c != count:
        die(f'{rel}: {old[:80]!r} found {c} times, expected {count}')
    return s.replace(old, new)


def fill(t, indent='', first=None, width=120):
    return textwrap.fill(t, width=width, initial_indent=indent if first is None else first,
                         subsequent_indent=indent, break_long_words=False, break_on_hyphens=False)


def one_match(rx, s, rel):
    m = list(rx.finditer(s))
    if len(m) != 1:
        die(f'{rel}: pattern {rx.pattern[:60]!r} matched {len(m)} times, expected 1')
    return m[0]


def joined(block):
    return ' '.join(x.strip() for x in block.strip('\n').split('\n'))


WORD = {1: 'one', 2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six', 7: 'seven', 8: 'eight', 9: 'nine'}
NUM = {v: k for k, v in WORD.items()}


def more_shared(n, cap):
    w = WORD[n]
    return (w.capitalize() if cap else w) + (' more input is' if n == 1 else ' more inputs are')


def more_is(n):
    return WORD[n] + (' more is' if n == 1 else ' more are')


# ------------------------------------------------------------------ kinds.tsv
ATKIN_ROW = '\t'.join([
    'frozenTarget', 'atkinLiTwistNewform', 'published',
    "reading at one level, textbook facts known (2026-12-02): LEAF: A. O. L. Atkin and W.-C. W. Li, Twists of "
    "newforms and pseudo-eigenvalues of W-operators, Theorem 3.1(ii)(b) (p. 228; proof, Case II, pp. 229–230), "
    "Theorem 3.2 (p. 230; proof p. 231) and Corollary 3.1 (p. 231), with F_χ = Σ a(n)χ(n)xⁿ (p. 227), read in the "
    "GDZ copy, at the prime 2 (q = 2, α = 0, β = 2), with W.-C. W. Li, Newforms and functional equations, Theorem 3 "
    "(p. 295), read in the GDZ copy: the twist of a newform of weight 2, level 24 and trivial character by the "
    "quadratic character of ℚ(√D), for D odd, squarefree and prime to 3, is a newform of weight 2 and trivial "
    "character, coefficient by coefficient at every n > 0 (of level 24D² if D ≡ 1 mod 4 and 48D² if D ≡ 3 mod 4; the "
    "row's level is existential); at the odd primes, the twist by the primitive character of conductor |D|, prime to "
    "24 because 3 ∤ D, is the textbook fact that a newform of level N twisted by a primitive character of conductor m "
    "prime to N is a newform of level Nm² (Ono, The Web of Modularity, Ch. 2; Iwaniec, Topics in Classical "
    "Automorphic Forms); the identification of the 2-part of Atkin–Li's G (G|U₂ = 0, by Li's Theorem 3(iii)) and the "
    "composition of the two twists are routine steps with their reasons stated; the Lean reading steps are closed: "
    "the Hecke generator is the class of Γ₀(N)diag(1, p)Γ₀(N) and acts at trivial character as the classical T_p "
    "(with the textbook q-expansion of T_p), and Lean's new and old spaces at trivial character match Li's (Lean "
    "theorems); three independent lenses on three model families, with a mechanical quote check; the case 3 | D, "
    "which would need Atkin–Li's Theorem 4.1 at q = 3, is excluded by the row; it replaces `ddtProp212a`, "
    "`serre1972Sec56a`, `ddtThm31ae`, `alThm3` and `tate1974Thm2`, through "
    f"`{BRIDGE}` (docs/research/leaf-fold-cplus-1202.md)",
    'LEAF', 'LEAF',
    "A. O. L. Atkin, W.-C. W. Li, Twists of newforms and pseudo-eigenvalues of W-operators, Invent. Math. 48 (1978), "
    "Theorem 3.1(ii)(b), p. 228 (proof pp. 229–230), Theorem 3.2, p. 230 (proof p. 231), Corollary 3.1, p. 231, with "
    "F_χ, p. 227, read in the GDZ copy; W.-C. W. Li, Newforms and functional equations, Math. Ann. 212 (1975), "
    "Theorem 3, p. 295, read in the GDZ copy; textbook fact: K. Ono, The Web of Modularity, CBMS Reg. Conf. Ser. "
    "Math. 102 (2004), Ch. 2; H. Iwaniec, Topics in Classical Automorphic Forms, Grad. Stud. Math. 17 (1997); at D "
    "odd, squarefree and prime to 3",
    "2026-12-02 (delegated): LEAF in both columns at the one-level standard: Atkin–Li's Theorems 3.1(ii)(b) and 3.2 "
    "and Corollary 3.1 at the prime 2, with Li's Theorem 3, read in the GDZ copies by three lenses on three model "
    "families with a mechanical quote check; the coprime twist at the odd primes a textbook fact; the Lean reading "
    "steps closed; replaces ddtProp212a, serre1972Sec56a, ddtThm31ae, alThm3 and tate1974Thm2 (fold of 2026-12-02, "
    "docs/research/leaf-fold-cplus-1202.md)",
    '', '', '', 'note', 'Deicyde/diophantine-z-q#127'])
GZ_ALTHM3 = ('on the standard of row alThm3',
             'on the standard of row alThm3 (an input of Appendix E since it left this table on 2026-12-02, '
             'docs/research/appe-one-level-ratings.md)')
HRC_CLAUSE_RE = re.compile(
    r"(\d{4}-\d{2}-\d{2}): (\d+) printed inputs at the MS7\.8 headline: (\d+) LEAF, (\d+) GLUE; two more "
    r"\(`tate1974Thm2`, `ddtThm31ae`\) are shared with this table")
HRC_REC_RE = re.compile(r"\*\*(\d+) printed inputs: (\d+) LEAF and (\d+) GLUE\.\*\* Two of them, `tate1974Thm2` and "
                        r"`ddtThm31ae`, are also inputs of App E and are counted once, here\.")
HRC_REC_OLD = 'are shared with the main table and rated there'

# ------------------------------------------------------------------ STATUS.md
ST_A_OLD = """  curves and Lemma 5.4), and seven printed theorems (Ligozat's newform for Cremona's curve 24A1, Gross–Zagier's
  Theorem (7.3), Darmon–Diamond–Taylor's Proposition 2.12(a) and Theorem 3.1(a), (e), Serre's 1972 §5.6 a),
  Atkin–Lehner's Theorem 3 and Tate's 1974 Theorem 2), which, with Carayol's theorem in the form of
  Darmon–Diamond–Taylor (`carayolThmAFrob`, one of the open statements of H), give a point of infinite order on each
  curve E_ℓ of analytic rank one. The construction is the manuscript's; the printed theorems, with Serre's 1972
  §4.1, Remarques 2), which Lean proves from Tate's theorem, replace the rank-one line of Silverman's *The Arithmetic
  of Elliptic Curves* (Appendix C, Evidence 16.5.5), which the proof used until the rank fold.
"""
ST_A_NEW = ("curves and Lemma 5.4), and three printed theorems (Ligozat's newform for Cremona's curve 24A1, Gross–Zagier's "
            "Theorem (7.3) and Atkin–Li's theorem on twists of newforms): Lean derives from Ligozat's and Atkin–Li's "
            "theorems a newform whose coefficients are those of L(E_ℓ, s) for every n, and Gross–Zagier's theorem, "
            "applied to it, gives a point of infinite order on each curve E_ℓ of analytic rank one. The construction is "
            "the manuscript's; the printed theorems replace the rank-one line of Silverman's *The Arithmetic of "
            "Elliptic Curves* (Appendix C, Evidence 16.5.5), which the proof used until the rank fold.")
ST_B_OLD = """- **Open:** the 27 statements behind H and the 9 other hypotheses from which, with `carayolThmAFrob`, Lean proves
  pole completeness: the manuscript's Theorem 5.3, Cassels's Theorem 1.1, and the seven printed theorems.
"""
ST_B_NEW = ("- **Open:** the 27 statements behind H and the 5 other hypotheses from which Lean proves pole completeness: "
            "the manuscript's Theorem 5.3, Cassels's Theorem 1.1, and the three printed theorems.")
ST_C = ('\nThese 36 statements are exactly the hypotheses', '\nThese 32 statements are exactly the hypotheses')
ST_D = ("| Pole completeness, the manuscript's Theorem 5.2 | proved in Lean from nine hypotheses and one open statement of H "
        "(`carayolThmAFrob`), with the manuscript's Lemma 5.4 proved from Cassels's Theorem 1.1 "
        "(`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV`) |",
        "| Pole completeness, the manuscript's Theorem 5.2 | proved in Lean from five hypotheses, with the manuscript's "
        f"Lemma 5.4 proved from Cassels's Theorem 1.1 (`{POLE}`) |")
ST_E_OLD = """Lean proves the Cassels–Tate pairing on the curves of Theorem 5.3 and Lemma 5.4), and the seven printed theorems
`es24`, `gzThm73NonTorsionAtLevel`, `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3` and
`tate1974Thm2`, and nothing else. Pole completeness also uses one field of the research bundle, `carayolThmAFrob`.
"""
ST_E_NEW = """Lean proves the Cassels–Tate pairing on the curves of Theorem 5.3 and Lemma 5.4), and the three printed theorems
`es24`, `gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`, and nothing else.
"""
ST_F = ('\n### Pole completeness (9)\n', '\n### Pole completeness (5)\n')
ST_G_OLD = """Pole completeness is the manuscript's Theorem 5.2 for its own pole polynomial (whose solutions give points on its curves
E_ℓ: y² = x(x − ℓ)(x + 3ℓ); `diophantine_zq.tex` lines 976–986 and 1001–1004). Lean proves it from nine statements and
one open statement of H: `hRC`, the manuscript's Theorem 5.3 (the restricted converse), stated over the genuine
2-primary Selmer group; `hCT`, Cassels's Theorem 1.1 as printed (Arithmetic on curves of genus 1. IV, J. reine angew.
Math. 211 (1962), p. 95): an alternating biadditive form on the Tate–Shafarevich group with values in Q/Z and the
one-direction m-criterion, for every elliptic curve over Q, from which Lean derives the Cassels–Tate pairing on the
curves E_ℓ in the form Poonen and Stoll print (Ann. of Math. 150 (1999), Introduction) and from that Lemma 5.4; and
seven printed theorems: `es24` (Ligozat, Courbes modulaires de genre 1, Mém. Soc. Math. France 43 (1975), Theorem 2.2.3
with tables 3.1.3 and 6.3.4: some newform of weight 2 and level 24 has the L-series coefficients of Cremona's curve
24A1, of which the curves E_ℓ are quadratic twists), `gzThm73NonTorsionAtLevel` (Gross and Zagier, Invent. Math. 84
(1986), a consequence of clause 1) of Theorem (7.3), in the form proved in Chapter V), `ddtProp212a` and `ddtThm31ae`
(Darmon, Diamond and Taylor, Current Developments in Mathematics 1995, Proposition 2.12(a) and Theorem 3.1(a), (e)),
`serre1972Sec56a` (Serre, Invent. Math. 15 (1972), §5.6 a)), `alThm3` (Atkin and Lehner, Math. Ann. 185 (1970), Theorem
3) and `tate1974Thm2` (Tate, Invent. Math. 23 (1974), Theorem 2). With the open statement of H `carayolThmAFrob`, the
seven and Serre's §4.1, Remarques 2) (the trace clause), which Lean proves from Tate's theorem
(`ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2`), give a point of infinite order on each curve E_ℓ of
analytic rank one, which suffices for the pole construction
(`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV`).
"""
ST_G_NEW = (
    "Pole completeness is the manuscript's Theorem 5.2 for its own pole polynomial (whose solutions give points on its "
    "curves E_ℓ: y² = x(x − ℓ)(x + 3ℓ); `diophantine_zq.tex` lines 976–986 and 1001–1004). Lean proves it from five "
    "statements: `hRC`, the manuscript's Theorem 5.3 (the restricted converse), stated over the genuine 2-primary "
    "Selmer group; `hCT`, Cassels's Theorem 1.1 as printed (Arithmetic on curves of genus 1. IV, J. reine angew. Math. "
    "211 (1962), p. 95): an alternating biadditive form on the Tate–Shafarevich group with values in Q/Z and the "
    "one-direction m-criterion, for every elliptic curve over Q, from which Lean derives the Cassels–Tate pairing on "
    "the curves E_ℓ in the form Poonen and Stoll print (Ann. of Math. 150 (1999), Introduction) and from that Lemma "
    "5.4; and three printed theorems: `es24` (Ligozat, Courbes modulaires de genre 1, Mém. Soc. Math. France 43 "
    "(1975), Theorem 2.2.3 with tables 3.1.3 and 6.3.4: some newform of weight 2 and level 24 has the L-series "
    "coefficients of Cremona's curve 24A1, of which the curves E_ℓ are quadratic twists), `gzThm73NonTorsionAtLevel` "
    "(Gross and Zagier, Invent. Math. 84 (1986), a consequence of clause 1) of Theorem (7.3), in the form proved in "
    "Chapter V) and `atkinLiTwistNewform` (Atkin and Li, Twists of newforms and pseudo-eigenvalues of W-operators, "
    "Invent. Math. 48 (1978), Theorems 3.1(ii)(b) and 3.2 and Corollary 3.1 at the prime 2, with the textbook fact on "
    "twists by characters of conductor prime to the level at the odd primes: the twist of a newform of weight 2, level "
    "24 and trivial character by the quadratic character of Q(√D), for D odd, squarefree and prime to 3, is a "
    "newform). From `es24` and `atkinLiTwistNewform` Lean derives, for each curve E_ℓ, a newform of weight 2 and "
    "trivial character whose n-th coefficient is the n-th coefficient of L(E_ℓ, s) for every n "
    f"(`{BRIDGE}`); Gross and Zagier's theorem, applied to it, gives a point of infinite order on each curve E_ℓ of "
    f"analytic rank one, which suffices for the pole construction (`{POLE}`).")
ST_H_ANCHOR = '\nhypotheses as before.\n'
ST_H_ADD = (
    "The C+ fold (2026-12-02) replaced `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3` and `tate1974Thm2` by "
    "`atkinLiTwistNewform`, Atkin and Li's theorem on twists of newforms (docs/research/leaf-fold-cplus-1202.md); pole "
    "completeness no longer uses `carayolThmAFrob`, which remains an open statement of H, or the trace clause. The "
    "readings of the five are retired (docs/one-proof/reviews-retired.tsv); all five remain inputs of Appendix E, and "
    "`ddtThm31ae` and `tate1974Thm2` are also inputs of the restricted converse, whose record counts them. The "
    "headline went from 18 LEAF / 18 GLUE of 36 to 15 LEAF / 17 GLUE of 32 open hypotheses.")
ST_I = [('\nAll of the nine but `hRC`, the manuscript', '\nAll of the five but `hRC`, the manuscript'),
        ('The ratings of `hCT` and of the seven\nwere made', 'The ratings of `hCT` and of the three\nwere made'),
        ('no human reading is recorded for any of the nine.\n', 'no human reading is recorded for any of the five.\n')]
ST_J_OLD = """  compatibility in the form of Darmon–Diamond–Taylor (which pole completeness also uses), Pan's theorem on the
  Fontaine–Mazur conjecture, and the Hodge–Tate weights of the Galois representations of modular forms.
"""
ST_J_NEW = ("compatibility in the form of Darmon–Diamond–Taylor, Pan's theorem on the Fontaine–Mazur conjecture, and the "
            "Hodge–Tate weights of the Galois representations of modular forms.")
ST_K_OLD = """  pairing on the curves E_ℓ and the manuscript's Lemma 5.4) and seven printed theorems (Ligozat's newform for Cremona's
  curve 24A1, Gross–Zagier Theorem (7.3), Darmon–Diamond–Taylor Proposition 2.12(a) and Theorem 3.1(a), (e), Serre 1972
  §5.6 a), Atkin–Lehner Theorem 3, Tate 1974 Theorem 2), with the open statement of H `carayolThmAFrob`, through a point
  of infinite order on each curve E_ℓ of analytic rank one. Until the rank fold (2026-11-29) it used the rank-one line
"""
ST_K_NEW = ("pairing on the curves E_ℓ and the manuscript's Lemma 5.4) and three printed theorems (Ligozat's newform for "
            "Cremona's curve 24A1, Gross–Zagier Theorem (7.3), Atkin–Li's theorem on twists of newforms), through a "
            "point of infinite order on each curve E_ℓ of analytic rank one. Until the rank fold (2026-11-29) it used "
            "the rank-one line")
ST19_START = '\n(`ZInQ.Manuscript.RC.Even.AssembledV2.evenScalar32_Ecurve_v2'
ST19_END = '(docs/research/appe-one-level-ratings.md).\n'
ST_APPE_RE = re.compile(
    r"of its (\d+) own printed inputs, (\d+) are LEAF and (\d+) GLUE at the one-level standard(?P<paren> \([^)]*\))?, "
    r"(six|seven) more are shared with the main table and rated there, and (\w+) more are proved in Lean")

# ------------------------------------------------------------------ README.md (root)
RM_A_OLD = """  - seven printed theorems: Ligozat's identification of the newform of Cremona's curve 24A1 (modularity; the curves
    are its quadratic twists), Gross–Zagier's Theorem 7.3, and local statements of Darmon–Diamond–Taylor, Serre,
    Atkin–Lehner and Tate. With Carayol's theorem on the conductor, one of the height estimate's open statements, they
    give a point of infinite order on each curve of analytic rank one, which is all the proof uses of Lemma 5.5.
"""
RM_A_NEW = ("three printed theorems: Ligozat's identification of the newform of Cremona's curve 24A1 (modularity; the "
            "curves are its quadratic twists), Atkin–Li's theorem on twists of newforms, and Gross–Zagier's Theorem "
            "7.3. Lean derives from the first two a newform with the coefficients of each curve's L-series, and "
            "Gross–Zagier's theorem then gives a point of infinite order on each curve of analytic rank one, which is "
            "all the proof uses of Lemma 5.5.")
RM_B = ('proves `ZInQ.FrozenTarget` from 36\n', 'proves `ZInQ.FrozenTarget` from 32\n')
RM_C_OLD = """  the six-contact height estimate (the manuscript's Theorem 4.1). The other nine supply pole completeness (Theorem 5.2):
  the manuscript's Theorem 5.3, Cassels's Theorem 1.1 of 1962 (from which Lean proves the Cassels–Tate pairing on the
  curves `E_ℓ` and Lemma 5.4), and seven printed theorems that, with Carayol's theorem in the form of
  Darmon–Diamond–Taylor (`carayolThmAFrob`, one of the 27), give a point of infinite order on each `E_ℓ` of analytic
  rank one. On 2026-11-29 eight printed theorems replaced Silverman's forward rank-one implication, and Lean then proved
  one of them from another. AI raters classed most of the 27 as published theorems and the rest as consequences of
"""
RM_C_NEW = ("the six-contact height estimate (the manuscript's Theorem 4.1). The other five supply pole completeness "
            "(Theorem 5.2): the manuscript's Theorem 5.3, Cassels's Theorem 1.1 of 1962 (from which Lean proves the "
            "Cassels–Tate pairing on the curves `E_ℓ` and Lemma 5.4), and three printed theorems that give a point of "
            "infinite order on each `E_ℓ` of analytic rank one. On 2026-11-29 eight printed theorems replaced "
            "Silverman's forward rank-one implication, and Lean then proved one of them from another; on 2026-12-02 the "
            "twist fold replaced Breuil–Conrad–Diamond–Taylor's Theorem A by Ligozat's newform, and the C+ fold "
            "replaced five more by Atkin–Li's theorem on twists of newforms. AI raters classed most of the 27 as "
            "published theorems and the rest as consequences of")
RM_D = ('38 from 2026-11-29 to 2026-12-01, and 36 now.', '38 from 2026-11-29 to 2026-12-01, 36 earlier on 2026-12-02, '
                                                       'and 32 now.')

# ------------------------------------------------------------------ docs/research/README.md
RR_AUD = ('## Audits and reviews (56)\n', '## Audits and reviews (57)\n')
RR_ANCHOR = '- **[leaf-fold-routec-1202](leaf-fold-routec-1202.md)** (audit):'
RR_ENTRY = (
    "- **[leaf-fold-cplus-1202](leaf-fold-cplus-1202.md)** (audit): The C+ fold: `ddtProp212a`, `serre1972Sec56a`, "
    "`ddtThm31ae`, `alThm3` and `tate1974Thm2` leave `ZInQ.OneProof.frozenTarget`, replaced by the LEAF row "
    "`atkinLiTwistNewform`: the twist of a newform of weight 2, level 24 and trivial character by the quadratic "
    "character of ℚ(√D), for D odd, squarefree and prime to 3, is a newform (Atkin–Li, Invent. Math. 48 (1978), Thms "
    "3.1(ii)(b) and 3.2 and Cor. 3.1 at the prime 2, read in the GDZ copy, with Li, Math. Ann. 212 (1975), Thm 3, and "
    "the textbook fact on twists of conductor prime to the level at the odd primes). Lean derives from it and `es24` a "
    f"newform with the coefficients of L(E_ℓ, s) at every n (`{BRIDGE}`), to which Gross–Zagier applies directly; pole "
    "completeness no longer uses `carayolThmAFrob` or the trace clause. 36 → 32 open hypotheses, 15 LEAF / 17 GLUE; "
    "the five remain inputs of Appendix E, and `ddtThm31ae` and `tate1974Thm2` of the restricted converse. Lean: "
    f"{LEANFILES}. *AI readers from page images of the GDZ copies, three model families with a mechanical quote check; "
    "no person has read these pages.*")
RR_APPE_RE = re.compile(
    r"of its (\d+) own inputs, (\d+) LEAF and (\d+) GLUE, with the basis or residual of each(?P<paren> \([^)]*\))?; "
    r"(six|seven) more are shared with the main table and rated there, and (\w+) more are proved in Lean")
RR_APPE_CAVEAT_OLD = 'every LEAF input has the full reading set that a fold requires'
RR_HRC_RE = re.compile(
    r"the restricted converse's (\d+) printed inputs at the MS7\.8 headline, rated at the one-level standard with "
    r"textbook facts known: (\d+) LEAF and (\d+) GLUE, with the basis or residual of each; two more inputs, "
    r"`tate1974Thm2` and `ddtThm31ae`, are rated in the main table")

# ------------------------------------------------------------------ App E record
AE_COUNT_RE = re.compile(
    r"\*\*(\d+) printed inputs of its own: (\d+) LEAF and (\d+) GLUE\.\*\* (Six|Seven) more inputs are shared with the "
    r"main table and rated there, and (\w+) more are proved in Lean on main\.")
# R8 state of the three inputs that move into App E's own list: quote-check totals once complete (integrator's ruling)
R8_DONE = {'serre1972Sec56a': '23 E, 5 EAL, 13 m, 0 M of 41 checked; 0 N/C',
           'alThm3': '1 E, 0 EAL, 21 m, 2 M of 27 checked; 0 N/C',
           'ddtProp212a': '56 E, 3 EAL, 4 m, 0 M of 63 checked; 1 N/C'}
MOVED = ['ddtProp212a', 'serre1972Sec56a', 'alThm3']
OPEN = [f for f in MOVED if f not in R8_DONE]
AE_R8_OLD = '**Every LEAF input below has a complete set.**'
if len(OPEN) == 2:
    AE_R8_NEW = ('**Every LEAF input below has a complete set, except two of the three inputs that moved from the main '
                 f'table on 2026-12-02, `{OPEN[0]}` and `{OPEN[1]}`, whose reading sets are in progress.**')
    CAVEAT_NEW = (f'every LEAF input but two (`{OPEN[0]}` and `{OPEN[1]}`, whose reading sets are in progress) has the '
                  'full reading set that a fold requires')
elif len(OPEN) == 1:
    AE_R8_NEW = ('**Every LEAF input below has a complete set, except one of the three inputs that moved from the main '
                 f'table on 2026-12-02, `{OPEN[0]}`, whose reading set is in progress.**')
    CAVEAT_NEW = (f'every LEAF input but one (`{OPEN[0]}`, whose reading set is in progress) has the full reading set '
                  'that a fold requires')
elif len(OPEN) == 0:
    AE_R8_NEW = None
    CAVEAT_NEW = None
else:
    raise SystemExit('R8_DONE must cover at least one of the three moved inputs')


def r8_cell(f):
    return (f'| complete (quote check: {R8_DONE[f]}; no substantive mismatch) |' if f in R8_DONE else '| in progress |')


AE_SCOPE = ('- inputs that are also hypotheses of the main table are rated there;\n',
            '- inputs that are also hypotheses of the main table are rated there;\n'
            "- inputs that are also inputs of the restricted converse's record are counted there;\n")
AE_SHARED = [
    ("\n`ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3`, `tateThm2` (the main table's `tate1974Thm2`) and "
     "`carayolThmAFrob` are the same constants as hypotheses of the main table, which rates them "
     "(docs/one-proof/kinds.tsv).",
     "\n`carayolThmAFrob` is the same constant as a hypothesis of the main table, which rates it "
     "(docs/one-proof/kinds.tsv)."),
    ("\n`hES` (the main table's `es24`), `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3`, `tateThm2` (the main "
     "table's `tate1974Thm2`) and `carayolThmAFrob` are the same constants as hypotheses of the main table, which "
     "rates them (docs/one-proof/kinds.tsv).",
     "\n`hES` (the main table's `es24`) and `carayolThmAFrob` are the same constants as hypotheses of the main table, "
     "which rates them (docs/one-proof/kinds.tsv)."),
]
AE_HRC_SECTION = (
    "## Shared with the restricted converse's record (2)\n\n"
    "`ddtThm31ae` and `tateThm2` (the main table's former `tate1974Thm2`) are the same constants as inputs of the "
    "restricted converse, whose record rates and counts them (docs/research/hrc-one-level-ratings.md). Both were "
    "hypotheses of the main table until 2026-12-02.\n\n")
AE_LEAN_H = '## Proved in Lean on main (not counted)\n'
AE_ROWS = [
    "| `ddtProp212a` | Darmon–Diamond–Taylor, Fermat's Last Theorem (Current Developments in Mathematics 1995), Prop. "
    "2.12 (a), p. 57, read in the authors' revision of 9 September 2007 (definitions pp. 50, 51, 54, 56; proof sketch "
    "p. 58). The facts its proof takes from Serre, *Abelian ℓ-adic Representations*, App. A.1 to Ch. IV, are standard "
    "facts about the Tate curve's ℓ-adic representations, counted as textbook facts, with Serre, *Corps locaux*, Ch. IV, "
    "§3 (cited on p. 51), for the upper-numbering filtration of inertia that the wild-inertia step uses, as are, at "
    "every residue "
    "characteristic, that multiplicative reduction gives |j| > 1 and that the reduction is split if and only if "
    "−c₄/c₆ is a square (Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, §§3–5). Rated LEAF "
    "in the main table until 2026-12-02 (docs/research/hrank-twist-readings-1129.md, row R2). " + r8_cell('ddtProp212a'),
    "| `serre1972Sec56a` | Serre, Invent. Math. 15 (1972), §5.6 a), pp. 311–312. Every load-bearing step maps to "
    "standard textbook results (Silverman, *The Arithmetic of Elliptic Curves*, VII.5.5, with Cor. A.1.4 at residue "
    "characteristic 2, and VII.7.1) or to Serre–Tate, Ann. of Math. 88 (1968), Thm 2 (i) and (ii) and Cor. 2 (a), "
    "pp. 496–497, read on page images; the case ℓ = 2 with ℓ′ = 4 is a Lean theorem (fork PR #309); the remaining steps "
    "are standard local-field facts, and the passage to ℚ_p^nr is a routine reading step that the print leaves "
    "implicit. Rated LEAF in the main table until 2026-12-02 (docs/research/hrank-twist-readings-1129.md, row R3). "
    + r8_cell('serre1972Sec56a'),
    "| `alThm3` | Atkin–Lehner, Math. Ann. 185 (1970), Thm 3, p. 147: every clause, every weight 2k with k ≥ 1, trivial "
    "character, read on page images of the printed journal. Its citations (Gantmacher, p. 291; Gunning and Lehner as "
    "background) are textbooks. Rated LEAF in the main table until 2026-12-02 "
    "(docs/research/hrank-twist-readings-1129.md, row R5). " + r8_cell('alThm3'),
]

# ------------------------------------------------------------------ census note
CN_PREFIX = '| `ddtThm31ae` |'
CN = ('| A weakening; no count effect. |',
      '| A weakening; no count effect. Removed from the main table on 2026-12-02 (docs/research/leaf-fold-cplus-1202.md); '
      'still an input of the restricted converse and of Appendix E. |')

CREDIT_ROW = '\t'.join([
    "ddtProp212a, serre1972Sec56a, ddtThm31ae, alThm3, tate1974Thm2: replaced by atkinLiTwistNewform (Atkin–Li, "
    f"Invent. Math. 48, Thms 3.1, 3.2, Cor. 3.1) with es24 ({BRIDGE})",
    'proof', 'project', 'yes', '', f'https://github.com/Deicyde/diophantine-z-q/pull/{PR}', 'cplus-fold', ''])


def block_sub(s, old, new_text, rel, indent='', first=None, width=120):
    """Replace the exact block `old` (whole lines) by `new_text` refilled at `width`."""
    return sub(s, old, fill(new_text, indent, first, width) + '\n', rel)


def main():
    # restricted converse's record (read only): the C+ edition must already be applied
    hrec = rd('docs/research/hrc-one-level-ratings.md')
    if HRC_REC_OLD in hrec:
        die('hrc-one-level-ratings.md still says two inputs are shared with the main table; apply its C+ edition first')
    m = one_match(HRC_REC_RE, hrec, 'hrc-one-level-ratings.md')
    hn, hl, hg = int(m.group(1)), int(m.group(2)), int(m.group(3))

    # kinds.tsv
    rel = 'docs/one-proof/kinds.tsv'
    k = rd(rel).split('\n')
    if any(l.startswith('frozenTarget\tatkinLiTwistNewform\t') for l in k):
        die(f'{rel}: atkinLiTwistNewform row already present')
    gz = [i for i, l in enumerate(k) if l.startswith('frozenTarget\tgzThm73NonTorsionAtLevel\t')]
    if len(gz) != 1:
        die(f'{rel}: gzThm73NonTorsionAtLevel rows {len(gz)}')
    g = gz[0]
    for j, f in enumerate(FIVE):
        if not k[g + 1 + j].startswith('frozenTarget\t' + f + '\t'):
            die(f'{rel}: line {g + 2 + j} is not the {f} row (expected the five rows right after gzThm73NonTorsionAtLevel)')
        if sum(1 for l in k if l.startswith('frozenTarget\t' + f + '\t')) != 1:
            die(f'{rel}: {f} rows not exactly one')
    if len(ATKIN_ROW.split('\t')) != 13:
        die('atkinLiTwistNewform row does not have 13 columns')
    k = k[:g + 1] + [ATKIN_ROW] + k[g + 6:]
    hr = [i for i, l in enumerate(k) if l.startswith('frozenTarget\thRC\t')]
    if len(hr) != 1:
        die(f'{rel}: hRC rows {len(hr)}')
    c = k[hr[0]].split('\t')
    m = one_match(HRC_CLAUSE_RE, c[3], rel + ' (hRC flag)')
    n0, l0, g0 = int(m.group(2)), int(m.group(3)), int(m.group(4))
    if (hn, hl, hg) != (n0 + 2, l0 + 1, g0 + 1):
        die(f'hRC record count {hn}/{hl}/{hg} is not main clause {n0}/{l0}/{g0} plus 2/1/1')
    c[3] = c[3][:m.start()] + (f'2026-12-02: {hn} printed inputs at the MS7.8 headline: {hl} LEAF, {hg} GLUE; '
                               '`tate1974Thm2` and `ddtThm31ae` are now hRC-own inputs (also App E inputs, counted '
                               'once in the hRC record)') + c[3][m.end():]
    if not c[7].endswith('strict and strictest GLUE unchanged'):
        die(f'{rel}: hRC rated_by does not end as expected')
    c[7] += (f'; 2026-12-02 (delegated): the subtree\'s count updated to {hl} LEAF, {hg} GLUE of {hn} printed inputs, '
             '`tate1974Thm2` and `ddtThm31ae` counted in it since they left this table in the C+ fold; strict and '
             'strictest GLUE unchanged')
    k[hr[0]] = '\t'.join(c)
    gzc = k[g].split('\t')
    gzc[3] = sub(gzc[3], *GZ_ALTHM3, rel + ' (gz flag)')
    k[g] = '\t'.join(gzc)
    for f in ['ddtProp212a', 'serre1972Sec56a']:
        if any(f in l for l in k if not l.startswith('frozenTarget\tatkinLiTwistNewform\t')):
            die(f'{rel}: another row still mentions {f}; decide before folding')
    wr(rel, '\n'.join(k))

    # STATUS.md
    rel = 'STATUS.md'
    s = rd(rel)
    s = block_sub(s, ST_A_OLD, ST_A_NEW, rel, indent='  ')
    s = block_sub(s, ST_B_OLD, ST_B_NEW, rel, indent='  ', first='')
    s = sub(s, *ST_C, rel)
    s = sub(s, *ST_D, rel)
    s = sub(s, ST_E_OLD, ST_E_NEW, rel)
    s = sub(s, *ST_F, rel)
    s = block_sub(s, ST_G_OLD, ST_G_NEW, rel)
    s = sub(s, ST_H_ANCHOR, ST_H_ANCHOR + fill(ST_H_ADD) + '\n', rel)
    s = sub(s, *ST_I[0], rel)
    s = sub(s, *ST_I[1], rel)
    s = sub(s, *ST_I[2], rel)
    s = block_sub(s, ST_J_OLD, ST_J_NEW, rel, indent='  ')
    s = block_sub(s, ST_K_OLD, ST_K_NEW, rel, indent='  ')
    if s.count(ST19_START) != 1:
        die(f'{rel}: App E sentence start found {s.count(ST19_START)} times')
    i = s.find(ST19_START)
    j = s.find(ST19_END, i)
    if j < 0:
        die(f'{rel}: App E sentence end not found')
    j += len(ST19_END)
    t = joined(s[i + 1:j])
    m = one_match(ST_APPE_RE, t, rel + ' (App E sentence)')
    own, leaf, glue, sh, lean = int(m.group(1)), int(m.group(2)), int(m.group(3)), NUM[m.group(5)], m.group(6)
    t = t[:m.start()] + (f"of its {own + 3} own printed inputs, {leaf + 3} are LEAF and {glue} GLUE at the one-level "
                         f"standard{m.group('paren') or ''}, {more_is(sh - 5)} shared with the main table and rated "
                         "there, two more are shared with the restricted converse and counted there, and "
                         f"{lean} more are proved in Lean") + t[m.end():]
    s = s[:i + 1] + fill(t) + '\n' + s[j:]
    wr(rel, s)

    # README.md
    rel = 'README.md'
    r = rd(rel)
    r = block_sub(r, RM_A_OLD, RM_A_NEW, rel, indent='    ', first='  - ', width=118)
    r = sub(r, *RM_B, rel)
    r = block_sub(r, RM_C_OLD, RM_C_NEW, rel, indent='  ')
    r = sub(r, *RM_D, rel)
    wr(rel, r)

    # docs/research/README.md
    rel = 'docs/research/README.md'
    r = rd(rel)
    r = sub(r, *RR_AUD, rel)
    r = sub(r, RR_ANCHOR, RR_ENTRY + '\n' + RR_ANCHOR, rel)
    m = one_match(RR_APPE_RE, r, rel + ' (App E entry)')
    own2, leaf2, glue2, sh2, lean2 = int(m.group(1)), int(m.group(2)), int(m.group(3)), NUM[m.group(5)], m.group(6)
    if (own2, leaf2, glue2, sh2, lean2) != (own, leaf, glue, sh, lean):
        die(f'{rel}: App E entry counts differ from STATUS')
    r = r[:m.start()] + (f"of its {own + 3} own inputs, {leaf + 3} LEAF and {glue} GLUE, with the basis or residual of "
                         f"each{m.group('paren') or ''}; {more_is(sh - 5)} shared with the main table and rated there, "
                         "two more are shared with the restricted converse's record and counted there, and "
                         f"{lean} more are proved in Lean") + r[m.end():]
    if CAVEAT_NEW:
        r = sub(r, RR_APPE_CAVEAT_OLD, CAVEAT_NEW, rel)
    m = one_match(RR_HRC_RE, r, rel + ' (hrc entry)')
    if (int(m.group(1)), int(m.group(2)), int(m.group(3))) != (n0, l0, g0):
        die(f'{rel}: hrc entry counts differ from the kinds hRC clause')
    r = r[:m.start()] + (f"the restricted converse's {hn} printed inputs at the MS7.8 headline, rated at the one-level "
                         f"standard with textbook facts known: {hl} LEAF and {hg} GLUE, with the basis or residual of "
                         "each; `tate1974Thm2` and `ddtThm31ae` are now hRC-own inputs (also App E inputs, counted once "
                         "in the hRC record)") + r[m.end():]
    wr(rel, r)

    # App E record
    rel = 'docs/research/appe-one-level-ratings.md'
    a = rd(rel)
    m = one_match(AE_COUNT_RE, a, rel)
    an, al, ag, ash, alean = int(m.group(1)), int(m.group(2)), int(m.group(3)), NUM[m.group(4).lower()], m.group(5)
    if (an, al, ag, ash, alean) != (own, leaf, glue, sh, lean):
        die(f'{rel}: count line differs from STATUS ({an}/{al}/{ag}/{ash}/{alean} vs {own}/{leaf}/{glue}/{sh}/{lean})')
    a = a[:m.start()] + (f"**{own + 3} printed inputs of its own: {leaf + 3} LEAF and {glue} GLUE.** "
                         f"{more_shared(sh - 5, True)} shared with the main table and rated there, two more are shared "
                         "with the restricted converse's record and counted there, and "
                         f"{lean} more are proved in Lean on main. `ddtProp212a`, `serre1972Sec56a` and `alThm3` were "
                         "shared with the main table until 2026-12-02, when the main table replaced them by "
                         "`atkinLiTwistNewform` (the C+ fold); Appendix E still takes them, so they are counted "
                         "here.") + a[m.end():]
    if AE_R8_NEW:
        a = sub(a, AE_R8_OLD, AE_R8_NEW, rel)
    a = sub(a, *AE_SCOPE, rel)
    a = sub(a, f'## LEAF ({leaf})\n', f'## LEAF ({leaf + 3})\n', rel)
    a = sub(a, f'## Shared with the main table ({sh})\n', f'## Shared with the main table ({sh - 5})\n', rel)
    hits = [x for x in AE_SHARED if a.count(x[0]) == 1]
    if len(hits) != 1:
        die(f'{rel}: shared paragraph matches {len(hits)} known forms')
    a = sub(a, *hits[0], rel)
    a = sub(a, AE_LEAN_H, AE_HRC_SECTION + AE_LEAN_H, rel)
    lines = a.split('\n')
    lh = [x for x, l in enumerate(lines) if l == f'## LEAF ({leaf + 3})']
    gh = [x for x, l in enumerate(lines) if l.startswith('## GLUE (')]
    if len(lh) != 1 or len(gh) != 1 or gh[0] < lh[0]:
        die(f'{rel}: LEAF / GLUE headings not found in order')
    rows = [x for x in range(lh[0], gh[0]) if lines[x].startswith('| `')]
    if len(rows) != leaf:
        die(f'{rel}: LEAF table has {len(rows)} rows, expected {leaf}')
    lines = lines[:rows[-1] + 1] + AE_ROWS + lines[rows[-1] + 1:]
    wr(rel, '\n'.join(lines))

    # census note
    rel = 'docs/research/glue-consumer-census-1202.md'
    cl = rd(rel).split('\n')
    hit = [x for x, l in enumerate(cl) if l.startswith(CN_PREFIX)]
    if len(hit) != 1 or not cl[hit[0]].endswith(CN[0]):
        die(f'{rel}: ddtThm31ae row not found once with the expected last cell')
    cl[hit[0]] = cl[hit[0]][:-len(CN[0])] + CN[1]
    wr(rel, '\n'.join(cl))

    # reviews.tsv -> reviews-retired.tsv
    rv = rd('docs/one-proof/reviews.tsv').split('\n')
    moved = []
    for f in FIVE:
        rows_f = [l for l in rv if l.startswith(f + '\t')]
        if len(rows_f) != REVIEW_ROWS[f]:
            die(f'reviews.tsv: {f} rows {len(rows_f)}, expected {REVIEW_ROWS[f]}')
        moved += rows_f
    keep = [l for l in rv if not any(l.startswith(f + '\t') for f in FIVE)]
    wr('docs/one-proof/reviews.tsv', '\n'.join(keep))
    rt = rd('docs/one-proof/reviews-retired.tsv')
    if not rt.endswith('\n'):
        die('reviews-retired.tsv does not end with a newline')
    wr('docs/one-proof/reviews-retired.tsv', rt + '\n'.join(moved) + '\n')

    # credits.tsv
    cr = rd('docs/one-proof/credits.tsv')
    if not cr.endswith('\n'):
        die('credits.tsv does not end with a newline')
    if 'cplus-fold' in cr:
        die('credits.tsv already has a cplus-fold row')
    wr('docs/one-proof/credits.tsv', cr + CREDIT_ROW + '\n')
    print(f'records applied: kinds.tsv (5 rows -> atkinLiTwistNewform; hRC clause {n0}/{l0}/{g0} -> {hn}/{hl}/{hg}; gz '
          f'note), STATUS.md (13), README.md (4), docs/research/README.md (4), appe-one-level-ratings.md ({own} -> '
          f'{own + 3} own, {leaf} -> {leaf + 3} LEAF, shared {sh} -> {sh - 5} + 2 with hRC), census note (1), '
          f'reviews.tsv -> reviews-retired.tsv ({len(moved)} rows), credits.tsv (+1 row)')


if __name__ == '__main__':
    main()
