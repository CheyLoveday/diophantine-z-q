#!/usr/bin/env python3
"""Route C fold records (list 18, edition 4): replace `bcdtThmAPrinted` by `es24` in the main table's records, on
post-AbProj, post-add5 main. Named files only; every substitution asserted (exact count); the AbProj fold's pattern.
Run from anywhere, before scripts/one_proof/render_open.py:

    python3 routec_records.py <repo-root> <pr-number>

Edits: docs/one-proof/kinds.tsv, STATUS.md (hand-written parts), README.md, docs/research/README.md,
docs/research/appe-one-level-ratings.md, docs/research/glue-consumer-census-1202.md, docs/one-proof/reviews.tsv,
docs/one-proof/reviews-retired.tsv, docs/one-proof/credits.tsv. DECISIONS.md is not touched.

App E (edition 3 of this script): if App E's record still counts `bcdtThmAPrinted` as shared (edition v2.18), App E
keeps it as its own GLUE input (24 own, 19 / 5, 6 shared), exactly as edition 1 did; if App E's record already has
`hES` (`ES24`) as an own LEAF input (editions v2.19 or v2.20), `hES` becomes shared with the main table's new `es24`:
own and LEAF counts drop by one, shared goes from six to seven, and the GLUE and Lean counts are read from the record
and kept. Every other edit is the same in all cases.
"""
import re
import os
import sys
import textwrap

ROOT, PR = sys.argv[1], sys.argv[2]
THM = 'ZInQ.Manuscript.PoleS12.HRankV1.newformOfCurves_of_es24'
LEANFILES = 'ZInQKernel/Contrib/OneProof/HRankV1/RouteC/Fold.lean'


def die(msg):
    print('routec_records: ' + msg)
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


def fill(t, indent=''):
    return textwrap.fill(t, width=120, initial_indent=indent, subsequent_indent=indent, break_long_words=False,
                         break_on_hyphens=False)


# ------------------------------------------------------------------ kinds.tsv
ES24_ROW = '\t'.join([
    'frozenTarget', 'es24', 'published',
    "reading at one level, textbook facts known (2026-12-02): LEAF: G. Ligozat, Courbes modulaires de genre 1, Thm "
    "2.2.3 (p. 18), with tables 3.1.3 (p. 31) and 6.3.4 (p. 71), read in the Numdam copy: some normalized newform of "
    "weight 2, level 24 and trivial character (by Ligozat, the η-product η(2τ)η(4τ)η(6τ)η(12τ)) has, for every n > 0, "
    "n-th q-coefficient equal to the n-th Dirichlet coefficient of L(E₁, s), E₁ = `curve 1` = [0, 2, 0, −3, 0] (24A1); "
    "the textbook facts it rests on are Fricke, Die elliptischen Funktionen und ihre Anwendungen II (1922), p. 455, "
    "the Eichler–Shimura relation with Igusa's good reduction of X_0(N), Hecke theory as in Ogg, and the η-quotient "
    "criterion (Ono, The Web of Modularity, Thms 1.64–1.65), whose hypotheses are verified; the check at the bad "
    "primes ((4.3.4): a₂ = 0, a cusp; a₃ = −1, a non-split node) is a routine computation on printed data, re-derived "
    "by all three lenses; three independent lenses on three model families, with a mechanical quote check; it "
    "replaces `bcdtThmAPrinted`, whose use for the curves E_ℓ the Lean proof now derives from this row by quadratic "
    "twisting (docs/research/leaf-fold-routec-1202.md)",
    'LEAF', 'LEAF',
    "G. Ligozat, Courbes modulaires de genre 1, Mém. Soc. Math. France 43 (1975), Thm 2.2.3, p. 18, with tables "
    "3.1.3, p. 31, and 6.3.4, p. 71, read in the Numdam copy; textbook facts: R. Fricke, Die elliptischen Funktionen "
    "und ihre Anwendungen II (1922), p. 455; K. Ono, The Web of Modularity, CBMS Reg. Conf. Ser. Math. 102 (2004), "
    "Thms 1.64–1.65",
    "2026-12-02 (delegated): LEAF in both columns at the one-level standard: Ligozat's Thm 2.2.3 with tables 3.1.3 "
    "and 6.3.4, read in the Numdam copy by three lenses on three model families with a mechanical quote check; the "
    "bad-prime check re-derived by all three lenses; replaces bcdtThmAPrinted (fold of 2026-12-02, "
    "docs/research/leaf-fold-routec-1202.md)",
    '', '', '', 'note', 'Deicyde/diophantine-z-q#127'])
BCDT_REASON_PREFIX = ("reading at one level, textbook facts known (2026-11-30): GLUE: its first-level citations "
                      "Langlands–Tunnell (no lawful copy known for Tunnell), Manoharmayum and Ekedahl (no lawful "
                      "copies known) are not read;")

# ------------------------------------------------------------------ STATUS.md
ST_2A = ("(Breuil–Conrad–Diamond–Taylor's Theorem A, Gross–Zagier's", "(Ligozat's newform for Cremona's curve 24A1, "
                                                                     "Gross–Zagier's")
ST_2B = ("\n`bcdtThmAPrinted`, `gzThm73NonTorsionAtLevel`, `ddtProp212a`", "\n`es24`, `gzThm73NonTorsionAtLevel`, "
                                                                           "`ddtProp212a`")
ST_2C_OLD = """seven printed theorems: `bcdtThmAPrinted` (Breuil, Conrad, Diamond and Taylor, J. Amer. Math. Soc. 14 (2001), Theorem A,
with condition (2) of the Introduction), `gzThm73NonTorsionAtLevel` (Gross and Zagier, Invent. Math. 84 (1986), a
consequence of clause 1) of Theorem (7.3), in the form proved in Chapter V), `ddtProp212a` and `ddtThm31ae` (Darmon,
Diamond and Taylor, Current Developments in Mathematics 1995, Proposition 2.12(a) and Theorem 3.1(a), (e)),
"""
ST_2C_NEW = """seven printed theorems: `es24` (Ligozat, Courbes modulaires de genre 1, Mém. Soc. Math. France 43 (1975), Theorem 2.2.3
with tables 3.1.3 and 6.3.4: some newform of weight 2 and level 24 has the L-series coefficients of Cremona's curve
24A1, of which the curves E_ℓ are quadratic twists), `gzThm73NonTorsionAtLevel` (Gross and Zagier, Invent. Math. 84
(1986), a consequence of clause 1) of Theorem (7.3), in the form proved in Chapter V), `ddtProp212a` and `ddtThm31ae`
(Darmon, Diamond and Taylor, Current Developments in Mathematics 1995, Proposition 2.12(a) and Theorem 3.1(a), (e)),
"""
ST_2D_ANCHOR = '\ncount did not change.\n'
ST_2D_ADD = """The twist fold (2026-12-02) replaced `bcdtThmAPrinted`, Breuil, Conrad, Diamond and Taylor's Theorem A, by `es24`,
Ligozat's identification of the newform of Cremona's curve 24A1, of which the curves E_ℓ are quadratic twists
(docs/research/leaf-fold-routec-1202.md); the readings of `bcdtThmAPrinted` are retired
(docs/one-proof/reviews-retired.tsv), and the headline went from 17 LEAF / 19 GLUE to 18 LEAF / 18 GLUE, with 36 open
hypotheses as before.
"""
ST_2E_OLD = """(`ZInQ.Manuscript.RC.Even.AssembledV2.evenScalar32_Ecurve_v218`, fork PRs #370 and #380): of its 23 own printed inputs,
19 are LEAF and 4 GLUE at the one-level standard, seven more are shared with the main table and rated there, and seven
more are proved in Lean; it also assumes its main hypothesis, which collects Kato's inputs (GLUE), and one input
awaiting the maintainer (docs/research/appe-one-level-ratings.md).
"""
ST_2E_FROM = ("of its 23 own printed inputs, 19 are LEAF and 4 GLUE at the one-level standard, seven more are shared",
              "of its 24 own printed inputs, 19 are LEAF and 5 GLUE at the one-level standard (`bcdtThmAPrinted` among "
              "them until a later edition re-points it to `es24`), six more are shared")
ST_2F_OLD = """  pairing on the curves E_ℓ and the manuscript's Lemma 5.4) and seven printed theorems (BCDT Theorem A, Gross–Zagier
  Theorem (7.3), Darmon–Diamond–Taylor Proposition 2.12(a) and Theorem 3.1(a), (e), Serre 1972 §5.6 a),
  Atkin–Lehner Theorem 3, Tate 1974 Theorem 2), with the open statement of H `carayolThmAFrob`, through a point of
  infinite order on each curve E_ℓ of analytic rank one. Until the rank fold (2026-11-29) it used the rank-one line
"""
ST_2F_NEW = """  pairing on the curves E_ℓ and the manuscript's Lemma 5.4) and seven printed theorems (Ligozat's newform for Cremona's
  curve 24A1, Gross–Zagier Theorem (7.3), Darmon–Diamond–Taylor Proposition 2.12(a) and Theorem 3.1(a), (e), Serre 1972
  §5.6 a), Atkin–Lehner Theorem 3, Tate 1974 Theorem 2), with the open statement of H `carayolThmAFrob`, through a point
  of infinite order on each curve E_ℓ of analytic rank one. Until the rank fold (2026-11-29) it used the rank-one line
"""

# ------------------------------------------------------------------ README.md (root)
RM_OLD = """  - seven printed theorems: Breuil–Conrad–Diamond–Taylor's Theorem A (modularity), Gross–Zagier's Theorem 7.3,
    and local statements of Darmon–Diamond–Taylor, Serre, Atkin–Lehner and Tate. With Carayol's theorem on the
    conductor, one of the height estimate's open statements, they give a point of infinite order on each curve
    of analytic rank one, which is all the proof uses of Lemma 5.5.
"""
RM_NEW = """  - seven printed theorems: Ligozat's identification of the newform of Cremona's curve 24A1 (modularity; the curves
    are its quadratic twists), Gross–Zagier's Theorem 7.3, and local statements of Darmon–Diamond–Taylor, Serre,
    Atkin–Lehner and Tate. With Carayol's theorem on the conductor, one of the height estimate's open statements, they
    give a point of infinite order on each curve of analytic rank one, which is all the proof uses of Lemma 5.5.
"""

# ------------------------------------------------------------------ docs/research/README.md
RR_AUD = ('## Audits and reviews (55)\n', '## Audits and reviews (56)\n')
RR_ANCHOR = '- **[leaf-review-a](leaf-review-a.md)** (audit):'
RR_ENTRY = (
    "- **[leaf-fold-routec-1202](leaf-fold-routec-1202.md)** (audit): The twist fold: `bcdtThmAPrinted` "
    "(Breuil–Conrad–Diamond–Taylor, Theorem A) leaves `ZInQ.OneProof.frozenTarget`, replaced by the LEAF row `es24`: "
    "some newform of weight 2 and level 24 has the L-series coefficients of Cremona's curve 24A1 (Ligozat, Courbes "
    "modulaires de genre 1, Mém. Soc. Math. France 43 (1975), Thm 2.2.3 with tables 3.1.3 and 6.3.4, read in the "
    f"Numdam copy), and Lean derives the curves E_ℓ from it as quadratic twists (`{THM}`); 36 open hypotheses as "
    f"before, 18 LEAF / 18 GLUE. Lean: `{LEANFILES}`. *AI readers from page images of the Numdam copy, three model "
    "families with a mechanical quote check; no person has read these pages.*")
RR_APPE = ("of its 23 own inputs, 19 LEAF and 4 GLUE, with the basis or residual of each; seven more are shared with the "
           "main table and rated there",
           "of its 24 own inputs, 19 LEAF and 5 GLUE, with the basis or residual of each (`bcdtThmAPrinted` among them "
           "until a later edition re-points it to the main table's `es24`); six more are shared with the main table "
           "and rated there")

# ------------------------------------------------------------------ App E record
AE_COUNT = ("**23 printed inputs of its own: 19 LEAF and 4 GLUE.** Seven more inputs are shared with the main table and "
            "rated there, and seven more are proved in Lean on main.",
            "**24 printed inputs of its own: 19 LEAF and 5 GLUE.** Six more inputs are shared with the main table and "
            "rated there, and seven more are proved in Lean on main. `bcdtThmAPrinted` was shared with the main table "
            "until 2026-12-02, when the main table replaced it by `es24`; Appendix E's edition v2.18 still takes it, so "
            "it is counted here until a later edition re-points it to `es24`.")
AE_GLUE_H = ('## GLUE (4)\n', '## GLUE (5)\n')
AE_SHARED_H = ('## Shared with the main table (7)\n', '## Shared with the main table (6)\n')
AE_SHARED = ("`bcdtThmAPrinted`, `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3`, `tateThm2` (the main "
             "table's `tate1974Thm2`) and `carayolThmAFrob` are the same constants",
             "`ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3`, `tateThm2` (the main table's `tate1974Thm2`) "
             "and `carayolThmAFrob` are the same constants")
AE_BCDT_ROW = (
    "| `bcdtThmAPrinted` | Breuil–Conrad–Diamond–Taylor, J. Amer. Math. Soc. 14 (2001), Theorem A with condition (2), "
    "read in the authors' final manuscript. Its first-level citations, Langlands–Tunnell (no lawful copy known for "
    "Tunnell), Manoharmayum and Ekedahl (no lawful copies known), are not read. Rated GLUE in the main table until "
    "2026-12-02; counted here until a later edition of Appendix E re-points this input to `es24`. |")

# ------------------------------------------------------------------ census note
CN = ("A narrowing to quadratic twists of Cremona's curve 24a1 is in progress; a record will follow when it lands.",
      "Replaced in the main table by `es24` on 2026-12-02 (docs/research/leaf-fold-routec-1202.md).")

# ------------------------------------------------------------------ App E already at edition v2.19
AE_HES_ROW = '| `hES` (`ES24`) |'
AE_HES_COUNT_RE = re.compile(
    r"\*\*(\d+) printed inputs of its own: (\d+) LEAF and (\d+) GLUE\.\*\* Six more inputs are shared with the main "
    r"table and rated there, and (\w+) more are proved in Lean on main\. `hES` \(`ES24`\) is counted here until the "
    r"main table takes the same constant as its hypothesis `es24`\.")
ST_HES_RE = re.compile(
    r"of its (\d+) own printed inputs, (\d+) are LEAF and (\d+) GLUE at the one-level standard \(`ES24` among the LEAF "
    r"inputs until the main table takes it as `es24`\), six more are shared")
RR_HES_RE = re.compile(
    r"of its (\d+) own inputs, (\d+) LEAF and (\d+) GLUE, with the basis or residual of each \(`ES24` among the LEAF "
    r"inputs until the main table takes it as `es24`\); six more are shared with the main table and rated there")
AE19_SHARED = ("`ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3`, `tateThm2` (the main table's `tate1974Thm2`) "
               "and `carayolThmAFrob` are the same constants",
               "`hES` (the main table's `es24`), `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3`, `tateThm2` "
               "(the main table's `tate1974Thm2`) and `carayolThmAFrob` are the same constants")
ST19_START = '\n(`ZInQ.Manuscript.RC.Even.AssembledV2.evenScalar32_Ecurve_v2'
ST19_END = '(docs/research/appe-one-level-ratings.md).\n'


def one_match(rx, s, rel):
    m = list(rx.finditer(s))
    if len(m) != 1:
        die(f'{rel}: pattern {rx.pattern[:60]!r} matched {len(m)} times, expected 1')
    return m[0]


def status_block19(s, rel):
    if s.count(ST19_START) != 1:
        die(f'{rel}: App E sentence start found {s.count(ST19_START)} times')
    i = s.find(ST19_START)
    j = s.find(ST19_END, i)
    if j < 0:
        die(f'{rel}: App E sentence end not found')
    j += len(ST19_END)
    joined = ' '.join(s[i + 1:j].strip().split('\n'))
    m = one_match(ST_HES_RE, joined, rel + ' (App E sentence)')
    own, leaf, glue = int(m.group(1)), int(m.group(2)), int(m.group(3))
    new = (f'of its {own - 1} own printed inputs, {leaf - 1} are LEAF and {glue} GLUE at the one-level standard, seven '
           'more are shared')
    joined = joined[:m.start()] + new + joined[m.end():]
    return s[:i + 1] + fill(joined) + '\n' + s[j:]


CREDIT_ROW = '\t'.join([
    "bcdtThmAPrinted: replaced by es24 (Ligozat, Mém. Soc. Math. France 43, Thm 2.2.3) through quadratic twists of "
    f"Cremona's 24A1 ({THM})",
    'proof', 'project', 'yes', '', f'https://github.com/Deicyde/diophantine-z-q/pull/{PR}', 'routec-fold', ''])


def main():
    appe19 = AE_HES_ROW in rd('docs/research/appe-one-level-ratings.md')
    # kinds.tsv
    rel = 'docs/one-proof/kinds.tsv'
    k = rd(rel).split('\n')
    hits = [i for i, l in enumerate(k) if l.startswith('frozenTarget\tbcdtThmAPrinted\t')]
    if len(hits) != 1:
        die(f'{rel}: bcdtThmAPrinted rows {len(hits)}')
    old = k[hits[0]].split('\t')
    if not appe19 and not old[3].startswith(BCDT_REASON_PREFIX):
        die(f'{rel}: bcdtThmAPrinted flag no longer starts with the reasons copied into the App E row')
    if any(l.startswith('frozenTarget\tes24\t') for l in k):
        die(f'{rel}: es24 row already present')
    k[hits[0]] = ES24_ROW
    if any('bcdtThmAPrinted' in l and not l.startswith('frozenTarget\tes24\t') for l in k):
        die(f'{rel}: another row still mentions bcdtThmAPrinted; decide before folding')
    if len(ES24_ROW.split('\t')) != 13:
        die('es24 row does not have 13 columns')
    wr(rel, '\n'.join(k))

    # STATUS.md
    rel = 'STATUS.md'
    s = rd(rel)
    s = sub(s, *ST_2A, rel)
    s = sub(s, *ST_2B, rel)
    s = sub(s, ST_2C_OLD, ST_2C_NEW, rel)
    s = sub(s, ST_2D_ANCHOR, ST_2D_ANCHOR + ST_2D_ADD, rel)
    if appe19:
        s = status_block19(s, rel)
    else:
        joined = ' '.join(ST_2E_OLD.strip().split('\n'))
        e_new = fill(sub(joined, *ST_2E_FROM, rel + ' (2e text)')) + '\n'
        s = sub(s, ST_2E_OLD, e_new, rel)
    s = sub(s, ST_2F_OLD, ST_2F_NEW, rel)
    wr(rel, s)

    # README.md
    rel = 'README.md'
    wr(rel, sub(rd(rel), RM_OLD, RM_NEW, rel))

    # docs/research/README.md
    rel = 'docs/research/README.md'
    r = rd(rel)
    r = sub(r, *RR_AUD, rel)
    r = sub(r, RR_ANCHOR, RR_ENTRY + '\n' + RR_ANCHOR, rel)
    if appe19:
        m = one_match(RR_HES_RE, r, rel)
        own, leaf, glue = int(m.group(1)), int(m.group(2)), int(m.group(3))
        r = r[:m.start()] + (f'of its {own - 1} own inputs, {leaf - 1} LEAF and {glue} GLUE, with the basis or residual of '
                             'each; seven more are shared with the main table and rated there') + r[m.end():]
    else:
        r = sub(r, *RR_APPE, rel)
    wr(rel, r)

    # App E record
    rel = 'docs/research/appe-one-level-ratings.md'
    a = rd(rel)
    if appe19:
        m = one_match(AE_HES_COUNT_RE, a, rel)
        own, leafn, glue, lean = int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4)
        a = a[:m.start()] + (f'**{own - 1} printed inputs of its own: {leafn - 1} LEAF and {glue} GLUE.** Seven more '
                             'inputs are shared with the main table and rated there, and '
                             f'{lean} more are proved in Lean on main.') + a[m.end():]
        a = sub(a, f'## LEAF ({leafn})\n', f'## LEAF ({leafn - 1})\n', rel)
        leaf = a.split(f'## LEAF ({leafn - 1})\n', 1)[1].split('\n## ', 1)[0]
        if leaf.count(AE_HES_ROW) != 1 or a.count(AE_HES_ROW) != 1:
            die(f'{rel}: the hES row is not exactly once in the LEAF table')
        lines = a.split('\n')
        lines = [l for l in lines if not l.startswith(AE_HES_ROW)]
        a = '\n'.join(lines)
        a = sub(a, '## Shared with the main table (6)\n', '## Shared with the main table (7)\n', rel)
        a = sub(a, *AE19_SHARED, rel)
        wr(rel, a)
    else:
        a = sub(a, *AE_COUNT, rel)
        a = sub(a, *AE_GLUE_H, rel)
        a = sub(a, *AE_SHARED_H, rel)
        a = sub(a, *AE_SHARED, rel)
        lines = a.split('\n')
        hk = [i for i, l in enumerate(lines) if l.startswith('| `hK` (')]
        if len(hk) != 1:
            die(f'{rel}: hK rows {len(hk)}')
        glue = a.split('## GLUE (5)', 1)[1].split('\n## ', 1)[0]
        if '| `hK` (' not in glue:
            die(f'{rel}: hK row is not in the GLUE table')
        lines.insert(hk[0] + 1, AE_BCDT_ROW)
        wr(rel, '\n'.join(lines))

    # census note
    rel = 'docs/research/glue-consumer-census-1202.md'
    wr(rel, sub(rd(rel), *CN, rel))

    # reviews.tsv -> reviews-retired.tsv
    rv = rd('docs/one-proof/reviews.tsv').split('\n')
    rows = [l for l in rv if l.startswith('bcdtThmAPrinted\t')]
    if len(rows) != 2:
        die(f'reviews.tsv: bcdtThmAPrinted rows {len(rows)}, expected 2')
    wr('docs/one-proof/reviews.tsv', '\n'.join(l for l in rv if not l.startswith('bcdtThmAPrinted\t')))
    rt = rd('docs/one-proof/reviews-retired.tsv')
    if not rt.endswith('\n'):
        die('reviews-retired.tsv does not end with a newline')
    wr('docs/one-proof/reviews-retired.tsv', rt + '\n'.join(rows) + '\n')

    # credits.tsv
    cr = rd('docs/one-proof/credits.tsv')
    if not cr.endswith('\n'):
        die('credits.tsv does not end with a newline')
    if 'routec-fold' in cr:
        die('credits.tsv already has a routec-fold row')
    wr('docs/one-proof/credits.tsv', cr + CREDIT_ROW + '\n')
    print('records applied: kinds.tsv (bcdtThmAPrinted -> es24), STATUS.md (6), README.md (1), '
          'docs/research/README.md (3), appe-one-level-ratings.md (%s), census note (1), reviews.tsv -> '
          'reviews-retired.tsv (2 rows), credits.tsv (+1 row)' % (
              'hES own LEAF -> shared' if appe19 else 'edition v2.18: bcdtThmAPrinted shared -> own GLUE'))


if __name__ == '__main__':
    main()
