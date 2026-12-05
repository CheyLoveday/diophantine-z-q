#!/usr/bin/env python3
"""imq-fold records: the ledger and board-count edits of the fold, on named files only, every
substitution asserted (exact count). Run from the repository root after gen_imq_fold.py --apply,
before scripts/one_proof/render_open.py.

    python3 records_imq_fold.py <repo-root> <fold-report-slug> <audits-count-before>
"""
import os
import sys

ROOT, SLUG, AUD = sys.argv[1], sys.argv[2], int(sys.argv[3])

F_STATUS = 'STATUS.md'
F_README = 'README.md'
F_RREADME = 'docs/research/README.md'
F_REVIEWS = 'docs/one-proof/reviews.tsv'
F_RETIRED = 'docs/one-proof/reviews-retired.tsv'
F_CREDITS = 'docs/one-proof/credits.tsv'
FIELD = 'fowlerProp27PrintCanonical'


def die(msg):
    print('records_imq_fold: ' + msg)
    sys.exit(1)


def rd(rel):
    with open(os.path.join(ROOT, rel), encoding='utf-8') as f:
        return f.read()


def wr(rel, s):
    with open(os.path.join(ROOT, rel), 'w', encoding='utf-8') as f:
        f.write(s)


def sub(s, old, new, rel):
    c = s.count(old)
    if c != 1:
        die(f'{rel}: {old!r} found {c} times')
    return s.replace(old, new)


STATUS_SUBS = [
    ('H follows from 27 statements that are still open', 'H follows from 26 statements that are still open'),
    ('(`HDec.HSyn.sixContactMin_of_open112`, the H part', '(`HDec.HSyn.sixContactMin_of_open113`, the H part'),
    ('- **Open:** the 27 statements behind H', '- **Open:** the 26 statements behind H'),
    ('These 32 statements are exactly the hypotheses', 'These 31 statements are exactly the hypotheses'),
    ('in Lean, derived from 27 open statements (next row)', 'in Lean, derived from 26 open statements (next row)'),
    ('| H from 27 open statements |', '| H from 26 open statements |'),
    ('open statements of H as the fields of `HDec.HSyn.OpenResearchLeaves90` and',
     'open statements of H as the fields of `HDec.HSyn.OpenResearchLeaves91` and'),
    ('### H, the six-contact height estimate (27)', '### H, the six-contact height estimate (26)'),
    ("- complex multiplication: Fowler's Proposition 2.7 (Lean proves the bound on Faltings heights of CM elliptic curves,\n"
     '  and the proof no longer uses the degree of a CM j-invariant);\n', ''),
    ("docs/one-proof/reviews.tsv now records one human reading,\n"
     "the one of Fowler's Proposition 2.7; the reading of `cmjDegree`, whose field the proof no longer uses, and the later\n"
     'human readings of fields since replaced or removed are kept in docs/one-proof/reviews-retired.tsv.',
     "docs/one-proof/reviews.tsv now records no human reading:\n"
     "the one of Fowler's Proposition 2.7, whose field Lean now proves, the reading of `cmjDegree`, whose field the proof\n"
     'no longer uses, and the later human readings of fields since replaced or removed are kept in\n'
     'docs/one-proof/reviews-retired.tsv.'),
    ('2026-11-18, made by a person with AI drafting the reports; docs/one-proof/reviews.tsv records the one on a statement\n'
     'still open as a human reading, and docs/one-proof/reviews-retired.tsv keeps the other and the later human readings of\n'
     'fields since replaced or removed).',
     '2026-11-18, made by a person with AI drafting the reports; docs/one-proof/reviews-retired.tsv keeps both, the one on\n'
     "Fowler's Proposition 2.7 since Lean proves its field, and the later human readings of fields since replaced or\n"
     'removed).'),
]

README_SUBS = [
    ('proves `ZInQ.FrozenTarget` from 32\n', 'proves `ZInQ.FrozenTarget` from 31\n'),
    ('then ℤ is Diophantine in ℚ". 27 belong to', 'then ℤ is Diophantine in ℚ". 26 belong to'),
    ('AI raters classed most of the\n  27 as published theorems', 'AI raters classed most of the\n  26 as published theorems'),
    ('36 earlier on 2026-12-02, and 32 now.', '36 earlier on 2026-12-02, 32 later that day, and 31 now.'),
    ('`docs/one-proof/reviews.tsv` keeps the one on a statement\n'
     '  still open, and `docs/one-proof/reviews-retired.tsv` the other and the later human readings of fields since replaced\n'
     '  or removed.',
     '`docs/one-proof/reviews-retired.tsv` keeps both, the one on\n'
     "  Fowler's Proposition 2.7 since Lean proves its field, and the later human readings of fields since replaced or\n"
     '  removed.'),
]

AUDIT_ENTRY = (
    f'- **[{SLUG}]({SLUG}.md)** (audit): The imq fold: `fowlerProp27PrintCanonical` (Fowler, Proposition 2·7) '
    'leaves `ZInQ.OneProof.frozenTarget` with no new leaf: Lean proves it for every `n` '
    '(`ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof`), from an explicit lower bound for the class numbers '
    'of imaginary quadratic fields vendored from cln-imq-2k (with openai/math, PrimeNumberTheoremAnd, AINTLIB, LeanCert '
    'and LeanArchitect) and two bounds for orders through Tau Ceti\'s ray class groups. A direct discharge at the top '
    '(`TailZ120`), generated from named files with asserted substitutions; only `frozenTarget` changes hash; 32 → 31 '
    'open hypotheses. Lean: `ZInQKernel/OneProof/H/TailZ120.lean, ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/`. '
    '*Model work; no person has reviewed it. The vendored libraries are proved Lean code, listed by pin and licence in '
    'the directory\'s NOTICE.md; none of them is counted as literature.*'
)

CREDIT_ROW = '\t'.join([
    f'{FIELD}: proved (ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof, from the class-number bound of '
    'cln-imq-2k and Tau Ceti ray class groups)',
    'proof', 'project', 'yes', '', '#PR-IMQ-VENDOR', 'imq-fold', '#PR-IMQ-FOLD'])


def main():
    s = rd(F_STATUS)
    for old, new in STATUS_SUBS:
        s = sub(s, old, new, F_STATUS)
    wr(F_STATUS, s)

    s = rd(F_README)
    for old, new in README_SUBS:
        s = sub(s, old, new, F_README)
    wr(F_README, s)

    s = rd(F_RREADME)
    s = sub(s, f'## Audits and reviews ({AUD})\n', f'## Audits and reviews ({AUD + 1})\n', F_RREADME)
    anchor = '- **[leaf-review-a](leaf-review-a.md)** (audit):'
    s = sub(s, anchor, AUDIT_ENTRY + '\n' + anchor, F_RREADME)
    wr(F_RREADME, s)

    rv = rd(F_REVIEWS).split('\n')
    hits = [i for i, l in enumerate(rv) if l.startswith(FIELD + '\t')]
    if len(hits) != 1:
        die(f'reviews.tsv: {FIELD} rows: {len(hits)}')
    row = rv.pop(hits[0])
    wr(F_REVIEWS, '\n'.join(rv))
    rt = rd(F_RETIRED)
    if not rt.endswith('\n'):
        die('reviews-retired.tsv does not end with a newline')
    wr(F_RETIRED, rt + row + '\n')

    cr = rd(F_CREDITS)
    if not cr.endswith('\n'):
        die('credits.tsv does not end with a newline')
    if 'imq-fold' in cr:
        die('credits.tsv already has an imq-fold row')
    wr(F_CREDITS, cr + CREDIT_ROW + '\n')
    print('records applied: STATUS.md (%d), README.md (%d), docs/research/README.md (2), reviews.tsv -> '
          'reviews-retired.tsv (1 row), credits.tsv (+1 row)' % (len(STATUS_SUBS), len(README_SUBS)))


if __name__ == '__main__':
    main()
