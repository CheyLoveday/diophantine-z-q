#!/usr/bin/env python3
"""abproj-fold records: the ledger and board-count edits of the fold, on named files only, every
substitution asserted (exact count). Run from the repository root after gen_abproj_fold.py --apply,
before scripts/one_proof/render_open.py.

    python3 records_abproj_fold.py <repo-root> <fold-report-slug> <audits-count-before>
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


def die(msg):
    print('records_abproj_fold: ' + msg)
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
    ('H follows from 29 statements that are still open', 'H follows from 27 statements that are still open'),
    ('(`HDec.HSyn.sixContactMin_of_open111`, the H part', '(`HDec.HSyn.sixContactMin_of_open112`, the H part'),
    ('- **Open:** the 29 statements behind H', '- **Open:** the 27 statements behind H'),
    ('These 38 statements are exactly the hypotheses', 'These 36 statements are exactly the hypotheses'),
    ('in Lean, derived from 29 open statements (next row)', 'in Lean, derived from 27 open statements (next row)'),
    ('| H from 29 open statements |', '| H from 27 open statements |'),
    ('open statements of H as the fields of `HDec.HSyn.OpenResearchLeaves89` and',
     'open statements of H as the fields of `HDec.HSyn.OpenResearchLeaves90` and'),
    ('### H, the six-contact height estimate (29)', '### H, the six-contact height estimate (27)'),
    ('- the Shimura curve of discriminant 6 with level-three structure (13):',
     '- the Shimura curve of discriminant 6 with level-three structure (11):'),
    ('it derives an integral model over Z[1/30] from nine printed statements\n'
     '  of Buzzard (Duke 1997), Milne (Abelian varieties, 1986), EGA IV (17.5.7) and Raynaud (LNM 119); and it derives\n'
     '  the map to the projective line from these two;',
     'it derives an integral model over Z[1/30] from seven printed statements\n'
     '  of Buzzard (Duke 1997) and Milne (Abelian varieties, 1986), through the abelian-projective route\n'
     '  (`ZInQKernel/Contrib/OneProof/AbelianProjective/`), which replaced EGA IV (17.5.7) and Raynaud (LNM 119); and it\n'
     '  derives the map to the projective line from these two;'),
]

README_SUBS = [
    ('proves `ZInQ.FrozenTarget` from 38\n', 'proves `ZInQ.FrozenTarget` from 36\n'),
    ('then ℤ is Diophantine in ℚ". 29 belong to', 'then ℤ is Diophantine in ℚ". 27 belong to'),
    ('(`carayolThmAFrob`, one of the 29)', '(`carayolThmAFrob`, one of the 27)'),
    ('AI raters classed most of the 29 as published theorems', 'AI raters classed most of the 27 as published theorems'),
    ('32 at the end of 2026-11-28, and 38 now.', '32 at the end of 2026-11-28, 38 from 2026-11-29 to 2026-12-01, and 36 now.'),
]

AUDIT_ENTRY = (
    f'- **[{SLUG}]({SLUG}.md)** (audit): The abproj fold: `egaIV1757SmoothNormal` (EGA IV (17.5.7)) and '
    '`raynaudLNM119Normal` (Raynaud, LNM 119, Ch. XI) leave `ZInQ.OneProof.frozenTarget` with no new leaf; '
    '`y3FullThreeRepZ30` now comes from the seven printed rows of the moduli chain by '
    '`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`. A copy reroute (suffix `_ab`) of the four bundles and '
    'eight theorems of the live chain that carried the two fields, generated from named files with asserted '
    'substitutions; only `frozenTarget` changes hash; 38 → 36 open hypotheses, 17 LEAF / 19 GLUE. Lean: '
    '`ZInQKernel/OneProof/H/AbProjChain.lean, ZInQKernel/OneProof/H/TailZ119.lean, '
    'ZInQKernel/Contrib/OneProof/AbelianProjective/`. *Model work; a non-author model review reproduced the fold and its '
    'checks; no person has reviewed it. The route uses the vendored W07, W16 and W02 libraries and TauCeti (not held) '
    'as proved Lean code, listed by name and module in the note; none of them is counted as literature.*'
)

CREDIT_ROW = '\t'.join([
    'egaIV1757SmoothNormal, raynaudLNM119Normal: removed by the abelian-projective route '
    '(Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final)',
    'proof', 'project', 'yes', '', 'https://github.com/Deicyde/diophantine-z-q/pull/422', 'abproj-fold', '#PR-ABPROJ-FOLD'])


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
    hits = [i for i, l in enumerate(rv) if l.startswith('egaIV1757SmoothNormal\t')]
    if len(hits) != 1:
        die(f'reviews.tsv: egaIV1757SmoothNormal rows: {len(hits)}')
    row = rv.pop(hits[0])
    if any(l.startswith('raynaudLNM119Normal\t') for l in rv):
        die('reviews.tsv has a raynaudLNM119Normal row: decide before folding')
    wr(F_REVIEWS, '\n'.join(rv))
    rt = rd(F_RETIRED)
    if not rt.endswith('\n'):
        die('reviews-retired.tsv does not end with a newline')
    wr(F_RETIRED, rt + row + '\n')

    cr = rd(F_CREDITS)
    if not cr.endswith('\n'):
        die('credits.tsv does not end with a newline')
    if 'abproj-fold' in cr:
        die('credits.tsv already has an abproj-fold row')
    wr(F_CREDITS, cr + CREDIT_ROW + '\n')
    print('records applied: STATUS.md (%d), README.md (%d), docs/research/README.md (2), reviews.tsv -> '
          'reviews-retired.tsv (1 row), credits.tsv (+1 row)' % (len(STATUS_SUBS), len(README_SUBS)))


if __name__ == '__main__':
    main()
