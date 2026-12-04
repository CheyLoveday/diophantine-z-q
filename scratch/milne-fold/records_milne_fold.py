#!/usr/bin/env python3
"""milne-fold records: the ledger and board-count edits of the fold, on named files only, every
substitution asserted (exact count). Run from the repository root after gen_milne_fold.py --apply,
before scripts/one_proof/render_open.py.

    python3 records_milne_fold.py <repo-root> <fold-report-slug> <audits-count-before>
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
FIELDS = ['milneProp207At3', 'milneProp207At5', 'milneTorsionCount']  # in reviews.tsv order


def die(msg):
    print('records_milne_fold: ' + msg)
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
    ('H follows from 26 statements that are still open', 'H follows from 23 statements that are still open'),
    ('(`HDec.HSyn.sixContactMin_of_open113`, the H part', '(`HDec.HSyn.sixContactMin_of_open114`, the H part'),
    ('- **Open:** the 26 statements behind H', '- **Open:** the 23 statements behind H'),
    ('These 31 statements are exactly the hypotheses', 'These 28 statements are exactly the hypotheses'),
    ('in Lean, derived from 26 open statements (next row)', 'in Lean, derived from 23 open statements (next row)'),
    ('| H from 26 open statements |', '| H from 23 open statements |'),
    ('open statements of H as the fields of `HDec.HSyn.OpenResearchLeaves91` and',
     'open statements of H as the fields of `HDec.HSyn.OpenResearchLeaves92` and'),
    ('### H, the six-contact height estimate (26)', '### H, the six-contact height estimate (23)'),
    ('- the Shimura curve of discriminant 6 with level-three structure (11): Lean derives',
     '- the Shimura curve of discriminant 6 with level-three structure (8): Lean derives'),
    ('  Theorem 14.8 and Boutot–Carayol III 1.4; it derives an integral model over Z[1/30] from seven printed statements\n'
     '  of Buzzard (Duke 1997) and Milne (Abelian varieties, 1986), through the abelian-projective route\n'
     '  (`ZInQKernel/Contrib/OneProof/AbelianProjective/`), which replaced EGA IV (17.5.7) and Raynaud (LNM 119); and it\n'
     '  derives the map to the projective line from these two;\n',
     '  Theorem 14.8 and Boutot–Carayol III 1.4; it derives an integral model over Z[1/30] from four printed statements\n'
     '  of Buzzard (Duke 1997) and Milne (Abelian varieties, 1986), through the abelian-projective route\n'
     '  (`ZInQKernel/Contrib/OneProof/AbelianProjective/`), which replaced EGA IV (17.5.7) and Raynaud (LNM 119), the\n'
     "  route's three other statements of Milne (Remark 8.4, and Proposition 20.7 at 3 and at 5) being proved in Lean; and\n"
     '  it derives the map to the projective line from these two;\n'),
]

README_SUBS = [
    ('`ZInQ.FrozenTarget` from 31 open hypotheses, statements not yet proved in Lean.',
     '`ZInQ.FrozenTarget` from 28 open hypotheses, statements not yet proved in Lean.'),
    ('Of the 31 hypotheses, 26 belong to the six-contact height estimate',
     'Of the 28 hypotheses, 23 belong to the six-contact height estimate'),
]

AUDIT_ENTRY = (
    f'- **[{SLUG}]({SLUG}.md)** (audit): The milne fold: `milneTorsionCount` (Milne, Abelian varieties (1986), '
    'Remark 8.4 with Theorem 8.2), `milneProp207At3` and `milneProp207At5` (Proposition 20.7 at n = 3 and n = 5) '
    'leave `ZInQ.OneProof.frozenTarget` with no new leaf: Lean proves them. `Y3Buzzard.Rem84.milneRem84_proof` '
    'counts the torsion points of each geometric fibre with the vendored good-reduction library\'s torsion count for '
    'an abelian variety over an algebraically closed field; `Y3Buzzard.Prop207.milneProp207_three` and '
    '`milneProp207_five` make multiplication by 3 and by 5 finite and étale, from '
    '`H101DirectFieldRoute.multiplication_etale` over the charts of an affine cover. A direct discharge at the top '
    '(`TailZ121`), generated from named files with asserted substitutions; only `frozenTarget` changes hash; '
    '31 → 28 open hypotheses. Lean: `ZInQKernel/OneProof/H/TailZ121.lean, '
    'ZInQKernel/Contrib/OneProof/MilneRem84.lean, ZInQKernel/Contrib/OneProof/MilneProp207.lean`. '
    '*Model work; no person has reviewed it. The proofs use the vendored good-reduction library (W16) as proved Lean '
    'code, and four of its general lemmas match the held-material markers, as the note lists; none of it is counted as '
    'literature.*'
)

CREDIT_ROW = '\t'.join([
    'milneTorsionCount, milneProp207At3, milneProp207At5: proved (Y3Buzzard.Rem84.milneRem84_proof; '
    'Y3Buzzard.Prop207.milneProp207_three, milneProp207_five)',
    'proof', 'project', 'yes', '', '#PR-MILNE-FOLD', 'milne-fold', '#COMMIT-MILNE-FOLD'])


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
    moved = []
    for field in FIELDS:
        hits = [i for i, l in enumerate(rv) if l.startswith(field + '\t')]
        if len(hits) != 1:
            die(f'reviews.tsv: {field} rows: {len(hits)}')
        moved.append(rv.pop(hits[0]))
    wr(F_REVIEWS, '\n'.join(rv))
    rt = rd(F_RETIRED)
    if not rt.endswith('\n'):
        die('reviews-retired.tsv does not end with a newline')
    wr(F_RETIRED, rt + ''.join(row + '\n' for row in moved))

    cr = rd(F_CREDITS)
    if not cr.endswith('\n'):
        die('credits.tsv does not end with a newline')
    if 'milne-fold' in cr:
        die('credits.tsv already has a milne-fold row')
    wr(F_CREDITS, cr + CREDIT_ROW + '\n')
    print('records applied: STATUS.md (%d), README.md (%d), docs/research/README.md (2), reviews.tsv -> '
          'reviews-retired.tsv (%d rows), credits.tsv (+1 row)' % (len(STATUS_SUBS), len(README_SUBS), len(moved)))


if __name__ == '__main__':
    main()
