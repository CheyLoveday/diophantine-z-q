#!/usr/bin/env python3
"""zero-preserving fold records: the ledger and board-count edits of the fold, on named files only, every
substitution asserted (exact count). Run from the repository root after gen_zeropres_fold.py --apply, before
scripts/one_proof/render_open.py.

    python3 records_zeropres_fold.py <repo-root> <fold-report-slug> <audits-count-before>

Count effect: `milneZeroPreservingHomLN` is LEAF in both columns (kinds.tsv) and lies in the H part, so the headline
goes from 12 LEAF / 16 GLUE of 28 (9/14 in H) to 11 LEAF / 16 GLUE of 27 (8/14 in H), and the strict column from
20 LEAF / 8 GLUE (16/7 in H) to 19 LEAF / 8 GLUE (15/7 in H). Those count lines of STATUS.md (the headline, the H-part
line and the strict column) are the count block that render_open.py regenerates from kinds.tsv; this script does not
edit them.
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
FIELDS = ['milneZeroPreservingHomLN']


def die(msg):
    print('records_zeropres_fold: ' + msg)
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
    ('H follows from 23 statements that are still open', 'H follows from 22 statements that are still open'),
    ('(`HDec.HSyn.sixContactMin_of_open114`, the H part', '(`HDec.HSyn.sixContactMin_of_open115`, the H part'),
    ('- **Open:** the 23 statements behind H', '- **Open:** the 22 statements behind H'),
    ('These 28 statements are exactly the hypotheses', 'These 27 statements are exactly the hypotheses'),
    ('in Lean, derived from 23 open statements (next row)', 'in Lean, derived from 22 open statements (next row)'),
    ('| H from 23 open statements |', '| H from 22 open statements |'),
    ('open statements of H as the fields of `HDec.HSyn.OpenResearchLeaves92` and',
     'open statements of H as the fields of `HDec.HSyn.OpenResearchLeaves93` and'),
    ('### H, the six-contact height estimate (23)', '### H, the six-contact height estimate (22)'),
    ('- the Shimura curve of discriminant 6 with level-three structure (8): Lean derives',
     '- the Shimura curve of discriminant 6 with level-three structure (7): Lean derives'),
    ('  Theorem 14.8 and Boutot–Carayol III 1.4; it derives an integral model over Z[1/30] from four printed statements\n'
     '  of Buzzard (Duke 1997) and Milne (Abelian varieties, 1986), through the abelian-projective route\n'
     '  (`ZInQKernel/Contrib/OneProof/AbelianProjective/`), which replaced EGA IV (17.5.7) and Raynaud (LNM 119), the\n'
     "  route's three other statements of Milne (Remark 8.4, and Proposition 20.7 at 3 and at 5) being proved in Lean; and\n"
     '  it derives the map to the projective line from these two;\n',
     '  Theorem 14.8 and Boutot–Carayol III 1.4; it derives an integral model over Z[1/30] from three printed statements\n'
     '  of Buzzard (Duke 1997) and Milne (Abelian varieties, 1986), through the abelian-projective route\n'
     '  (`ZInQKernel/Contrib/OneProof/AbelianProjective/`), which replaced EGA IV (17.5.7) and Raynaud (LNM 119), the\n'
     "  route's four other statements of Milne (Remark 8.4, Proposition 20.7 at 3 and at 5, and Corollary 20.2(a)) being\n"
     '  proved in Lean; and it derives the map to the projective line from these two;\n'),
]

README_SUBS = [
    ('`ZInQ.FrozenTarget` from 28 open hypotheses, statements not yet proved in Lean.',
     '`ZInQ.FrozenTarget` from 27 open hypotheses, statements not yet proved in Lean.'),
    ('Of the 28 hypotheses, 23 belong to the six-contact height estimate',
     'Of the 27 hypotheses, 22 belong to the six-contact height estimate'),
]

AUDIT_ENTRY = (
    f'- **[{SLUG}]({SLUG}.md)** (audit): The zero-preserving fold: `milneZeroPreservingHomLN` (Milne, Abelian '
    'varieties (1986), Corollary 20.2(a), over locally noetherian bases and in relative dimension 2) leaves '
    '`ZInQ.OneProof.frozenTarget` with no new leaf: Lean proves it. '
    '`Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof` turns a morphism of FECs that fixes the identity into an '
    'endomorphism of their fibre product and applies the endomorphism rigidity of `MumfordRigidity`, with '
    '`𝒪_S ≅ p_*𝒪_X` for proper, smooth, geometrically connected morphisms over a locally noetherian base proved from '
    '17 files of the Fermat\'s Last Theorem development vendored at 6e837e75 (`ZInQKernel/Contrib/ProperPushforward/`). '
    'A direct discharge at the top (`TailZ122`), generated from named files with asserted substitutions; only '
    '`frozenTarget` changes hash; 28 → 27 open hypotheses. Lean: `ZInQKernel/OneProof/H/TailZ122.lean, '
    'ZInQKernel/Contrib/OneProof/ZeroPreservingLN/OfPushforward.lean, '
    'ZInQKernel/Contrib/OneProof/ZeroPreservingLN/Pushforward.lean`. *Model work; no person has reviewed it. The '
    'proof uses the vendored files and the kernel\'s rigidity module as proved Lean code; one vendored-Jacobian '
    'instance reached inside that module matches the held-material markers, as the note lists; none of it is counted '
    'as literature.*'
)

CREDIT_ROW = '\t'.join([
    'milneZeroPreservingHomLN: proved (Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof)',
    'proof', 'project', 'yes', '', '#PR-ZEROPRES-FOLD', 'zeropres-fold', '#COMMIT-ZEROPRES-FOLD'])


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
    if 'zeropres-fold' in cr:
        die('credits.tsv already has a zeropres-fold row')
    wr(F_CREDITS, cr + CREDIT_ROW + '\n')
    print('records applied: STATUS.md (%d), README.md (%d), docs/research/README.md (2), reviews.tsv -> '
          'reviews-retired.tsv (%d rows), credits.tsv (+1 row)' % (len(STATUS_SUBS), len(README_SUBS), len(moved)))


if __name__ == '__main__':
    main()
