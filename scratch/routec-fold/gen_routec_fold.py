#!/usr/bin/env python3
"""routec-fold generator: the frozenTarget edition of route C, on one named file
(`ZInQKernel/OneProof/Main.lean`), every substitution asserted (exact count 1). The route C files
(`ZInQKernel/Contrib/OneProof/HRankV1/RouteC/{ES24,CuspTwist,Twists,Bridge,CurveOdd,Fold}.lean`) are
add-only and are not touched here.

    python3 gen_routec_fold.py <repo-root> <scratch-dir>            # dry run: writes Main.lean to <scratch-dir> only
    python3 gen_routec_fold.py <repo-root> <scratch-dir> --apply    # also writes <repo-root>/ZInQKernel/OneProof/Main.lean

The edition: `frozenTarget`'s binder `bcdtThmAPrinted : HRankTwist.BCDT.BCDTThmAPrinted` becomes
`es24 : HRankV1.ES24` (same position), the call goes through
`HRankV1.poleCompleteness_of_rows_casselsIV_es24` (RouteC/Fold.lean), Main imports RouteC.Fold, and the
docstrings name the new input. No other declaration changes.
"""
import os
import sys

ROOT, SCRATCH = sys.argv[1], sys.argv[2]
APPLY = len(sys.argv) > 3 and sys.argv[3] == '--apply'
F_MAIN = 'ZInQKernel/OneProof/Main.lean'


def die(msg):
    print('gen_routec_fold: ' + msg)
    sys.exit(1)


def sub(s, old, new):
    c = s.count(old)
    if c != 1:
        die(f'{F_MAIN}: {old[:80]!r} found {c} times')
    return s.replace(old, new)


SUBS = [
    # the import
    ('import ZInQKernel.Contrib.OneProof.CasselsIV.RowsFold\n',
     'import ZInQKernel.Contrib.OneProof.CasselsIV.RowsFold\n'
     'import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Fold\n'),
    # the binder
    ('    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)\n',
     '    (es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24)\n'),
    # the call
    ('(ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV bcdtThmAPrinted gzThm73NonTorsionAtLevel\n',
     '(ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_es24 es24 gzThm73NonTorsionAtLevel\n'),
    # the module docstring: the list of printed inputs
    ('(Breuil–Conrad–Diamond–Taylor\'s Theorem A, Gross–Zagier\'s Theorem (7.3), Darmon–Diamond–Taylor\'s Proposition 2.12(a)\n',
     '(Ligozat\'s newform of level 24, Gross–Zagier\'s Theorem (7.3), Darmon–Diamond–Taylor\'s Proposition 2.12(a)\n'),
    ('trace formula is proved from Tate\'s theorem; the rank, trace and Cassels IV paragraphs below name them).\n',
     'trace formula is proved from Tate\'s theorem; the rank, trace, Cassels IV and route C paragraphs below name them).\n'),
    ('proved from these by `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV`\n'
     '(`Contrib/OneProof/CasselsIV/RowsFold.lean`): `HRankV1.hRankV1Target_of_rows` gives the point of infinite order,\n'
     '`PoleRC.poleRCPointHyp_of_hRankV1Target` turns it into `PoleRC.PoleRCPointHyp`, and\n',
     'proved from these by `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_es24`\n'
     '(`Contrib/OneProof/HRankV1/RouteC/Fold.lean`): `HRankV1.hRankV1Target_of_rows_es24` gives the point of infinite\n'
     'order, `PoleRC.poleRCPointHyp_of_hRankV1Target` turns it into `PoleRC.PoleRCPointHyp`, and\n'),
    # the closing paragraph: the route C re-root, before the summary sentence
    ('The hypotheses of `frozenTarget` are therefore exactly the open statements.',
     'The route C re-root (routec-fold; `Contrib/OneProof/HRankV1/RouteC/`) replaces the root argument\n'
     '`bcdtThmAPrinted` (Breuil–Conrad–Diamond–Taylor\'s Theorem A) by `es24`, the newform of level 24 of Ligozat,\n'
     '*Courbes modulaires de genre 1*, Theorem 2.2.3 (`ZInQ.Manuscript.PoleS12.HRankV1.ES24`: a newform of weight 2,\n'
     'level 24 and trivial character with the coefficients of `E₁ = curve 1` at every `n > 0`). The rank rows read\n'
     'Theorem A only at the curves `E_ℓ`; there `HRankV1.newformOfCurves_of_es24` gives the newform from the quadratic\n'
     'twists of the newform of level 24 (`HRankV1.RouteC.exists_cuspForm_twist`), and the copied skeleton\n'
     '`HRankV1.hRankV1Target_of_interfaces_curves` reads it. The count is unchanged.\n'
     '\n'
     'The hypotheses of `frozenTarget` are therefore exactly the open statements.'),
    # the frozenTarget docstring
    ('infinite order on each curve `E_ℓ` of analytic rank one (Breuil–Conrad–Diamond–Taylor\'s Theorem A, Gross–Zagier\'s\n',
     'infinite order on each curve `E_ℓ` of analytic rank one (Ligozat\'s newform of level 24, Gross–Zagier\'s\n'),
]


def main():
    with open(os.path.join(ROOT, F_MAIN), encoding='utf-8') as f:
        s = f.read()
    for old, new in SUBS:
        s = sub(s, old, new)
    if 'bcdtThmAPrinted :' in s:
        die('a bcdtThmAPrinted binder remains')
    os.makedirs(SCRATCH, exist_ok=True)
    out = os.path.join(SCRATCH, 'Main.lean')
    if os.path.exists(out):
        die(f'{out} exists')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(s)
    if APPLY:
        with open(os.path.join(ROOT, F_MAIN), 'w', encoding='utf-8') as f:
            f.write(s)
    print(f'routec-fold: {len(SUBS)} substitutions, written to {out}' + (' and applied' if APPLY else ' (dry run)'))


if __name__ == '__main__':
    main()
