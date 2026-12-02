#!/usr/bin/env python3
"""cplus-fold generator: the frozenTarget edition of route C+, on one named file
(`ZInQKernel/OneProof/Main.lean`, read from the path given), every substitution asserted (exact
count 1). The route C+ files (`ZInQKernel/Contrib/OneProof/HRankV1/RouteC/{AtkinLiRow,FoldCplus}.lean`)
are add-only and are not touched here. It runs on Main.lean after route C's edition (routec-fold).

    python3 gen_cplus_fold.py <main-lean-in> <scratch-dir>              # final edition text
    python3 gen_cplus_fold.py <main-lean-in> <scratch-dir> --dryrun     # placeholder binder (no bridge yet)

It writes <scratch-dir>/Main.lean only; it never writes <main-lean-in>.

The edition: `frozenTarget`'s binders `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`, `alThm3` and
`tate1974Thm2` are removed and `atkinLiTwistNewform : HRankV1.RouteC.AtkinLiTwistNewform` is added
after `gzThm73NonTorsionAtLevel`; the call goes through
`HRankV1.poleCompleteness_of_rows_casselsIV_cplus` (RouteC/FoldCplus.lean); Main imports
RouteC.FoldCplus; the docstrings name the new input. With `--dryrun` the added binder is
`allNNewformOfCurves : HRankV1.RouteC.AllNNewformOfCurves` and the call is
`HRankV1.poleCompleteness_of_allN_casselsIV`, until the bridge is proved.
"""
import os
import sys

SRC, SCRATCH = sys.argv[1], sys.argv[2]
DRYRUN = len(sys.argv) > 3 and sys.argv[3] == '--dryrun'


def die(msg):
    print('gen_cplus_fold: ' + msg)
    sys.exit(1)


def sub(s, old, new):
    c = s.count(old)
    if c != 1:
        die(f'Main.lean: {old[:80]!r} found {c} times')
    return s.replace(old, new)


if DRYRUN:
    BINDER = '    (allNNewformOfCurves : ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AllNNewformOfCurves) :\n'
    CALL = ('    (ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_allN_casselsIV gzThm73NonTorsionAtLevel\n'
            '      allNNewformOfCurves hRC hCT)\n')
else:
    BINDER = '    (atkinLiTwistNewform : ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform) :\n'
    CALL = ('    (ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus es24\n'
            '      gzThm73NonTorsionAtLevel atkinLiTwistNewform hRC hCT)\n')

SUBS = [
    # the import
    ('import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Fold\n',
     'import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Fold\n'
     'import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.FoldCplus\n'),
    # the binders
    ('    (ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a)\n'
     '    (serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a)\n'
     '    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)\n'
     '    (alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3)\n'
     '    (tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2) :\n',
     BINDER),
    # the call
    ('    (ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_es24 es24 gzThm73NonTorsionAtLevel\n'
     '      ddtProp212a serre1972Sec56a ddtThm31ae alThm3\n'
     '      (ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2 tate1974Thm2) tate1974Thm2 r.carayolThmAFrob\n'
     '      hRC hCT)\n',
     CALL),
    # the module docstring: the inputs of the rank part
    ('theorem through the form printed by Poonen and Stoll), and seven printed inputs that, with the research bundle\'s\n'
     '`carayolThmAFrob`, give a point of infinite order on each curve `E_ℓ` of analytic rank one\n'
     '(Ligozat\'s newform of level 24, Gross–Zagier\'s Theorem (7.3), Darmon–Diamond–Taylor\'s Proposition 2.12(a)\n'
     'and Theorem 3.1, Serre\'s 1972 result on inertia, Atkin–Lehner\'s Theorem 3, Tate\'s Theorem 2 of 1974; Serre\'s 1972\n'
     'trace formula is proved from Tate\'s theorem; the rank, trace, Cassels IV and route C paragraphs below name them).\n',
     'theorem through the form printed by Poonen and Stoll), and three printed inputs that give a point of infinite order\n'
     'on each curve `E_ℓ` of analytic rank one (Ligozat\'s newform of level 24, Gross–Zagier\'s Theorem (7.3), and\n'
     'Atkin–Li\'s theorem on twists of newforms; the rank, trace, Cassels IV, route C and route C+ paragraphs below name\n'
     'them).\n'),
    ('proved from these by `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_es24`\n'
     '(`Contrib/OneProof/HRankV1/RouteC/Fold.lean`): `HRankV1.hRankV1Target_of_rows_es24` gives the point of infinite\n'
     'order, `PoleRC.poleRCPointHyp_of_hRankV1Target` turns it into `PoleRC.PoleRCPointHyp`, and\n',
     'proved from these by `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`\n'
     '(`Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean`): `HRankV1.hRankV1Target_of_rows_cplus` gives the point of\n'
     'infinite order, `PoleRC.poleRCPointHyp_of_hRankV1Target` turns it into `PoleRC.PoleRCPointHyp`, and\n'),
    # the closing paragraph: the route C+ re-root, before the summary sentence
    ('The hypotheses of `frozenTarget` are therefore exactly the open statements.',
     'The route C+ re-root (cplus-fold; `Contrib/OneProof/HRankV1/RouteC/AtkinLiRow.lean` and\n'
     '`Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean`) removes the root arguments `ddtProp212a`, `serre1972Sec56a`,\n'
     '`ddtThm31ae`, `alThm3` and `tate1974Thm2` and adds `atkinLiTwistNewform` (Atkin and Li, Invent. Math. 48 (1978),\n'
     'Theorem 3.1, Theorem 3.2 and Corollary 3.1: the twist of the newform of level 24 by the quadratic character of\n'
     '`ℚ(√D)`, `D` odd, squarefree and prime to 3, is a newform of trivial character, coefficient by coefficient at every\n'
     '`n > 0`; `ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform`). At `D = ℓ` it gives a newform with the\n'
     'coefficients of `E_ℓ` at every `n > 0` (`HRankV1.allNNewformOfCurves_of_atkinLi`, from route C\'s\n'
     '`RouteC.LFunction_qtwist_ecurve_eq` and `RouteC.curve_one_LFunction_even`), which Gross–Zagier\'s Theorem (7.3)\n'
     'reads directly (`HRankV1.hRankV1Target_of_allN`); the local rows and the trace dictionary are no longer used, and\n'
     'the research bundle\'s `carayolThmAFrob` is used only by the H part (36 → 32 assumptions).\n'
     '\n'
     'The hypotheses of `frozenTarget` are therefore exactly the open statements.'),
    # the frozenTarget docstring
    ('elliptic curve over ℚ, and seven printed inputs that, with the research bundle\'s `carayolThmAFrob`, give a point of\n'
     'infinite order on each curve `E_ℓ` of analytic rank one (Ligozat\'s newform of level 24, Gross–Zagier\'s\n'
     'Theorem (7.3), Darmon–Diamond–Taylor\'s Proposition 2.12(a) and Theorem 3.1, Serre\'s 1972 result on inertia,\n'
     'Atkin–Lehner\'s Theorem 3, Tate\'s Theorem 2 of 1974; Serre\'s 1972 trace formula is proved from Tate\'s theorem).\n'
     'Pole completeness (Theorem 5.2) uses Theorem 5.3, Cassels\'s theorem, the seven printed inputs and the research\n'
     'bundle\'s `carayolThmAFrob`. -/\n',
     'elliptic curve over ℚ, and three printed inputs that give a point of infinite order on each curve `E_ℓ` of analytic\n'
     'rank one (Ligozat\'s newform of level 24, Gross–Zagier\'s Theorem (7.3), Atkin–Li\'s theorem on twists of\n'
     'newforms). Pole completeness (Theorem 5.2) uses Theorem 5.3, Cassels\'s theorem and the three printed inputs. -/\n'),
]


def main():
    with open(SRC, encoding='utf-8') as f:
        s = f.read()
    for old, new in SUBS:
        s = sub(s, old, new)
    for gone in ('(ddtProp212a :', '(serre1972Sec56a :', '(ddtThm31ae :', '(alThm3 :', '(tate1974Thm2 :'):
        if gone in s:
            die(f'a binder {gone} remains')
    os.makedirs(SCRATCH, exist_ok=True)
    out = os.path.join(SCRATCH, 'Main.lean')
    if os.path.exists(out):
        die(f'{out} exists')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(s)
    print(f'cplus-fold: {len(SUBS)} substitutions, written to {out}' + (' (dry run, placeholder binder)' if DRYRUN else ''))


if __name__ == '__main__':
    main()
