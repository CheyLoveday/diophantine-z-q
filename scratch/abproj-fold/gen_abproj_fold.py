#!/usr/bin/env python3
"""abproj-fold generator: reroute the two y3 rows `egaIV1757SmoothNormal` and
`raynaudLNM119Normal` out of the live chain of `ZInQ.OneProof.frozenTarget`.

Shape: copy reroute (precedents: ModuliHolReroute/Chain1, fold-b115 SSFChain, fold-b116 D2A6Chain).
Every declaration of the live chain that carries either field is copied with the suffix `_ab`, in its
original namespace; in the copies the two fields are dropped, the three pass-through conversions lose
their two lines, and the one reader, `openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk`, builds
`y3FullThreeRepZ30` by `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final` from the seven
printed rows (same order, hE and hRay dropped). The new generation `OpenResearchLeaves90` (TailZ119)
is `OpenResearchLeaves89` without the two fields; `frozenTarget` switches to it.

Input: ONLY the named files below. The list was found from import headers (Main.lean -> TailZ118 ->
ModuliHolReroute/Chain1 -> VonKanelReroute/Chain9 -> Chain8 -> Chain7) and from the census env
query of the frozenTarget closure (fields carried only by OpenResearchLeaves89, 88_vk_h, 87_vk_h,
83CMJ_vk; one reader). No glob, no directory listing, no other file is opened.
Every substitution is asserted (exact count); the script stops at the first failed assertion.

Usage, from anywhere:
    python3 gen_abproj_fold.py <repo-root> <out-dir> [--apply]
Without --apply it writes every output under <out-dir> only (nothing in the repository). With
--apply it also writes the two new modules and the edited Main.lean / kinds.tsv into <repo-root>.
"""
import os
import re
import sys

F_TAIL = 'ZInQKernel/OneProof/H/TailZ118.lean'
F_MHR = 'ZInQKernel/Contrib/OneProof/ModuliHolReroute/Chain1.lean'
F_VKR7 = 'ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain7.lean'
F_MAIN = 'ZInQKernel/OneProof/Main.lean'
F_KINDS = 'docs/one-proof/kinds.tsv'
F_CLAIMS = 'docs/one-proof/claims.tsv'
NAMED_INPUTS = [F_TAIL, F_MHR, F_VKR7, F_MAIN, F_KINDS, F_CLAIMS]

OUT_CHAIN = 'ZInQKernel/OneProof/H/AbProjChain.lean'
OUT_TAIL = 'ZInQKernel/OneProof/H/TailZ119.lean'

FIELDS = ['egaIV1757SmoothNormal', 'raynaudLNM119Normal']
GONE = FIELDS + ['EGAIV17_5_7', 'RaynaudLNM119Normal', 'y3FullThreeRepZ30_of_printed_raynaud']
SUF = '_ab'

# The copied declarations, in output order (each before its first use): (source file, header line
# prefix, kind).
CHAIN = [
    (F_VKR7, 'structure OpenResearchLeaves83CMJ_vk : Prop where', 'structure'),
    (F_VKR7, 'theorem openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk (n : OpenResearchLeaves83CMJ_vk) :', 'reader'),
    (F_VKR7, 'theorem sixContactMin_of_open104_cmj_vk (r : OpenResearchLeaves83CMJ_vk)', 'top'),
    (F_MHR, 'structure OpenResearchLeaves87_vk_h : Prop where', 'structure'),
    (F_MHR, 'theorem openResearchLeaves83CMJ_of_OpenResearchLeaves87_vk_h (n : OpenResearchLeaves87_vk_h) :', 'conv'),
    (F_MHR, 'theorem sixContactMin_of_open109_vk_h (r : OpenResearchLeaves87_vk_h)', 'top'),
    (F_MHR, 'structure OpenResearchLeaves88_vk_h : Prop where', 'structure'),
    (F_MHR, 'theorem openResearchLeaves87_of_OpenResearchLeaves88_vk_h (n : OpenResearchLeaves88_vk_h) :', 'conv'),
    (F_MHR, 'theorem sixContactMin_of_open110_vk_h (r : OpenResearchLeaves88_vk_h)', 'top'),
]
# Names renamed in code (whole identifiers) inside the copies. Names not listed stay original:
# OpenResearchLeaves80CMJ_vk, sixContactMin_of_open101_cmj_vk, openAddedLeaves30_of_OpenAddedLeaves31.
RENAME = [
    'OpenResearchLeaves88_vk_h', 'openResearchLeaves87_of_OpenResearchLeaves88_vk_h',
    'sixContactMin_of_open110_vk_h', 'OpenResearchLeaves87_vk_h',
    'openResearchLeaves83CMJ_of_OpenResearchLeaves87_vk_h', 'sixContactMin_of_open109_vk_h',
    'OpenResearchLeaves83CMJ_vk', 'openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk',
    'sixContactMin_of_open104_cmj_vk',
]

READER_OLD = (
    '  y3FullThreeRepZ30 := _root_.Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud\n'
    '      n.buzzardXDV15Lit n.milneProp207At3 n.milneTorsionCount n.buzzardLemma22Full5\n'
    '      n.milneThm125Pts n.milneZeroPreservingHomLN n.egaIV1757SmoothNormal n.raynaudLNM119Normal\n'
    '      n.milneProp207At5\n')
READER_NEW = (
    '  y3FullThreeRepZ30 := _root_.Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final\n'
    '      n.buzzardXDV15Lit n.milneProp207At3 n.milneTorsionCount n.buzzardLemma22Full5\n'
    '      n.milneThm125Pts n.milneZeroPreservingHomLN n.milneProp207At5\n')


def die(msg):
    print('gen_abproj_fold: ' + msg)
    sys.exit(1)


def expect(cond, msg):
    if not cond:
        die('assertion failed: ' + msg)


def read(root, rel):
    expect(rel in NAMED_INPUTS, f'{rel} is not a named input')
    with open(os.path.join(root, rel), encoding='utf-8') as f:
        return f.read()


def code_segments(text):
    """Split `text` into (is_code, piece) segments: Lean comments (`--` to end of line, nested
    `/- ... -/`, docstrings `/-- ... -/`) are not code."""
    out, i, n, depth, start, code = [], 0, len(text), 0, 0, True
    while i < n:
        if depth == 0 and text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            out.append((True, text[start:i]))
            out.append((False, text[i:j]))
            start = i = j
            continue
        if text.startswith('/-', i):
            if depth == 0:
                out.append((True, text[start:i]))
                start = i
            depth += 1
            i += 2
            continue
        if depth > 0 and text.startswith('-/', i):
            depth -= 1
            i += 2
            if depth == 0:
                out.append((False, text[start:i]))
                start = i
            continue
        i += 1
    expect(depth == 0, 'unbalanced comment')
    out.append((True, text[start:]))
    return out


def rename_in_code(text, mapping):
    """Whole-identifier renames in code only; returns (text, counts)."""
    counts = {k: 0 for k in mapping}
    pieces = []
    for is_code, piece in code_segments(text):
        if is_code:
            for old, new in mapping.items():
                pat = re.compile(r'(?<![\w.\'])' + re.escape(old) + r'(?![\w\'])')
                piece, c = pat.subn(new, piece)
                counts[old] += c
        pieces.append(piece)
    return ''.join(pieces), counts


def code_has(text, word):
    pat = re.compile(r'(?<![\w\'])' + re.escape(word) + r'(?![\w\'])')
    return any(is_code and pat.search(piece) for is_code, piece in code_segments(text))


def block_of(src, header):
    """The copied block containing `header`: from its first `-- copied from` line (or `section`)
    above, to the `end` line closing its section. Asserts uniqueness and shape."""
    lines = src.split('\n')
    idx = [i for i, l in enumerate(lines) if l.startswith(header)]
    expect(len(idx) == 1, f'header found {len(idx)} times: {header}')
    h = idx[0]
    s = h
    while s > 0 and lines[s] != 'section':
        s -= 1
    expect(lines[s] == 'section', f'no section above {header}')
    while s > 0 and lines[s - 1].startswith('-- '):
        s -= 1
    e = h
    while e < len(lines) and not (lines[e] == 'end' and lines[e - 1] == 'end HDec'):
        e += 1
    expect(e < len(lines), f'no section end below {header}')
    return s + 1, '\n'.join(lines[s:e + 1]) + '\n'


def drop_field_groups(block, name):
    """Drop a structure field together with its docstring; assert exactly one."""
    lines = block.split('\n')
    hits = [i for i, l in enumerate(lines) if re.match(r'^  ' + re.escape(name) + r' : ', l)]
    expect(len(hits) == 1, f'field {name} found {len(hits)} times')
    f = hits[0]
    d = f - 1
    expect(lines[d].rstrip().endswith('-/'), f'field {name} has no docstring just above')
    while not lines[d].lstrip().startswith('/--'):
        d -= 1
    return '\n'.join(lines[:d] + lines[f + 1:])


def drop_pass_line(block, name):
    lines = block.split('\n')
    pat = '  ' + name + ' := n.' + name
    hits = [i for i, l in enumerate(lines) if l == pat]
    expect(len(hits) == 1, f'pass-through line for {name} found {len(hits)} times')
    return '\n'.join(lines[:hits[0]] + lines[hits[0] + 1:])


def gen_chain(root):
    srcs = {F_MHR: read(root, F_MHR), F_VKR7: read(root, F_VKR7)}
    mapping = {k: k + SUF for k in RENAME}
    out = [HEADER_CHAIN]
    for fn, header, kind in CHAIN:
        line, block = block_of(srcs[fn], header)
        name = header.split()[1]
        if kind == 'structure':
            for fld in FIELDS:
                block = drop_field_groups(block, fld)
        elif kind == 'conv':
            for fld in FIELDS:
                block = drop_pass_line(block, fld)
        elif kind == 'reader':
            expect(block.count(READER_OLD) == 1, 'reader call site not found exactly once')
            block = block.replace(READER_OLD, READER_NEW)
        block, counts = rename_in_code(block, mapping)
        expect(counts[name] >= 1, f'{name} not renamed in its own block')
        for fld in GONE:
            expect(not code_has(block, fld), f'{fld} still in the code of the copy of {name}')
        for old in RENAME:
            expect(not code_has(block, old), f'unsuffixed {old} left in the copy of {name}')
        blines = block.split('\n')
        expect(blines.count('section') == 1, f'one section line expected in the block of {name}')
        blines.insert(blines.index('section'),
                      '-- abproj-fold: without the fields egaIV1757SmoothNormal, raynaudLNM119Normal')
        out.append(f'-- copied from {fn}:{line}\n--   (HDec.HSyn.{name}), itself\n' + '\n'.join(blines))
    return '\n'.join(out)


def gen_tail(root):
    src = read(root, F_TAIL)
    lines = src.split('\n')

    def decl(prefix, stop_prefixes):
        idx = [i for i, l in enumerate(lines) if l.startswith(prefix)]
        expect(len(idx) == 1, f'{prefix} found {len(idx)} times in TailZ118')
        h = idx[0]
        d = h - 1
        expect(lines[d].rstrip().endswith('-/'), f'no docstring above {prefix}')
        while not lines[d].startswith('/--'):
            d -= 1
        e = h + 1
        while e < len(lines) and lines[e].strip() != '' and not lines[e].startswith(stop_prefixes):
            e += 1
        return '\n'.join(lines[h:e])

    stops = ('theorem', 'def', 'structure', '/-', 'end')
    struct = decl('structure OpenResearchLeaves89 : Prop where', stops)
    conv = decl('theorem openResearchLeaves88_vk_h_of_OpenResearchLeaves89', stops)
    for fld in FIELDS:
        struct = drop_field_groups(struct, fld)
        conv = drop_pass_line(conv, fld)
    struct, c1 = rename_in_code(struct, {'OpenResearchLeaves89': 'OpenResearchLeaves90'})
    expect(c1['OpenResearchLeaves89'] == 1, 'structure rename')
    conv, c2 = rename_in_code(conv, {
        'openResearchLeaves88_vk_h_of_OpenResearchLeaves89':
            'openResearchLeaves88_vk_h_ab_of_OpenResearchLeaves90',
        'OpenResearchLeaves89': 'OpenResearchLeaves90',
        'OpenResearchLeaves88_vk_h': 'OpenResearchLeaves88_vk_h_ab'})
    expect(c2['openResearchLeaves88_vk_h_of_OpenResearchLeaves89'] == 1, 'conversion rename')
    expect(c2['OpenResearchLeaves89'] == 1 and c2['OpenResearchLeaves88_vk_h'] == 1,
           'conversion types')
    for fld in GONE:
        expect(not code_has(struct + conv, fld), f'{fld} left in TailZ119')
    return TAIL_TEMPLATE.format(struct=struct, conv=conv)


def edit_main(root):
    s = read(root, F_MAIN)
    subs = [
        ('import ZInQKernel.OneProof.H.TailZ118\n', 'import ZInQKernel.OneProof.H.TailZ119\n'),
        ('(r : HDec.HSyn.OpenResearchLeaves89)', '(r : HDec.HSyn.OpenResearchLeaves90)'),
        ('(HDec.HSyn.sixContactMin_of_open111 r t l)', '(HDec.HSyn.sixContactMin_of_open112 r t l)'),
        ('The hypotheses of `frozenTarget` are therefore exactly the open statements.',
         MAIN_PARAGRAPH + 'The hypotheses of `frozenTarget` are therefore exactly the open statements.'),
    ]
    for old, new in subs:
        expect(s.count(old) == 1, f'Main.lean: {old!r} found {s.count(old)} times')
        s = s.replace(old, new)
    return s


def edit_kinds(root):
    s = read(root, F_KINDS)
    lines = s.split('\n')
    for fld in FIELDS:
        hits = [i for i, l in enumerate(lines) if l.startswith('research\t' + fld + '\t')]
        expect(len(hits) == 1, f'kinds.tsv row {fld} found {len(hits)} times')
        del lines[hits[0]]
    c = read(root, F_CLAIMS)
    for fld in FIELDS:
        expect(fld not in c, f'claims.tsv has a row for {fld}: decide before folding')
    return '\n'.join(lines)


HEADER_CHAIN = '''import ZInQKernel.Contrib.OneProof.ModuliHolReroute.Chain1
import ZInQKernel.Contrib.OneProof.AbelianProjective.Assembly

/-! # The live chain without EGA IV (17.5.7) and Raynaud's LNM 119 (abproj-fold)

Copies of the bundles `HDec.HSyn.OpenResearchLeaves88_vk_h`, `OpenResearchLeaves87_vk_h`
(`ModuliHolReroute/Chain1.lean`) and `OpenResearchLeaves83CMJ_vk` (`VonKanelReroute/Chain7.lean`)
and of the six theorems between them on the live chain, each with the suffix `_ab`, in the original
namespaces. In the three bundles the fields `egaIV1757SmoothNormal` and `raynaudLNM119Normal` are
dropped and the conversions no longer pass them. The live chain reads the two fields in one place,
`openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk`, as two arguments of
`Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`; in the copy, `y3FullThreeRepZ30` is
`Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final` of the seven printed rows, in the same
order. The copy of `sixContactMin_of_open104_cmj_vk` hands over to the original
`sixContactMin_of_open101_cmj_vk`, whose bundle `OpenResearchLeaves80CMJ_vk` carries neither field.
Names are changed only in code; the docstrings and comments of the copied blocks are verbatim, and
each block names its source in its `-- copied from` lines. The originals are unchanged.
-/
'''

TAIL_TEMPLATE = '''import ZInQKernel.OneProof.H.TailZ118
import ZInQKernel.OneProof.H.AbProjChain
import ZInQKernel.Contrib.OneProof.AbelianProjective.Assembly

/-! # OneProof H, abproj-fold: `sixContactMin_of_open112`

Fields removed: `egaIV1757SmoothNormal` (EGA IV (17.5.7)) and `raynaudLNM119Normal` (Raynaud, LNM 119,
Ch. XI), with no new leaf. The chain read them only as two arguments of
`Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`; `y3FullThreeRepZ30` now comes from the
seven printed rows by `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`
(`Contrib/OneProof/AbelianProjective/Assembly.lean`). The copy chain `AbProjChain.lean` carries the
change down to that reader. -/

namespace HDec

namespace HSyn

/-- `OpenResearchLeaves89` without `egaIV1757SmoothNormal` and `raynaudLNM119Normal` (abproj-fold). -/
{struct}

/-- The copy chain's `OpenResearchLeaves88_vk_h_ab` from `OpenResearchLeaves90`: the same fields, passed through. -/
{conv}

/-- **G0 with only the open leaves and the open glue** (abproj-fold; through the copy chain). -/
theorem sixContactMin_of_open112 (r : OpenResearchLeaves90) (t : OpenTextbookLeaves18) (l : OpenAddedLeaves31) : ZInQ.SixContactMin :=
  sixContactMin_of_open110_vk_h_ab (openResearchLeaves88_vk_h_ab_of_OpenResearchLeaves90 r) t l

end HSyn

end HDec

#print axioms HDec.HSyn.sixContactMin_of_open112
'''

MAIN_PARAGRAPH = '''The abproj fold (`TailZ119`, `OneProof/H/AbProjChain.lean`) removes the research fields
`egaIV1757SmoothNormal` (EGA IV (17.5.7)) and `raynaudLNM119Normal` (Raynaud, LNM 119, Ch. XI) with no
new leaf. The chain read them only as two arguments of
`Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`; `y3FullThreeRepZ30` now comes from the
seven printed rows by `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final`, the
abelian-projective route of `Contrib/OneProof/AbelianProjective/`. `OpenResearchLeaves90` is the new
generation and `HDec.HSyn.sixContactMin_of_open112` the new top (38 → 36 assumptions).

'''


def main():
    if len(sys.argv) < 3:
        die('usage: gen_abproj_fold.py <repo-root> <out-dir> [--apply]')
    root, outdir = sys.argv[1], sys.argv[2]
    apply = '--apply' in sys.argv[3:]
    outputs = {
        OUT_CHAIN: gen_chain(root),
        OUT_TAIL: gen_tail(root),
        F_MAIN: edit_main(root),
        F_KINDS: edit_kinds(root),
    }
    for rel, text in outputs.items():
        p = os.path.join(outdir, os.path.basename(rel))
        expect(not os.path.exists(p), f'{p} exists')
        with open(p, 'w', encoding='utf-8') as f:
            f.write(text)
        print(f'wrote {p}: {text.count(chr(10))} lines')
    if apply:
        for rel in (OUT_CHAIN, OUT_TAIL):
            expect(not os.path.exists(os.path.join(root, rel)), f'{rel} exists in the repository')
        for rel, text in outputs.items():
            with open(os.path.join(root, rel), 'w', encoding='utf-8') as f:
                f.write(text)
            print(f'applied {rel}')


if __name__ == '__main__':
    main()
