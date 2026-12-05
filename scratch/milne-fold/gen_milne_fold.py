#!/usr/bin/env python3
"""milne-fold generator: remove the research fields `milneTorsionCount`, `milneProp207At3` and
`milneProp207At5` from the live chain of `ZInQ.OneProof.frozenTarget` by proving them.

Shape: direct discharge at the top (the shape autofold.py writes; precedent imq-fold, TailZ120).
The three proofs have exactly the fields' types:
- `Y3Buzzard.Rem84.milneRem84_proof : Y3Buzzard.MilneRem84` (`ZInQKernel/Contrib/OneProof/MilneRem84.lean`);
- `Y3Buzzard.Prop207.milneProp207_three : Y3Buzzard.MilneProp207 3` and
  `Y3Buzzard.Prop207.milneProp207_five : Y3Buzzard.MilneProp207 5` (`ZInQKernel/Contrib/OneProof/MilneProp207.lean`).
So no declaration of the chain is copied: the new generation `OpenResearchLeaves92` (TailZ121) is
`OpenResearchLeaves91` without the three fields, the conversion to `OpenResearchLeaves91` fills them with
the proofs and passes the other fields through, and the new top `sixContactMin_of_open114` hands over
to `sixContactMin_of_open113`. `frozenTarget` switches to the new generation; the rows of the fields
leave kinds.tsv (claims.tsv has none, which is asserted).

Input: ONLY the named files below (`NAMED_INPUTS`). No glob, no directory listing, no other file is
opened. Every substitution is asserted (exact count); the script stops at the first failed assertion.

Usage, from anywhere:
    python3 gen_milne_fold.py <repo-root> <out-dir> [--apply]
Without --apply it writes every output under <out-dir> only (nothing in the repository). With
--apply it also writes the new module and the edited Main.lean and kinds.tsv into <repo-root>.
"""
import os
import re
import sys

F_TAIL = 'ZInQKernel/OneProof/H/TailZ120.lean'
F_MAIN = 'ZInQKernel/OneProof/Main.lean'
F_KINDS = 'docs/one-proof/kinds.tsv'
F_CLAIMS = 'docs/one-proof/claims.tsv'
NAMED_INPUTS = [F_TAIL, F_MAIN, F_KINDS, F_CLAIMS]

OUT_TAIL = 'ZInQKernel/OneProof/H/TailZ121.lean'

# (field, its type as written in the structure, the proof that fills it), in structure order
FIELDS = [
    ('milneProp207At3', '_root_.Y3Buzzard.MilneProp207 3', '_root_.Y3Buzzard.Prop207.milneProp207_three'),
    ('milneTorsionCount', '_root_.Y3Buzzard.MilneRem84', '_root_.Y3Buzzard.Rem84.milneRem84_proof'),
    ('milneProp207At5', '_root_.Y3Buzzard.MilneProp207 5', '_root_.Y3Buzzard.Prop207.milneProp207_five'),
]
NAMES = [f for f, _, _ in FIELDS]
TYPE = {f: t for f, t, _ in FIELDS}
PROOF = {f: p for f, _, p in FIELDS}
OLD_GEN, NEW_GEN = 'OpenResearchLeaves91', 'OpenResearchLeaves92'
OLD_TOP, NEW_TOP = 'sixContactMin_of_open113', 'sixContactMin_of_open114'
CONV = 'openResearchLeaves91_of_OpenResearchLeaves92'


def die(msg):
    print('gen_milne_fold: ' + msg)
    sys.exit(1)


def expect(cond, msg):
    if not cond:
        die('assertion failed: ' + msg)


def read(root, rel):
    expect(rel in NAMED_INPUTS, f'{rel} is not a named input')
    with open(os.path.join(root, rel), encoding='utf-8') as f:
        return f.read()


def structure_block(lines):
    """The lines of `structure OpenResearchLeaves91 : Prop where` up to the blank line ending it."""
    header = f'structure {OLD_GEN} : Prop where'
    idx = [i for i, l in enumerate(lines) if l == header]
    expect(len(idx) == 1, f'{header!r} found {len(idx)} times')
    h = idx[0]
    expect(lines[h - 1].startswith('/--') and lines[h - 1].endswith('-/'),
           'one-line docstring expected above the structure')
    e = h + 1
    while e < len(lines) and lines[e].strip() != '':
        expect(lines[e].startswith('  '), f'unexpected unindented line in the structure: {lines[e]!r}')
        e += 1
    return h, e


def field_names(block):
    """Field names of a structure block, in order (lines `  name : type` outside docstrings)."""
    names, depth = [], 0
    for l in block[1:]:
        if depth == 0:
            m = re.match(r'^  ([A-Za-z_][\w\']*) : ', l)
            if m:
                names.append(m.group(1))
        depth += l.count('/-') - l.count('-/')
        expect(depth >= 0, 'unbalanced docstring in the structure')
    expect(depth == 0, 'unterminated docstring in the structure')
    return names


def drop_field_group(block, name):
    """Drop the field `name` with its docstring; assert exactly one, with the expected type."""
    hits = [i for i, l in enumerate(block) if l.startswith('  ' + name + ' : ')]
    expect(len(hits) == 1, f'field {name} found {len(hits)} times')
    f = hits[0]
    expect(block[f] == f'  {name} : {TYPE[name]}', f'field {name} has an unexpected type: {block[f]!r}')
    d = f - 1
    expect(block[d].rstrip().endswith('-/'), f'field {name} has no docstring just above')
    while not block[d].lstrip().startswith('/--'):
        d -= 1
    return block[:d] + block[f + 1:]


def gen_tail(root):
    lines = read(root, F_TAIL).split('\n')
    h, e = structure_block(lines)
    struct = lines[h:e]
    fields = field_names(struct)
    for name in NAMES:
        expect(fields.count(name) == 1, f'{name} is not a field of {OLD_GEN} exactly once')
    expect([f for f in fields if f in NAMES] == NAMES, 'the three fields, in structure order')
    new_struct = struct
    for name in NAMES:
        new_struct = drop_field_group(new_struct, name)
    expect(new_struct[0] == f'structure {OLD_GEN} : Prop where', 'structure header')
    new_struct[0] = f'structure {NEW_GEN} : Prop where'
    new_fields = field_names(new_struct)
    expect(new_fields == [f for f in fields if f not in NAMES], 'the other fields, in order')
    expect(len(new_fields) == len(fields) - 3, 'three fields fewer')
    # The existing conversion out of OpenResearchLeaves91 passes every field of OpenResearchLeaves91
    # through, in structure order (its other lines fill fields of the older generation with proofs);
    # check that, so that the new conversion (same order) covers exactly the fields.
    conv_hdr = [i for i, l in enumerate(lines)
                if l.startswith('theorem ') and f'(n : {OLD_GEN})' in l and l.endswith(' where')]
    expect(len(conv_hdr) == 1, f'conversion out of {OLD_GEN} found {len(conv_hdr)} times')
    c = conv_hdr[0] + 1
    passed = []
    while c < len(lines) and lines[c].strip() != '':
        m = re.match(r'^  ([A-Za-z_][\w\']*) := n\.([A-Za-z_][\w\']*)$', lines[c])
        if m is not None:
            expect(m.group(1) == m.group(2), f'unexpected conversion line {lines[c]!r}')
            passed.append(m.group(1))
        else:
            m2 = re.match(r'^  ([A-Za-z_][\w\']*) := _root_\.[\w.\']+$', lines[c])
            expect(m2 is not None and m2.group(1) not in fields,
                   f'unexpected conversion line {lines[c]!r}')
        c += 1
    expect(passed == fields, 'the existing conversion passes every field in structure order')
    conv = [f'theorem {CONV} (n : {NEW_GEN}) : {OLD_GEN} where']
    for f in fields:
        conv.append(f'  {f} := {PROOF[f]}' if f in NAMES else f'  {f} := n.{f}')
    top_old = [l for l in lines if l.startswith(f'theorem {OLD_TOP} ')]
    expect(len(top_old) == 1, f'{OLD_TOP} found {len(top_old)} times')
    expect(top_old[0] == f'theorem {OLD_TOP} (r : {OLD_GEN}) (t : OpenTextbookLeaves18) '
           f'(l : OpenAddedLeaves31) : ZInQ.SixContactMin :=', f'{OLD_TOP} signature')
    text = TAIL_TEMPLATE.format(struct='\n'.join(new_struct), conv='\n'.join(conv))
    for name in NAMES:
        expect(not any(l.startswith('  ' + name + ' : ') for l in new_struct), f'{name} left in {NEW_GEN}')
        expect(sum(1 for l in conv if l.startswith('  ' + name + ' := ')) == 1, f'one filled line for {name}')
        expect(text.count(f'  {name} := {PROOF[name]}\n') == 1, f'the proof fills {name} once')
    return text


def edit_main(root):
    s = read(root, F_MAIN)
    subs = [
        ('import ZInQKernel.OneProof.H.TailZ120\n', 'import ZInQKernel.OneProof.H.TailZ121\n'),
        (f'(r : HDec.HSyn.{OLD_GEN})', f'(r : HDec.HSyn.{NEW_GEN})'),
        (f'(HDec.HSyn.{OLD_TOP} r t l)', f'(HDec.HSyn.{NEW_TOP} r t l)'),
        ('The hypotheses of `frozenTarget` are therefore exactly the open statements.',
         MAIN_PARAGRAPH + 'The hypotheses of `frozenTarget` are therefore exactly the open statements.'),
    ]
    for old, new in subs:
        expect(s.count(old) == 1, f'Main.lean: {old!r} found {s.count(old)} times')
        s = s.replace(old, new)
    return s


def drop_rows(root, rel, prefixes):
    s = read(root, rel)
    lines = s.split('\n')
    for prefix in prefixes:
        hits = [i for i, l in enumerate(lines) if l.startswith(prefix)]
        expect(len(hits) == 1, f'{rel}: row {prefix!r} found {len(hits)} times')
        del lines[hits[0]]
    out = '\n'.join(lines)
    for name in NAMES:
        expect('\t' + name + '\t' not in out, f'{rel}: another row names {name}')
    expect(len(out.split('\n')) == len(s.split('\n')) - len(prefixes), f'{rel}: exactly the rows dropped')
    return out


def check_claims(root):
    lines = read(root, F_CLAIMS).split('\n')
    for name in NAMES:
        hits = [l for l in lines if l.startswith(name + '\t')]
        expect(not hits, f'{F_CLAIMS}: {name} has {len(hits)} rows (none expected)')


TAIL_TEMPLATE = '''import ZInQKernel.OneProof.H.TailZ120
import ZInQKernel.Contrib.OneProof.MilneRem84
import ZInQKernel.Contrib.OneProof.MilneProp207

/-! # OneProof H, milne-fold: `sixContactMin_of_open114`

Fields removed: `milneTorsionCount` (Milne, Abelian varieties (1986), Remark 8.4 with Theorem 8.2),
`milneProp207At3` and `milneProp207At5` (Proposition 20.7 at `n = 3` and `n = 5`), with no new leaf. Lean
proves them: `Y3Buzzard.Rem84.milneRem84_proof` (`Contrib/OneProof/MilneRem84.lean`) counts the torsion
points of each geometric fibre with the torsion count of the vendored good-reduction library, and
`Y3Buzzard.Prop207.milneProp207_three` and `Y3Buzzard.Prop207.milneProp207_five`
(`Contrib/OneProof/MilneProp207.lean`) make multiplication by `3` and by `5` finite and étale, from
`H101DirectFieldRoute.multiplication_etale` over the charts of an affine cover. The conversion fills the
three fields with these proofs; the chain below `OpenResearchLeaves91` is unchanged. -/

namespace HDec

namespace HSyn

/-- `OpenResearchLeaves91` without `milneTorsionCount`, `milneProp207At3` and `milneProp207At5` (milne-fold). -/
{struct}

/-- `OpenResearchLeaves91` from `OpenResearchLeaves92`: `milneTorsionCount`, `milneProp207At3` and
`milneProp207At5` proved, the other fields passed through. -/
{conv}

/-- **G0 with only the open leaves and the open glue** (milne-fold). -/
theorem sixContactMin_of_open114 (r : OpenResearchLeaves92) (t : OpenTextbookLeaves18) (l : OpenAddedLeaves31) : ZInQ.SixContactMin :=
  sixContactMin_of_open113 (openResearchLeaves91_of_OpenResearchLeaves92 r) t l

end HSyn

end HDec

#print axioms HDec.HSyn.sixContactMin_of_open114
'''

MAIN_PARAGRAPH = '''The milne fold (`TailZ121`) removes the research fields `milneTorsionCount` (Milne, Abelian varieties (1986),
Remark 8.4 with Theorem 8.2), `milneProp207At3` and `milneProp207At5` (Proposition 20.7 at `n = 3` and `n = 5`)
with no new leaf: `Y3Buzzard.Rem84.milneRem84_proof` (`Contrib/OneProof/MilneRem84.lean`) counts the torsion points
of each geometric fibre with the torsion count of the vendored good-reduction library, and
`Y3Buzzard.Prop207.milneProp207_three` and `milneProp207_five` (`Contrib/OneProof/MilneProp207.lean`) make
multiplication by `3` and by `5` finite and étale, from `H101DirectFieldRoute.multiplication_etale` over the charts
of an affine cover. `OpenResearchLeaves92` is the new generation and `HDec.HSyn.sixContactMin_of_open114` the new
top (31 → 28 assumptions).

'''


def main():
    if len(sys.argv) < 3:
        die('usage: gen_milne_fold.py <repo-root> <out-dir> [--apply]')
    root, outdir = sys.argv[1], sys.argv[2]
    apply = '--apply' in sys.argv[3:]
    check_claims(root)
    outputs = {
        OUT_TAIL: gen_tail(root),
        F_MAIN: edit_main(root),
        F_KINDS: drop_rows(root, F_KINDS, ['research\t' + n + '\t' for n in NAMES]),
    }
    for rel, text in outputs.items():
        p = os.path.join(outdir, os.path.basename(rel))
        expect(not os.path.exists(p), f'{p} exists')
        with open(p, 'w', encoding='utf-8') as f:
            f.write(text)
        print(f'wrote {p}: {text.count(chr(10))} lines')
    if apply:
        expect(not os.path.exists(os.path.join(root, OUT_TAIL)), f'{OUT_TAIL} exists in the repository')
        for rel, text in outputs.items():
            with open(os.path.join(root, rel), 'w', encoding='utf-8') as f:
                f.write(text)
            print(f'applied {rel}')


if __name__ == '__main__':
    main()
