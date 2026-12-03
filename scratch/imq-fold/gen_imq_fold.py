#!/usr/bin/env python3
"""imq-fold generator: remove the research field `fowlerProp27PrintCanonical` from the live chain of
`ZInQ.OneProof.frozenTarget` by proving it.

Shape: direct discharge at the top (the shape autofold.py writes; precedents TailZ92 to TailZ102).
`ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof`
(`ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/FowlerRow.lean`) has exactly the field's type,
`HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical`, so no declaration of the chain is copied: the
new generation `OpenResearchLeaves91` (TailZ120) is `OpenResearchLeaves90` without the field, the
conversion to `OpenResearchLeaves90` fills the field with the proof and passes the other fields through,
and the new top `sixContactMin_of_open113` hands over to `sixContactMin_of_open112`. `frozenTarget`
switches to the new generation; the rows of the field leave kinds.tsv and claims.tsv.

Input: ONLY the named files below (`NAMED_INPUTS`). No glob, no directory listing, no other file is
opened. Every substitution is asserted (exact count); the script stops at the first failed assertion.

Usage, from anywhere:
    python3 gen_imq_fold.py <repo-root> <out-dir> [--apply]
Without --apply it writes every output under <out-dir> only (nothing in the repository). With
--apply it also writes the new module and the edited Main.lean, kinds.tsv and claims.tsv into
<repo-root>.
"""
import os
import re
import sys

F_TAIL = 'ZInQKernel/OneProof/H/TailZ119.lean'
F_MAIN = 'ZInQKernel/OneProof/Main.lean'
F_KINDS = 'docs/one-proof/kinds.tsv'
F_CLAIMS = 'docs/one-proof/claims.tsv'
NAMED_INPUTS = [F_TAIL, F_MAIN, F_KINDS, F_CLAIMS]

OUT_TAIL = 'ZInQKernel/OneProof/H/TailZ120.lean'

FIELD = 'fowlerProp27PrintCanonical'
FIELD_TYPE = 'HDec.CMBranch.FowlerBridges.FowlerProp27PrintCanonical'
PROOF = '_root_.ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof'
OLD_GEN, NEW_GEN = 'OpenResearchLeaves90', 'OpenResearchLeaves91'
OLD_TOP, NEW_TOP = 'sixContactMin_of_open112', 'sixContactMin_of_open113'
CONV = 'openResearchLeaves90_of_OpenResearchLeaves91'


def die(msg):
    print('gen_imq_fold: ' + msg)
    sys.exit(1)


def expect(cond, msg):
    if not cond:
        die('assertion failed: ' + msg)


def read(root, rel):
    expect(rel in NAMED_INPUTS, f'{rel} is not a named input')
    with open(os.path.join(root, rel), encoding='utf-8') as f:
        return f.read()


def structure_block(lines):
    """The lines of `structure OpenResearchLeaves90 : Prop where` up to the blank line ending it."""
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
    """Drop the field `name` with its docstring; assert exactly one."""
    hits = [i for i, l in enumerate(block) if l.startswith('  ' + name + ' : ')]
    expect(len(hits) == 1, f'field {name} found {len(hits)} times')
    f = hits[0]
    expect(block[f] == f'  {name} : {FIELD_TYPE}', f'field {name} has an unexpected type: {block[f]!r}')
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
    expect(fields.count(FIELD) == 1, f'{FIELD} is not a field of {OLD_GEN} exactly once')
    new_struct = drop_field_group(struct, FIELD)
    expect(new_struct[0] == f'structure {OLD_GEN} : Prop where', 'structure header')
    new_struct[0] = f'structure {NEW_GEN} : Prop where'
    new_fields = field_names(new_struct)
    expect(new_fields == [f for f in fields if f != FIELD], 'the other fields, in order')
    # The existing conversion out of OpenResearchLeaves90 passes every field through, in structure order;
    # check that, so that the new conversion (same order) covers exactly the fields.
    conv_hdr = [i for i, l in enumerate(lines)
                if l.startswith('theorem ') and f'(n : {OLD_GEN})' in l and l.endswith(' where')]
    expect(len(conv_hdr) == 1, f'conversion out of {OLD_GEN} found {len(conv_hdr)} times')
    c = conv_hdr[0] + 1
    passed = []
    while c < len(lines) and lines[c].strip() != '':
        m = re.match(r'^  ([A-Za-z_][\w\']*) := n\.([A-Za-z_][\w\']*)$', lines[c])
        expect(m is not None and m.group(1) == m.group(2), f'unexpected conversion line {lines[c]!r}')
        passed.append(m.group(1))
        c += 1
    expect(passed == fields, 'the existing conversion passes every field in structure order')
    conv = [f'theorem {CONV} (n : {NEW_GEN}) : {OLD_GEN} where']
    for f in fields:
        conv.append(f'  {f} := {PROOF}' if f == FIELD else f'  {f} := n.{f}')
    top_old = [l for l in lines if l.startswith(f'theorem {OLD_TOP} ')]
    expect(len(top_old) == 1, f'{OLD_TOP} found {len(top_old)} times')
    expect(top_old[0] == f'theorem {OLD_TOP} (r : {OLD_GEN}) (t : OpenTextbookLeaves18) '
           f'(l : OpenAddedLeaves31) : ZInQ.SixContactMin :=', f'{OLD_TOP} signature')
    text = TAIL_TEMPLATE.format(struct='\n'.join(new_struct), conv='\n'.join(conv))
    expect(not any(l.startswith('  ' + FIELD + ' : ') for l in new_struct), f'{FIELD} left in {NEW_GEN}')
    expect(sum(1 for l in conv if l.startswith('  ' + FIELD + ' := ')) == 1, 'one filled line')
    expect(text.count(f'  {FIELD} := {PROOF}\n') == 1, 'the proof fills the field once')
    return text


def edit_main(root):
    s = read(root, F_MAIN)
    subs = [
        ('import ZInQKernel.OneProof.H.TailZ119\n', 'import ZInQKernel.OneProof.H.TailZ120\n'),
        (f'(r : HDec.HSyn.{OLD_GEN})', f'(r : HDec.HSyn.{NEW_GEN})'),
        (f'(HDec.HSyn.{OLD_TOP} r t l)', f'(HDec.HSyn.{NEW_TOP} r t l)'),
        ('The hypotheses of `frozenTarget` are therefore exactly the open statements.',
         MAIN_PARAGRAPH + 'The hypotheses of `frozenTarget` are therefore exactly the open statements.'),
    ]
    for old, new in subs:
        expect(s.count(old) == 1, f'Main.lean: {old!r} found {s.count(old)} times')
        s = s.replace(old, new)
    return s


def drop_row(root, rel, prefix):
    s = read(root, rel)
    lines = s.split('\n')
    hits = [i for i, l in enumerate(lines) if l.startswith(prefix)]
    expect(len(hits) == 1, f'{rel}: row {prefix!r} found {len(hits)} times')
    del lines[hits[0]]
    out = '\n'.join(lines)
    expect(FIELD + '\t' not in out, f'{rel}: another row names {FIELD}')
    return out


TAIL_TEMPLATE = '''import ZInQKernel.OneProof.H.TailZ119
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.FowlerRow

/-! # OneProof H, imq-fold: `sixContactMin_of_open113`

Field removed: `fowlerProp27PrintCanonical` (Fowler, Proposition 2·7, at the canonical order of each
discriminant), with no new leaf. It is proved for every `n`:
`ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof`
(`Contrib/OneProof/ImagQuadClassNumber/FowlerRow.lean`), from an explicit lower bound for the class
numbers of imaginary quadratic fields and two bounds for orders through Tau Ceti's ray class groups.
The conversion fills the field with that proof; the chain below `OpenResearchLeaves90` is unchanged. -/

namespace HDec

namespace HSyn

/-- `OpenResearchLeaves90` without `fowlerProp27PrintCanonical` (imq-fold). -/
{struct}

/-- `OpenResearchLeaves90` from `OpenResearchLeaves91`: `fowlerProp27PrintCanonical` proved, the other
fields passed through. -/
{conv}

/-- **G0 with only the open leaves and the open glue** (imq-fold). -/
theorem sixContactMin_of_open113 (r : OpenResearchLeaves91) (t : OpenTextbookLeaves18) (l : OpenAddedLeaves31) : ZInQ.SixContactMin :=
  sixContactMin_of_open112 (openResearchLeaves90_of_OpenResearchLeaves91 r) t l

end HSyn

end HDec

#print axioms HDec.HSyn.sixContactMin_of_open113
'''

MAIN_PARAGRAPH = '''The imq fold (`TailZ120`) removes the research field `fowlerProp27PrintCanonical` (Fowler, Proposition 2·7)
with no new leaf: `ZInQ.ImagQuadClassNumber.fowlerProp27PrintCanonical_proof` proves it for every `n`
(`Contrib/OneProof/ImagQuadClassNumber/`), from an explicit lower bound for the class numbers of imaginary
quadratic fields, vendored with its dependencies under `ImagQuadClassNumber/Vendor/`, and two bounds for orders
through Tau Ceti's ray class groups. `OpenResearchLeaves91` is the new generation and
`HDec.HSyn.sixContactMin_of_open113` the new top (32 → 31 assumptions).

'''


def main():
    if len(sys.argv) < 3:
        die('usage: gen_imq_fold.py <repo-root> <out-dir> [--apply]')
    root, outdir = sys.argv[1], sys.argv[2]
    apply = '--apply' in sys.argv[3:]
    outputs = {
        OUT_TAIL: gen_tail(root),
        F_MAIN: edit_main(root),
        F_KINDS: drop_row(root, F_KINDS, 'research\t' + FIELD + '\t'),
        F_CLAIMS: drop_row(root, F_CLAIMS, FIELD + '\t'),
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
