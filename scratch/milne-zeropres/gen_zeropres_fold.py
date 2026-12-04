#!/usr/bin/env python3
"""zero-preserving fold generator: remove the research field `milneZeroPreservingHomLN` from the live chain of
`ZInQ.OneProof.frozenTarget` by proving it.

Shape: direct discharge at the top (the shape autofold.py writes; precedents imq-fold, TailZ120, and the milne fold,
TailZ121). The proof has exactly the field's type:
- `Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof : Y3Buzzard.ZeroPreservingIsHomLN`
  (`ZInQKernel/Contrib/OneProof/ZeroPreservingLN/Pushforward.lean`).
So no declaration of the chain is copied: the new generation `OpenResearchLeaves93` (TailZ122) is
`OpenResearchLeaves92` without the field, the conversion to `OpenResearchLeaves92` fills it with the proof and passes
the other fields through, and the new top `sixContactMin_of_open115` hands over to `sixContactMin_of_open114`.
`frozenTarget` switches to the new generation; the field's row leaves kinds.tsv (claims.tsv has none, which is
asserted).

Input: ONLY the named files below (`NAMED_INPUTS`). No glob, no directory listing, no other file is opened. Every
substitution is asserted (exact count); the script stops at the first failed assertion.

Usage, from anywhere:
    python3 gen_zeropres_fold.py <repo-root> <out-dir> [--apply]
Without --apply it writes every output under <out-dir> only (nothing in the repository). With --apply it also
writes the new module and the edited Main.lean and kinds.tsv into <repo-root>.
"""
import os
import re
import sys

F_TAIL = 'ZInQKernel/OneProof/H/TailZ121.lean'
F_MAIN = 'ZInQKernel/OneProof/Main.lean'
F_KINDS = 'docs/one-proof/kinds.tsv'
F_CLAIMS = 'docs/one-proof/claims.tsv'
NAMED_INPUTS = [F_TAIL, F_MAIN, F_KINDS, F_CLAIMS]

OUT_TAIL = 'ZInQKernel/OneProof/H/TailZ122.lean'

# (field, its type as written in the structure, the proof that fills it)
FIELDS = [
    ('milneZeroPreservingHomLN', '_root_.Y3Buzzard.ZeroPreservingIsHomLN',
     '_root_.Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof'),
]
NAMES = [f for f, _, _ in FIELDS]
TYPE = {f: t for f, t, _ in FIELDS}
PROOF = {f: p for f, _, p in FIELDS}
OLD_GEN, NEW_GEN = 'OpenResearchLeaves92', 'OpenResearchLeaves93'
OLD_TOP, NEW_TOP = 'sixContactMin_of_open114', 'sixContactMin_of_open115'
CONV = 'openResearchLeaves92_of_OpenResearchLeaves93'


def die(msg):
    print('gen_zeropres_fold: ' + msg)
    sys.exit(1)


def expect(cond, msg):
    if not cond:
        die('assertion failed: ' + msg)


def read(root, rel):
    expect(rel in NAMED_INPUTS, f'{rel} is not a named input')
    with open(os.path.join(root, rel), encoding='utf-8') as f:
        return f.read()


def structure_block(lines):
    """The lines of `structure OpenResearchLeaves92 : Prop where` up to the blank line ending it."""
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
    new_struct = struct
    for name in NAMES:
        new_struct = drop_field_group(new_struct, name)
    expect(new_struct[0] == f'structure {OLD_GEN} : Prop where', 'structure header')
    new_struct[0] = f'structure {NEW_GEN} : Prop where'
    new_fields = field_names(new_struct)
    expect(new_fields == [f for f in fields if f not in NAMES], 'the other fields, in order')
    expect(len(new_fields) == len(fields) - len(NAMES), 'one field fewer')
    # The existing conversion out of OpenResearchLeaves92 passes every field of OpenResearchLeaves92 through, in
    # structure order (its other lines fill fields of the older generation with proofs); check that, so that the
    # new conversion (same order) covers exactly the fields.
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
        ('import ZInQKernel.OneProof.H.TailZ121\n', 'import ZInQKernel.OneProof.H.TailZ122\n'),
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


TAIL_TEMPLATE = '''import ZInQKernel.OneProof.H.TailZ121
import ZInQKernel.Contrib.OneProof.ZeroPreservingLN.Pushforward

/-! # OneProof H, zero-preserving fold: `sixContactMin_of_open115`

Field removed: `milneZeroPreservingHomLN` (Milne, Abelian varieties (1986), Corollary 20.2(a), over locally noetherian
bases and in relative dimension 2), with no new leaf. Lean proves it:
`Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof` (`Contrib/OneProof/ZeroPreservingLN/`) turns a morphism of
FECs that fixes the identity into an endomorphism of their fibre product and applies the endomorphism rigidity of
`Contrib/OneProof/MumfordRigidity.lean` (`isMonHom_of_pushforward`), with `𝒪_S ≅ p_*𝒪_X` for proper, smooth,
geometrically connected morphisms over a locally noetherian base proved from vendored theorems of the Fermat's Last
Theorem development (`Contrib/ProperPushforward/`). The conversion fills the field with this proof; the chain below
`OpenResearchLeaves92` is unchanged. -/

namespace HDec

namespace HSyn

/-- `OpenResearchLeaves92` without `milneZeroPreservingHomLN` (zero-preserving fold). -/
{struct}

/-- `OpenResearchLeaves92` from `OpenResearchLeaves93`: `milneZeroPreservingHomLN` proved, the other fields passed
through. -/
{conv}

/-- **G0 with only the open leaves and the open glue** (zero-preserving fold). -/
theorem sixContactMin_of_open115 (r : OpenResearchLeaves93) (t : OpenTextbookLeaves18) (l : OpenAddedLeaves31) : ZInQ.SixContactMin :=
  sixContactMin_of_open114 (openResearchLeaves92_of_OpenResearchLeaves93 r) t l

end HSyn

end HDec

#print axioms HDec.HSyn.sixContactMin_of_open115
'''

MAIN_PARAGRAPH = '''The zero-preserving fold (`TailZ122`) removes the research field `milneZeroPreservingHomLN` (Milne, Abelian
varieties (1986), Corollary 20.2(a), over locally noetherian bases) with no new leaf:
`Y3Buzzard.ZeroPreservingLN.zeroPreservingIsHomLN_proof` (`Contrib/OneProof/ZeroPreservingLN/`) turns a morphism of
FECs that fixes the identity into an endomorphism of their fibre product and applies the endomorphism rigidity of
`Contrib/OneProof/MumfordRigidity.lean`, with `𝒪_S ≅ p_*𝒪_X` proved from vendored theorems of the Fermat's Last
Theorem development (`Contrib/ProperPushforward/`). `OpenResearchLeaves93` is the new generation and
`HDec.HSyn.sixContactMin_of_open115` the new top (28 → 27 assumptions).

'''


def main():
    if len(sys.argv) < 3:
        die('usage: gen_zeropres_fold.py <repo-root> <out-dir> [--apply]')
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
