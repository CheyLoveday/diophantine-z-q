#!/usr/bin/env python3
"""Check that the roadmap (blueprint/roadmap/) agrees with the Lean and the records in this checkout.

Three checks, each read-only unless --fix is given:

1. Every Lean name in a page's annotation (blueprint/links/roadmap/<page>.jsonl, where autoform-bot reads a page's
   facts since 0.8.0) is a declaration or a structure field in a Lean file of the repository. Pages that say their
   Lean is kept only at the tag `route-k-final` are skipped. The check fails when it finds no name at all, and on a
   page whose frontmatter holds anything but autoform-bot's settings, which autoform-bot no longer reads.
2. The height-decomposition chapter is what scripts/one_proof/vault_chapter/gen.py writes from the current
   Lean and docs/one-proof/ records. The generator runs on a scratch copy; --fix runs it on this checkout.
3. Every `RCLeaves.x`, `PreLeaves.x` or `PostLeaves.x` in a page names a field of that structure or a theorem
   `RCLeaves.x` (the fields of Theorem 5.3's remaining hypotheses, in RC/Wiring/Leaves.lean).

Exit status 1 when any check finds drift. Usage: python3 scripts/roadmap/check_current.py [--fix]
"""
import filecmp
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
ROADMAP = os.path.join(ROOT, 'blueprint', 'roadmap')
LINKS = os.path.join(ROOT, 'blueprint', 'links')
KEYWORDS = 'theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque'
ROUTE_K_ONLY = ("not on this fork's main", 'Partly removed from the Lean development')
# The frontmatter keys autoform-bot still reads (annotations.py SETTINGS); every other key is ignored since 0.8.0.
SETTINGS = ('open_statements', 'tracks_lean', 'published', 'coverage_list_limit')


def git_grep(pattern):
    out = subprocess.run(['git', 'grep', '-h', '-E', pattern, '--', '*.lean'],
                         cwd=ROOT, capture_output=True, text=True)
    return out.stdout.splitlines()


def frontmatter(text):
    m = re.match(r'---\n(.*?)\n---', text, re.S)
    return m.group(1) if m else ''


def pages():
    for path in sorted(glob.glob(os.path.join(ROADMAP, '**', '*.md'), recursive=True)):
        with open(path, encoding='utf-8') as f:
            yield os.path.relpath(path, ROOT), f.read()


def annotation_of(path):
    """The annotation of the page *path* (relative to the root): blueprint/links/roadmap/<page>.jsonl."""
    return os.path.join('blueprint', 'links', os.path.relpath(path, 'blueprint'))[:-len('.md')] + '.jsonl'


def lean_names(path, bad):
    """The project's Lean names of the page *path* (relative to the root): the ends of its annotation that name a
    declaration and have no uri of their own, so belong to the project through the folder's _defaults.json. Mathlib
    ends live in blueprint/links/mathlib/ and are not read here. A missing annotation or an unreadable line goes to
    *bad*, and gives None."""
    annotation = annotation_of(path)
    if not os.path.exists(os.path.join(ROOT, annotation)):
        bad.append(f'{path}: no annotation {annotation}')
        return None
    names = []
    with open(os.path.join(ROOT, annotation), encoding='utf-8') as f:
        for number, line in enumerate(f, 1):
            if not line.strip():
                continue
            try:
                ends = json.loads(line).get('object', [])
            except (ValueError, AttributeError) as e:
                bad.append(f'{annotation}:{number}: not a JSON record ({e})')
                continue
            names += [end['location']['declaration'] for end in ends
                      if isinstance(end, dict) and 'uri' not in end and 'declaration' in (end.get('location') or {})]
    return names


def check_lean_names():
    decls = set()
    for line in git_grep(rf'({KEYWORDS})[[:space:]]+[^[:space:]]+'):
        m = re.search(rf'\b({KEYWORDS})\s+([^\s(:{{]+)', line)
        if m:
            decls.add(m.group(2).split('.')[-1])
    fields = {m.group(1) for line in git_grep(r'^[[:space:]]+[A-Za-z_][A-Za-z0-9_\x27]*[[:space:]]*:')
              if (m := re.match(r"\s+([A-Za-z_][\w']*)\s*:", line))}
    bad, checked, read = [], 0, 0
    seen = set()
    for path, text in pages():
        unread = [k for k in re.findall(r'^([A-Za-z_]\w*)\s*:', frontmatter(text), re.M) if k not in SETTINGS]
        if unread:
            bad.append(f'{path}: frontmatter {", ".join(unread)} is not read by autoform-bot since 0.8.0; '
                       '`autoform migrate links blueprint --write` moves it into blueprint/links/')
        seen.add(annotation_of(path))
        names = lean_names(path, bad)
        if names is None:
            continue
        read += 1
        if any(marker in text for marker in ROUTE_K_ONLY):
            continue
        for name in names:
            checked += 1
            short = name.split('.')[-1]
            if short not in decls and short not in fields:
                bad.append(f'{path}: lean name {name} is not declared in any Lean file')
    for annotation in sorted(glob.glob(os.path.join(LINKS, 'roadmap', '**', '*.jsonl'), recursive=True)):
        if os.path.relpath(annotation, ROOT) not in seen:
            bad.append(f'{os.path.relpath(annotation, ROOT)}: annotates no page of blueprint/roadmap/')
    if not checked:
        bad.append('blueprint/links/roadmap/: no Lean name in any annotation, so check 1 checked nothing')
    return checked, read, bad


def check_generated_chapter(fix):
    gen = os.path.join('scripts', 'one_proof', 'vault_chapter', 'gen.py')
    if fix:
        subprocess.run([sys.executable, gen, ROOT], cwd=ROOT, check=True)
        return []
    with tempfile.TemporaryDirectory() as scratch:
        for part in ('ZInQKernel/OneProof', 'docs/one-proof', 'blueprint', 'scripts/one_proof/vault_chapter'):
            shutil.copytree(os.path.join(ROOT, part), os.path.join(scratch, part))
        run = subprocess.run([sys.executable, '-I', os.path.join(scratch, gen), scratch], cwd=scratch,
                             capture_output=True, text=True)
        if run.returncode:
            out = (run.stderr or run.stdout).strip().splitlines()
            return [f'{gen} failed: {out[-1] if out else f"exit status {run.returncode}"}']
        bad = []

        def walk(cmp, rel):
            for name in cmp.diff_files + cmp.left_only + cmp.right_only:
                bad.append(f'blueprint/{rel}{name}: differs from what gen.py writes (run with --fix)')
            for name, sub in cmp.subdirs.items():
                walk(sub, f'{rel}{name}/')
        walk(filecmp.dircmp(os.path.join(scratch, 'blueprint'), os.path.join(ROOT, 'blueprint'),
                            ignore=['.DS_Store']), '')
        return bad


def check_leaf_fields():
    paths = [line.split(':', 1)[0] for line in subprocess.run(
        ['git', 'grep', '-l', '-E', '^structure RCLeaves', '--', '*.lean'],
        cwd=ROOT, capture_output=True, text=True).stdout.splitlines()]
    if not paths:
        return ['RC/Wiring/Leaves.lean: no structure RCLeaves found']
    src = ''
    for path in paths:
        with open(os.path.join(ROOT, path), encoding='utf-8') as f:
            src += f.read() + '\n'
    known = {}
    for struct in ('PreLeaves', 'PostLeaves', 'RCLeaves'):
        end = r'(?=^(?:/--|theorem|lemma|def|structure|end\b|namespace|section|noncomputable|abbrev|instance|@\[)|\Z)'
        known[struct] = set()
        for m in re.finditer(rf'^structure {struct}\b.*?where\n(.*?){end}', src, re.S | re.M):
            known[struct] |= set(re.findall(r"^  ([A-Za-z_][\w']*)\s*:", m.group(1), re.M))
        known[struct] |= set(re.findall(rf"^theorem {struct}\.([A-Za-z_][\w']*)", src, re.M))
    bad = []
    for path, text in pages():
        for struct, field in sorted(set(re.findall(r'\b(PreLeaves|PostLeaves|RCLeaves)\.([A-Za-z_]\w*)', text))):
            if field not in known[struct]:
                bad.append(f'{path}: {struct}.{field} is neither a field nor a theorem of {struct}')
    return bad


def main():
    fix = '--fix' in sys.argv[1:]
    checked, read, names = check_lean_names()
    chapter = check_generated_chapter(fix)
    leaves = check_leaf_fields()
    print(f'lean names: {checked} checked from {read} annotations, {len(names)} findings')
    print(f'height-decomposition chapter: {"regenerated" if fix else f"{len(chapter)} files differ"}')
    print(f'leaf-field references: {len(leaves)} unknown')
    for found in (names, chapter, leaves):
        for line in found[:25]:
            print('  ' + line)
        if len(found) > 25:
            print(f'  ... and {len(found) - 25} more')
    return 1 if names or chapter or leaves else 0


if __name__ == '__main__':
    sys.exit(main())
