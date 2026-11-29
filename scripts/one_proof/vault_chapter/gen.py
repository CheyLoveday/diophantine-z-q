"""Generate blueprint/roadmap/height-decomposition/ from docs/one-proof/open-statements.json,
docs/one-proof/kinds.tsv and chapter_text.py.

Usage, from the repository root after each fold: python3 -I scripts/one_proof/vault_chapter/gen.py

Each roadmap page's facts (its Lean name, kind, status, origin and article ID) go in its annotation,
blueprint/links/roadmap/<page>.jsonl, written byte for byte as autoform-bot's `migrate links --write` writes them;
the pages carry no frontmatter. Keeps the article ID of every page it rewrites, read from that annotation; a new page
gets the ID autoform-bot would give it (a hash of its path and content). The top theorem is the one ZInQKernel/OneProof/Main.lean applies; its bundles and their fields are
read from the Lean (and checked against open-statements.json once that is regenerated). Refuses to run when the H fields of
open-statements.json differ from those in chapter_text.py or when the kinds do not add up.
"""
import csv, hashlib, json, os, re, sys
from urllib.parse import quote

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from chapter_text import GROUPS, LEAVES  # noqa: E402

vault = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else '.')
CH = os.path.join(vault, 'blueprint/roadmap/height-decomposition')
SRC = os.path.join(vault, 'blueprint/sources/height-decomposition-locators.md')

# The top theorem is the one Main.lean applies; its binders are the bundles, read with their fields
# from the Lean, so the chapter can be built before open-statements.json is regenerated.
HDIR = os.path.join(vault, 'ZInQKernel/OneProof/H')
main_src = open(os.path.join(vault, 'ZInQKernel/OneProof/Main.lean')).read()
calls = set(re.findall(r'\(HDec\.HSyn\.(sixContactMin_of_open\d+)(?: [a-z]\w*)+\)', main_src))
assert len(calls) == 1, calls
top_name = calls.pop()
TOP_LEAN = 'HDec.HSyn.' + top_name
sources = {n: open(os.path.join(HDIR, n)).read() for n in sorted(os.listdir(HDIR)) if n.endswith('.lean')}
head_pattern = rf'^theorem {top_name}\s+((?:\(\w+ : \w+\)\s*)+):'
heads = [m for t in sources.values() for m in re.finditer(head_pattern, t, re.M)]
assert len(heads) == 1, top_name
BUNDLES = re.findall(r': (\w+)\)', heads[0].group(1))
fields, bundle_of = [], {}
for b in BUNDLES:
    blocks = [t[t.index(f'structure {b} '):].split('\n\n')[0] for t in sources.values() if f'structure {b} ' in t]
    assert len(blocks) == 1, b
    for m in re.finditer(r"^\s+([A-Za-z_][\w']*) : \S", blocks[0], re.M):
        fields.append(m.group(1))
        bundle_of[m.group(1)] = b
lean = {f: f'HDec.HSyn.{bundle_of[f]}.{f}' for f in fields}  # the Prop names have copies under scratch/, which the scanner reads
data = json.load(open(os.path.join(vault, 'docs/one-proof/open-statements.json')))
json_fields = {h['field'] for h in data['hypotheses'] if h['bundle'] in BUNDLES}
if json_fields:
    assert json_fields == set(fields), (sorted(json_fields ^ set(fields)))
else:
    print('note: docs/one-proof/open-statements.json predates these bundles; fields read from the Lean')
kinds = {r['field']: r for r in csv.DictReader(open(os.path.join(vault, 'docs/one-proof/kinds.tsv')), delimiter='\t')}
missing = [f for f in fields if f not in LEAVES]
if missing:
    sys.exit(f'no prose in chapter_text.py for {missing}')
unused = sorted(set(LEAVES) - set(fields))
if unused:
    print(f'note: chapter_text.py has entries for fields no longer in H: {unused}')
kind = {f: kinds[f]['kind'] for f in fields}
count = {k: sum(1 for f in fields if kind[f] == k) for k in ('published', 'consequence', 'composite', 'project glue')}
assert sum(count.values()) == len(fields), count
assert count['project glue'] == sum(1 for f in fields if LEAVES[f]['group'] is None), count
for f in fields:
    if kind[f] != 'published':
        assert kinds[f]['strict'] != 'LEAF', (f, kinds[f]['strict'])
# the strict count is the strictest flagged reading, as in OPEN.md; strict_loose leaves out the strictest-reading flags
strict = sum(1 for f in fields if kinds[f]['strictest'] == 'LEAF')
strict_loose = sum(1 for f in fields if kinds[f]['strict'] == 'LEAF')
pending = [f for f in fields if kind[f] == 'published' and kinds[f]['strictest'] != 'LEAF']
# published rows that a completed review rated glue (kinds.tsv flag 'glue (rated): ...'), not rows awaiting a step
rated_glue = [f for f in pending if kinds[f]['flag'].startswith('glue (rated)')]
assert len({LEAVES[f]['slug'] for f in fields}) == len(fields)
assert len({LEAVES[f]['anchor'] for f in fields}) == len(fields)

ONES = ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten', 'eleven', 'twelve',
        'thirteen', 'fourteen', 'fifteen', 'sixteen', 'seventeen', 'eighteen', 'nineteen']
TENS = ['', '', 'twenty', 'thirty', 'forty', 'fifty', 'sixty', 'seventy', 'eighty', 'ninety']


def w(n):
    """English words for 0 <= n < 100 (the vault spells out counts)."""
    if n < 20:
        return ONES[n]
    assert n < 100, n
    return TENS[n // 10] + ('' if n % 10 == 0 else '-' + ONES[n % 10])


KIND_SENTENCE = {
    'published': 'It is a published statement: the printed theorem, or a direct instance of it that needs no argument.',
    'consequence': 'It is not printed in this form but follows from published theorems; reaching it from the print '
                   'takes further theorems, which are not proved here.',
    'composite': 'No single source prints it.',
    'project glue': "No published statement has this form; it is a step of the project's own argument.",
}

# Statement dependencies inside the chapter (an article whose statement uses another's objects).
DEPS = {
    'gaudronRemondThm14GR1': ['gaudronRemondSec9LowerGR1Weak'],
}


def slugify(heading):
    s = re.sub(r'[^\w\s-]', '', heading).strip().lower()
    return re.sub(r'[\s]+', '-', s)


LINKS = os.path.join(vault, 'blueprint/links')


def annotation_path(path):
    """Where autoform-bot keeps the annotation of the page *path*: blueprint/links/<folder>/<rel>.jsonl."""
    return os.path.join(LINKS, os.path.relpath(path, os.path.join(vault, 'blueprint')))[:-len('.md')] + '.jsonl'


def old_id(path):
    """The page's article ID: from its annotation, or, for a page without one, from its frontmatter (a checkout from
    before the facts moved); None for a new page. An annotation without a readable ID stops the run, since None would
    give the page a new ID."""
    a = annotation_path(path)
    if os.path.exists(a):
        try:
            with open(a, encoding='utf-8') as fh:
                aid = json.loads(fh.readline()).get('id', '')
        except (ValueError, AttributeError) as e:
            sys.exit(f'{os.path.relpath(a, vault)}: not an annotation ({e})')
        if not re.fullmatch(r'af_[0-9a-f]{24}', str(aid)):
            sys.exit(f'{os.path.relpath(a, vault)}: no article ID')
        return aid
    if not os.path.exists(path):
        return None
    m = re.search(r'^article_id: (af_[0-9a-f]{24})$', open(path, encoding='utf-8').read(), re.M)
    return m.group(1) if m else None


def _tokens(line):
    """Split at spaces outside $...$ math, [link text] and the (url) right after it."""
    out, cur, math, br, url, prev = [], '', False, 0, False, ''
    for ch in line:
        if ch == '$' and not url:
            math = not math
        elif not math:
            if ch == '[':
                br += 1
            elif ch == ']':
                br = max(0, br - 1)
            elif ch == '(' and prev == ']' and br == 0:
                url = True
            elif ch == ')' and url:
                url = False
        if ch == ' ' and not math and br == 0 and not url:
            if cur:
                out.append(cur)
            cur = ''
        else:
            cur += ch
        prev = ch
    if cur:
        out.append(cur)
    return out


def wrap(line, width=100):
    lines, cur = [], ''
    for t in _tokens(line):
        if cur and len(cur) + 1 + len(t) > width:
            lines.append(cur)
            cur = t
        else:
            cur = f'{cur} {t}' if cur else t
    if cur:
        lines.append(cur)
    return '\n'.join(lines)


def para(text):
    """Rewrap prose at 100 columns; display-math lines ($$...) stay as they are."""
    out, buf = [], []
    for raw in text.strip().split('\n'):
        ln = raw.strip()
        if ln.startswith('$$') or ln.endswith('$$') or ln.startswith('\\qquad'):
            if buf:
                out.append(wrap(' '.join(buf)))
                buf = []
            out.append(ln)
        else:
            buf.append(ln)
    if buf:
        out.append(wrap(' '.join(buf)))
    return '\n'.join(out)


def path_of(f):
    g = LEAVES[f]['group']
    return os.path.join(CH, g, LEAVES[f]['slug'] + '.md') if g else os.path.join(CH, LEAVES[f]['slug'] + '.md')


def rel(f, frm):
    return os.path.relpath(path_of(f), os.path.dirname(frm))


written = []


ROADMAP = os.path.join(vault, 'blueprint/roadmap')


def new_id(path, text):
    """autoform-bot's _proposed_id (article_identity.py): path ID and the source's SHA-256."""
    rel_path = os.path.relpath(path, ROADMAP)
    path_id = os.path.dirname(rel_path) if os.path.basename(rel_path) == 'README.md' else rel_path[:-3]
    digest = hashlib.sha256(b'autoform-article-id/v1\0')
    digest.update(len(path_id.encode()).to_bytes(8, 'big'))
    digest.update(path_id.encode())
    digest.update(hashlib.sha256(text.encode()).hexdigest().encode('ascii'))
    return f'af_{digest.hexdigest()[:24]}'


def annotate(path, text, facts, aid):
    """Write the page's annotation, its only writer, once its ID is known (*aid*, or a new one from the page's
    bytes), as autoform-bot's annotation_writer.encode and dumps write it (312ea6fc): one record, keys in its order,
    the first Lean name with role states, and the status it reads back as these facts. The generator writes two
    kinds only, so the status rule is spelled out for them."""
    assert facts.get('declaration') in (None, 'def', 'theorem'), facts
    a = annotation_path(path)
    names = list(dict.fromkeys(re.findall(r'(?:«[^»]*(?:»|$)|[^\s,«])+', facts.get('lean', ''))))
    uri = quote(os.path.relpath(path, os.path.dirname(a)).replace(os.sep, '/'))
    rec = {'subject': [{'type': 'generic', 'uri': uri}],
           'object': [{'location': {'declaration': n}, **({} if i else {'role': 'states'})} for i, n in enumerate(names)]}
    if facts.get('statement') == 'formalized':
        rec['status'] = 'formalized' if facts.get('proof') == 'formalized' or facts.get('declaration') == 'def' else 'stated'
    if 'declaration' in facts:
        rec['kind'] = facts['declaration']
    rec['id'] = aid or new_id(path, text)
    if 'origin' in facts:
        rec['extensions'] = {'org.autoform': {'origin': facts['origin']}}
    os.makedirs(os.path.dirname(a), exist_ok=True)
    with open(a, 'wb') as fh:
        fh.write((json.dumps(rec, ensure_ascii=False, allow_nan=False, separators=(', ', ': ')) + '\n').encode('utf-8'))
    written.append(a)


def write(path, text, **facts):
    """Write a page, and for a roadmap page its annotation with *facts*, frontmatter keys to values."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    text = text.rstrip('\n') + '\n'
    if path.startswith(ROADMAP + os.sep):
        aid = old_id(path)  # read before the page is rewritten, for a page whose ID is still in its frontmatter
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(text)
    written.append(path)
    if path.startswith(ROADMAP + os.sep):
        annotate(path, text, facts, aid)


group_fields = {g['dir']: [f for f in fields if LEAVES[f]['group'] == g['dir']] for g in GROUPS}
groups = [g for g in GROUPS if group_fields[g['dir']]]

# ---- leaf articles ----
for f in fields:
    L = LEAVES[f]
    p = path_of(f)
    origin = 'bridged' if kind[f] == 'project glue' else 'cited'
    body = [f"# {L['title']}", '', para(L['statement']), '']
    tail = KIND_SENTENCE[kind[f]]
    if f in rated_glue:
        tail = ("It is a published theorem, but a review rated the form stated here glue rather than the printed "
                "form, so the project's strict count does not count it as published.")
    elif f in pending:
        tail += (" Its reading against the print or its review is not complete, and until both are the project's "
                 "strict count does not count it as published.")
    if L['caveat'].strip():
        tail += ' ' + L['caveat'].strip()
    tail += ' It is a hypothesis, not proved here.'
    body += [para(tail), '']
    body += ['## Depends on', '']
    deps = [d for d in DEPS.get(f, []) if d in fields]
    body += ([f"- [{LEAVES[d]['title']}]({rel(d, p)})" for d in deps] if deps else ['None.']) + ['']
    src_rel = os.path.relpath(SRC, os.path.dirname(p))
    body += ['## Sources', '', f"- [{L['anchor']}]({src_rel}#{slugify(L['anchor'])})"]
    write(p, '\n'.join(body), declaration='def', origin=origin, statement='formalized', lean=lean[f])

# ---- group containers ----
for g in groups:
    p = os.path.join(CH, g['dir'], 'README.md')
    fs = group_fields[g['dir']]
    ks = [kind[f] for f in fs]
    PHRASE = {'published': ('is a published statement', 'are published statements'),
              'consequence': ('is a consequence of published theorems', 'are consequences of published theorems'),
              'composite': ('combines several published theorems', 'combine several published theorems')}
    present = [(k, ks.count(k)) for k in PHRASE if ks.count(k)]
    body = [f"# {g['title']}", '', para(g['intro']), '']
    if len(fs) == 1:
        body += ['It is not proved here.', '']
    elif len(present) == 1:
        body += [para(f"All {w(len(fs))} {PHRASE[present[0][0]][1]}; none is proved here."), '']
    else:
        parts = [f"{w(n)} {PHRASE[k][n > 1]}" for k, n in present]
        body += [para(f"Of these {w(len(fs))} statements, {', '.join(parts[:-1])} and {parts[-1]}; none is proved here."), '']
    body += [f"- [{LEAVES[f]['title']}]({LEAVES[f]['slug']}.md)" for f in fs]
    write(p, '\n'.join(body))

# ---- top theorem ----
glue = [f for f in fields if LEAVES[f]['group'] is None]
assert len(glue) <= 1, glue
strict_sentence = (f"The project's strict convention, which counts a published statement only once its reading "
                   f"against the print and its review are complete and find it in its printed form, counts {w(strict)} of the {w(len(fields))} as "
                   f"published" + (f" ({w(strict_loose)} without the strictest reading of {w(strict_loose - strict)} flagged "
                                   f"statement{'s' if strict_loose - strict != 1 else ''})" if strict_loose != strict else '')
                   + "." if pending else '')


def kinds_list(published, consequence, composite):
    """'twelve are published statements, ...; and seventeen are consequences ...', omitting zero counts."""
    parts = []
    if published:
        parts.append(f"{w(published)} {'is a published statement' if published == 1 else 'are published statements'}, "
                     f"some of them specialized or weakened")
    if consequence:
        parts.append(f"{w(consequence)} {'is a consequence' if consequence == 1 else 'are consequences'} of published "
                     f"theorems, which take further theorems to reach from the print")
    if composite:
        parts.append(f"{w(composite)} {'combines' if composite == 1 else 'combine'} several published theorems")
    return '; '.join(parts[:-1]) + ('; and ' if len(parts) > 1 else '') + parts[-1]
nlit = len(fields) - len(glue)
top = os.path.join(CH, 'minimal-height-from-leaves.md')
glue_links = ', '.join(f"[{LEAVES[f]['title'].lower()}]({LEAVES[f]['slug']}.md)" for f in glue)
group_links = ', '.join(f"[{g['title'][0].lower() + g['title'][1:] if not g['title'].startswith(('Shimura', 'Néron', 'Faltings', 'Galois')) else g['title']}]({g['dir']}/README.md)" for g in groups)
body = [f'# The minimal height hypothesis from {w(len(fields))} statements', '',
        para(f"""
The [minimal height hypothesis](../multiplication/certificate/six-contact-min.md) follows from the {w(len(fields))} statements
of this chapter taken together: {w(nlit) + ' statements' if glue else 'theorems'} from the literature, grouped by
the theory they come from ({group_links}){f", and one step of the project's own argument, {glue_links}" if glue else ''}.
Of the {w(nlit)} statements from the literature, {kinds_list(count['published'], count['consequence'], count['composite'])}.
{strict_sentence} None of the {w(len(fields))} is proved here.
"""), '',
        para(f"""
The proof follows the manuscript's proof of its Theorem 4.1 at the one instance the main theorem uses,
which the project has split into named steps, each proved from these statements and the steps before
it. Among them are the existence of an unramified vertical prime above each prime $p>324$ in the Hecke
cover, {'from the local inertia statement and the moduli description of the Shimura curves' if glue else "along the steps of the project's Lemma NV"}; the
inequalities between heights, from the analytic uniformization, the existence of Néron models, the bounds
of the section on heights and the results on semistable reduction and Néron models;
the Galois representation of a newform as a subrepresentation of the Tate module of $J_1(N)$, with its
semisimplicity and its conductor; and the last stretch, from the level bound, the theta point and the
height inequalities to the minimal height hypothesis.
"""), '',
        '## Depends on', '', '- [The minimal height hypothesis](../multiplication/certificate/six-contact-min.md)', '',
        '## Proof depends on', '']
body += [f"- [{LEAVES[f]['title']}]({rel(f, top)})" for f in fields]
body += ['', '## Sources', '', f"- [The decomposition](../../sources/height-decomposition-locators.md#the-decomposition)"]
write(top, '\n'.join(body), declaration='theorem', origin='bridged', statement='formalized', proof='formalized',
      lean=TOP_LEAN)

# ---- chapter container ----
readme = os.path.join(CH, 'README.md')
body = ['# The minimal height hypothesis from the literature', '',
        para(f"""
This chapter proves the [minimal height hypothesis](../multiplication/certificate/six-contact-min.md) from {w(len(fields))}
statements: {f'{w(nlit)} ' if glue else ''}theorems from the literature, some of them specialized, weakened or
combined{", and one step of the project's own argument" if glue else ''}. The manuscript's route to the hypothesis uses
twenty-three research-level theorems, thirty-five textbook theorems and twenty glue steps; the project
has split these into smaller statements, proved many of them, and replaced others by published
statements from which it derives them. What remains is listed here, grouped by the theory each statement
comes from; the groups follow the project's own classification, and their boundaries are a matter of
convenience.
"""), '',
        para(f"""
Of the {w(nlit)} statements from the literature, {w(count['published'])} are published statements: the
printed theorem, or a direct instance of it that needs no argument. {w(count['consequence']).capitalize()}
are consequences of published theorems, which take further theorems to reach from the print{f", and {w(count['composite'])} combine several published theorems" if count['composite'] else ''}.{f' The remaining statement, {glue_links}, has no published form.' if glue else ''} {strict_sentence} None of the {w(len(fields))} is proved here, and every step from
them to the minimal height hypothesis is.
"""), '',
        '## The theorem', '',
        f'- [The minimal height hypothesis from {w(len(fields))} statements](minimal-height-from-leaves.md)', '']
if glue:
    body += ["## The project's step", ''] + [f"- [{LEAVES[f]['title']}]({LEAVES[f]['slug']}.md)" for f in glue] + ['']
body += ['## The statements from the literature', '']
body += [f"- [{g['title']}]({g['dir']}/README.md)" for g in groups]
write(readme, '\n'.join(body))

# ---- sources page ----
body = ['# Locators for the decomposition of the minimal height hypothesis', '',
        para("""
The decomposition follows the project-authored note `docs/research/h-decomposition.md` and the fold notes
under `docs/research/` that changed it (section 3 of `docs/research/leaf-fold9.md` groups the statements
by the theory they come from), and the list `docs/one-proof/OPEN.md`, generated from the build, which
gives each statement's source, its kind and who is working on it. These are notes written for this
project, not published sources. The locators below are those of `docs/one-proof/OPEN.md`. An audit of
the citations against the primary sources by AI agents with web access (`docs/research/locators.md`)
read some of them, as marked; the others are unverified.
"""), '', '## The decomposition', '',
        para(f"""
The minimal height hypothesis is proved from the {w(len(fields))} statements of the chapter in the
project's assembly of the proof of the manuscript's Theorem 4.1; the trust assessment of that proof is
the project-authored note `docs/research/h-trust.md`.
"""), '']
for f in fields:
    L = LEAVES[f]
    body += [f"## {L['anchor']}", '', para(L['src']), '']
write(SRC, '\n'.join(body))

# ---- the coverage row ----
cov = os.path.join(vault, 'blueprint/coverage/README.md')
kinds_text = (f"{w(count['published'])} published statements, {w(count['consequence'])} consequences of published "
              f"theorems" + (f" and {w(count['composite'])} that combine several published theorems"
                             if count['composite'] else ''))
row = ('| Section 4 replaced: the minimal height hypothesis from statements of the literature (project notes '
       'h-decomposition, leaf-fold9 §3; docs/one-proof/OPEN.md) | `DECOMPOSED` | The [height-decomposition chapter]'
       '(../roadmap/height-decomposition/README.md) proves [the minimal height hypothesis from '
       f'{w(len(fields))} statements](../roadmap/height-decomposition/minimal-height-from-leaves.md): '
       + (f"{w(nlit)} from the literature ({kinds_text}), grouped by the theory they come from, and "
          f"[one step of the project's own argument](../roadmap/height-decomposition/{LEAVES[glue[0]]['slug']}.md)"
          if glue else f"all from the literature ({kinds_text}), grouped by the theory they come from")
       + f'. None of the {w(len(fields))} is proved here. |')
lines = open(cov).read().split('\n')
hits = [i for i, ln in enumerate(lines) if ln.startswith('| Section 4 replaced: the minimal height hypothesis')]
if hits:
    lines[hits[0]] = row
else:
    lines.insert(next(i for i, ln in enumerate(lines) if ln.startswith('| Section 4, last step:')), row)
open(cov, 'w').write('\n'.join(lines))

# ---- articles of statements gone since the last run, and their annotations ----
removed = []
for folder, suffix in ((CH, '.md'), (os.path.dirname(annotation_path(os.path.join(CH, 'README.md'))), '.jsonl')):
    for dirpath, _, files in os.walk(folder, topdown=False):
        for name in files:
            path = os.path.join(dirpath, name)
            if name.endswith(suffix) and path not in written:
                os.remove(path)
                removed.append(os.path.relpath(path, vault))
        if not os.listdir(dirpath):
            os.rmdir(dirpath)
print(f'{len(written)} files; kinds {count}; removed {removed}')
