# milne-fold replay

Base: fork main 68768547 (the fold was first made on 1cb22c44, after the imq fold, and replayed on 1a4f2f51, 1591f22a,
f1f1d001 and 68768547; `Main`'s import closure is the same at all five; the base outputs kept here are from the first run,
except `census.txt`, rerun at the base on 68768547 with the walker of edition 4). Run from the repository
root with Lean v4.35.0 (`lean-toolchain`). The two
proof modules `ZInQKernel/Contrib/OneProof/MilneRem84.lean` and `ZInQKernel/Contrib/OneProof/MilneProp207.lean` and the
files of `scratch/milne-fold/` are added first; `Main` does not import them at the base.

1. Base world and base dumps (before the generator):

       lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges
       lake build +ZInQKernel.Contrib.OneProof.MilneRem84 +ZInQKernel.Contrib.OneProof.MilneProp207
       lake env lean scratch/milne-fold/HeldCheck.lean > scratch/milne-fold/HeldCheck-output.txt
       lake env lean scratch/one-proof/DumpCompact.lean > base-DumpCompact.txt      # writes scratch/one-proof/compact_hashes.txt
       cp scratch/one-proof/compact_hashes.txt <keep>/hashes_before.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > base-DischargesTest.txt
       lake env lean scripts/one_proof/OpenStatements.lean > base-OpenStatements.txt   # 31
       lake env lean scratch/milne-fold/FoldCensus.lean                                # writes scratch/milne-fold/census.txt

2. The fold (named inputs only; every substitution asserted):

       python3 scratch/milne-fold/gen_milne_fold.py . <empty-scratch-dir>            # dry run: writes only to the scratch dir
       python3 scratch/milne-fold/gen_milne_fold.py . <another-empty-dir> --apply    # writes TailZ121.lean, Main.lean, kinds.tsv
       python3 scratch/milne-fold/records_milne_fold.py . leaf-fold-milne-1203 58    # the third argument: the "Audits and reviews" count at the base

3. Build and checks:

       lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges
       lake env lean scratch/one-proof/DumpCompact.lean > after-DumpCompact.txt       # frozenTarget's type and axioms
       cp scratch/one-proof/compact_hashes.txt <keep>/hashes_after.txt
       cp <keep>/hashes_before.txt <keep>/hashes_after.txt scratch/one-proof/      # the fixed paths cmp_hashes.py reads
       python3 scratch/one-proof/cmp_hashes.py > cmp_hashes.txt
       git cat-file -p HEAD:scratch/one-proof/hashes_before.txt > scratch/one-proof/hashes_before.txt   # restore both
       git cat-file -p HEAD:scratch/one-proof/hashes_after.txt > scratch/one-proof/hashes_after.txt
       lake env lean scratch/milne-fold/FoldCheck.lean > after-FoldCheck.txt
       lake env lean scratch/milne-fold/HeldCheck.lean > after-HeldCheck.txt          # identical to HeldCheck-output.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > after-DischargesTest.txt
       cp after-DischargesTest.txt scratch/contrib-kit/DischargesTest-output.txt
       lake env lean scripts/one_proof/OpenStatements.lean > after-OpenStatements.txt  # 28
       lake env lean scratch/milne-fold/PrintRowCheck.lean > scratch/milne-fold/PrintRowCheck-output.txt
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py > render_open.txt
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py --check > render_open-check.txt

4. The `#discharges` comparison: `DischargesTest-normalized.diff` is the unified diff of `base-DischargesTest.txt`, with
   the bundle label `OpenResearchLeaves91` read as `OpenResearchLeaves92`, against `after-DischargesTest.txt` (Python
   `difflib.unified_diff`, zero context lines). `cmp_hashes-detail.txt` lists the changed, removed and new constants of
   the same two hash dumps. `compact_hashes.txt` and the two dumps are kept with the fold's hand-off, not committed.

Outputs kept here: `HeldCheck-output.txt`, `PrintRowCheck-output.txt`, `census.txt`, `base-DischargesTest.txt`,
`after-DischargesTest.txt`, `DischargesTest-normalized.diff`, `cmp_hashes.txt`, `cmp_hashes-detail.txt`,
`after-FoldCheck.txt`, `base-DumpCompact.txt`, `after-DumpCompact.txt`, `base-OpenStatements.txt`,
`after-OpenStatements.txt`, `render_open.txt`, `render_open-check.txt`. Until edition 3 of the hand-off, seven of them
were named `*.log`, which `.gitignore` ignores; they were renamed to `.txt` with the same content.

## Rerun on 1a4f2f51

The fold was first made on 1cb22c44 and rerun unchanged on 1a4f2f51.

- **What 1a4f2f51 changed in the fold's inputs.** Of the named inputs, 1a4f2f51 changes `docs/one-proof/kinds.tsv` (the
  text of the `hRC` row) and `docs/research/README.md` (the `hrc-one-level-ratings` entry), both outside the rows and
  passages the fold touches; `OPEN.md` changes with kinds. `Main.lean`, `TailZ120.lean`, `claims.tsv`, `STATUS.md`,
  `README.md`, the reviews and credits tables, `open-statements.json`, the committed `DischargesTest-output.txt` and the
  tools are unchanged. The Lean files that 1a4f2f51 adds are outside `ZInQKernel.OneProof.Main`'s closure.
- **Adaptations: none.** Both scripts ran unmodified and every assertion held; the "Audits and reviews" count at the base
  is still 58. The twelve modified files were restored to the old base before the checkout, and the generated
  `TailZ121.lean` was moved aside, as the generator requires.
- **Identity with the first run:** the build reused every module; `TailZ121.lean`, `Main.lean`, the after hash dump and
  the after FoldCheck, `#discharges` and `OpenStatements` outputs are byte-identical; `render_open.py --check` reports
  "ok: 28 open hypotheses, all classified; 4 generated files up to date". `kinds.tsv` loses exactly the three rows from
  1a4f2f51's file, and `OPEN.md` differs from the first run only in the `hRC` row and the render stamp.

## Rerun on 1591f22a

Rerun unchanged on 1591f22a in the same way. Of the named inputs, 1591f22a changes `kinds.tsv` (the text of the `hRC`
row) and `docs/research/README.md` (the `appe-one-level-ratings` and `hrc-one-level-ratings` entries); the Lean files
it adds (`Ms78Final/FitN6EREFR.lean`) are outside `Main`'s closure, and no Lean file in it changes. Every assertion held,
the build reused every module, and `TailZ121.lean`, `Main.lean`, `open-statements.json` and the after `#discharges`
and `OpenStatements` outputs are byte-identical; `render_open.py --check` reports "ok: 28 open hypotheses, all
classified; 4 generated files up to date". `OPEN.md`, `kinds.tsv` and the research README differ from the 1a4f2f51 run
only in the upstream text (and the render stamp).

## Reruns on f1f1d001 and 68768547 (edition 4)

- **Source changes since the first run:** the two proof modules no longer carry `set_option autoImplicit false` (the
  project's rule against `set_option`); they compile, and compile with `-DwarningAsError=true` with no output, without
  it, and the elaborated constants are unchanged (the after hash dump, which covers the `ZInQKernel.OneProof` modules,
  and the after `HeldCheck`, `#discharges` and `OpenStatements` outputs are byte-identical). The seven `*.log` outputs
  are renamed to `.txt`. `PrintRowCheck.lean` is added (kit rule 10).
- **What f1f1d001 changed in the fold's inputs** (against 1591f22a): `kinds.tsv` (the text of the `hRC` row) and
  `docs/research/README.md` (the `appe-one-level-ratings` entry); the Lean files it adds (under
  `ZInQKernel/Contrib/OneProof/Ms78Final/`, `Ms7E1/`, `Ms7Mx/` and `RC/Even/`) are outside `Main`'s closure, and no
  Lean file in it changes. `OPEN.md`, `Main.lean` and the tools are unchanged.
- **Adaptations: none.** The twelve modified files were restored, `TailZ121.lean` moved aside, f1f1d001 checked out,
  and both scripts ran unmodified; every assertion held, and the "Audits and reviews" count is still 58.
- **Identity:** `TailZ121.lean`, `Main.lean`, `open-statements.json`, the after hash dump and the after FoldCheck,
  `HeldCheck`, `#discharges` and `OpenStatements` outputs are byte-identical to the earlier runs;
  `render_open.py --check` reports "ok: 28 open hypotheses, all classified; 4 generated files up to date"; `OPEN.md` is
  byte-identical to the 1591f22a run.
- **Walkers.** `FoldCheck.lean` and `FoldCensus.lean` now stop at held constants (module-based test, as in
  `HeldCheck.lean`) before any `find?`, type or value of one, and the census skips held constants in its loops;
  `FoldCheck` reads the axioms with `collectAxioms`. `after-FoldCheck.txt` now reports the held-stopping closure
  (338,877 constants, 792 held stops) and `frozenTarget`'s axioms. `HeldCheck.lean` already stopped before the
  lookup; a comment marks it, and its output is byte-identical.
- **68768547** (after #508 and #509; against f1f1d001): `docs/research/hrc-one-level-ratings.md` (not read by the fold),
  the `hRC` row's flag in `kinds.tsv`, `OPEN.md` (regenerated) and the `hrc-one-level-ratings` entry of
  `docs/research/README.md`; no Lean file. The twelve modified files were restored, `TailZ121.lean` moved aside and
  68768547 checked out; at the base, `Main` and `Discharges` were rebuilt and `FoldCensus.lean` rerun (`census.txt`
  differs from the first run only in its first line, the closure line). Then both scripts ran unmodified and every
  assertion held (the "Audits and reviews" count is still 58); after the build, `TailZ121.lean`, `Main.lean`,
  `open-statements.json` and the `#discharges` and OpenStatements outputs are byte-identical to the earlier runs, and
  `render_open.py --check` reports "ok: 28 open hypotheses, all classified; 4 generated files up to date". `OPEN.md`,
  `kinds.tsv` and the research README differ from the f1f1d001 run only in the upstream text and the render stamp.
