# imq-fold replay

Base: fork main f6021f51 (edition 3; edition 2 was made on 9b5a8605) with the Tau Ceti PR (+42 modules) and the vendor PR
(`ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/`) applied. Run from the repository root with Lean v4.35.0
(`lean-toolchain`).

1. Base world and base dumps (before the generator):

       lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges
       lake env lean scratch/one-proof/DumpCompact.lean > base-DumpCompact.log      # writes scratch/one-proof/compact_hashes.txt
       cp scratch/one-proof/compact_hashes.txt <keep>/hashes_before.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > base-DischargesTest.txt
       lake env lean scripts/one_proof/OpenStatements.lean > base-OpenStatements.log   # 32
       lake env lean scratch/imq-fold/FoldCensus.lean                                  # writes scratch/imq-fold/census.txt

2. The fold (named inputs only; every substitution asserted):

       python3 scratch/imq-fold/gen_imq_fold.py . <empty-scratch-dir>            # dry run: writes only to the scratch dir
       python3 scratch/imq-fold/gen_imq_fold.py . <another-empty-dir> --apply    # writes TailZ120.lean, Main.lean, kinds.tsv, claims.tsv
       python3 scratch/imq-fold/records_imq_fold.py . leaf-fold-imq-1203 57      # the third argument: the "Audits and reviews" count at the base

3. Build and checks:

       lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges
       lake env lean scratch/one-proof/DumpCompact.lean > after-DumpCompact.log       # frozenTarget's type and axioms
       cp scratch/one-proof/compact_hashes.txt <keep>/hashes_after.txt
       cp <keep>/hashes_before.txt <keep>/hashes_after.txt scratch/one-proof/      # the fixed paths cmp_hashes.py reads
       python3 scratch/one-proof/cmp_hashes.py > cmp_hashes.txt
       git cat-file -p HEAD:scratch/one-proof/hashes_before.txt > scratch/one-proof/hashes_before.txt   # restore both
       git cat-file -p HEAD:scratch/one-proof/hashes_after.txt > scratch/one-proof/hashes_after.txt
       lake env lean scratch/imq-fold/FoldCheck.lean > after-FoldCheck.log
       lake env lean scratch/imq-classnumber/HeldCheck.lean > HeldCheck-output.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > after-DischargesTest.txt
       cp after-DischargesTest.txt scratch/contrib-kit/DischargesTest-output.txt
       lake env lean scripts/one_proof/OpenStatements.lean > after-OpenStatements.log  # 31
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py --check

4. The `#discharges` comparison: `DischargesTest-normalized.diff` is the unified diff of `base-DischargesTest.txt`, with
   the bundle label `OpenResearchLeaves90` read as `OpenResearchLeaves91`, against `after-DischargesTest.txt` (Python
   `difflib.unified_diff`, zero context lines). `cmp_hashes-detail.txt` lists the changed, removed and new constants of
   the same two hash dumps. `compact_hashes.txt` and the two dumps are kept with the fold's hand-off, not committed.

Outputs kept here: `base-DischargesTest.txt`, `after-DischargesTest.txt`, `DischargesTest-normalized.diff`,
`cmp_hashes.txt`, `cmp_hashes-detail.txt`, `after-FoldCheck.log`, `base-DumpCompact.log`, `after-DumpCompact.log`,
`base-OpenStatements.log`, `after-OpenStatements.log`, `render_open.log`, `render_open-check.log`, `census.txt`.

## Rerun on f6021f51 (edition 3)

The fold was first made on 9b5a8605 (edition 2) and rerun unchanged on f6021f51, 14 commits later.

- **What f6021f51 changed in the fold's inputs.** Of the named inputs, f6021f51 changes `docs/one-proof/kinds.tsv`,
  `docs/one-proof/claims.tsv`, `STATUS.md` and `docs/research/README.md`. Every change is in a row or passage the
  fold does not touch:
  - kinds: the text of the `hRC` row;
  - claims: the `afConradThm514` status, and a new `atkinLiTwistNewform` row;
  - STATUS: the Appendix E paragraph;
  - research README: the `appe-one-level-ratings` and `hrc-one-level-ratings` entries.
  
  `OPEN.md` changes with kinds and claims. `Main.lean`, `TailZ119.lean`, `open-statements.json`, the committed
  `DischargesTest-output.txt` and the tools (`DumpCompact.lean`, `cmp_hashes.py`, `render_open.py`,
  `OpenStatements.lean`) are unchanged. The Lean files that f6021f51 adds are outside `ZInQKernel.OneProof.Main`'s
  closure: after restoring the base `Main.lean`, the build rebuilt only `Main`.
- **Adaptations: none.** Both scripts ran unmodified and every assertion held. The "Audits and reviews" count at the
  base is still 57. Upstream's new text is kept as it is.
- **Identity with edition 2:**
  - the base hash dump, the base `#discharges`, the base `DumpCompact.lean` output, the base `open-statements.json`
    and `census.txt` are byte-identical to edition 2's;
  - so are the generated `TailZ120.lean` and `Main.lean`, the after hash dump and every after-check output;
  - `kinds.tsv` and `claims.tsv` each lose exactly the field's row from f6021f51's file.
