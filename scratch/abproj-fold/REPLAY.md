# abproj-fold replay

Base: fork main 00eb8e6b (the fold was first made on b4e9d89c and replayed on 17a5b91e and 00eb8e6b; the base outputs
kept here are from the first run, and `Main`'s import closure is the same at all of these commits). Run from the
repository root with Lean v4.35.0 (`lean-toolchain`).

1. Base world and base dumps (before the generator):

       lake build ZInQKernel.OneProof.Main ZInQKernel.OneProof.Discharges
       lake env lean scratch/one-proof/DumpCompact.lean > base-DumpCompact.log      # writes scratch/one-proof/compact_hashes.txt
       cp scratch/one-proof/compact_hashes.txt scratch/one-proof/hashes_before.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > base-DischargesTest.txt
       lake env lean scripts/one_proof/OpenStatements.lean > base-OpenStatements.log   # 38

2. The fold (named inputs only; every substitution asserted):

       python3 scratch/abproj-fold/gen_abproj_fold.py . <empty-scratch-dir>            # dry run: writes only to the scratch dir
       python3 scratch/abproj-fold/gen_abproj_fold.py . <another-empty-dir> --apply    # writes the two modules, Main.lean, kinds.tsv
       python3 scratch/abproj-fold/records_abproj_fold.py . leaf-fold-abproj-1202 54   # the third argument: the "Audits and reviews" count at the base

3. Build and checks:

       lake build ZInQKernel.OneProof.Main ZInQKernel.OneProof.Discharges
       lake env lean scratch/one-proof/DumpCompact.lean > after-DumpCompact.log       # frozenTarget's type and axioms
       cp scratch/one-proof/compact_hashes.txt scratch/one-proof/hashes_after.txt
       python3 scratch/one-proof/cmp_hashes.py > cmp_hashes.txt
       lake env lean scratch/abproj-fold/FoldCheck.lean > after-FoldCheck.log
       lake env lean scratch/abproj-fold/VendorUse.lean > vendor-use.log
       lake env lean scratch/contrib-kit/DischargesTest.lean > after-DischargesTest.txt
       cp after-DischargesTest.txt scratch/contrib-kit/DischargesTest-output.txt
       lake env lean scripts/one_proof/OpenStatements.lean > after-OpenStatements.log  # 36
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py --check

4. The `#discharges` comparison: `DischargesTest-normalized.diff` is the unified diff of `base-DischargesTest.txt`, with
   the bundle label `OpenResearchLeaves89` read as `OpenResearchLeaves90`, against `after-DischargesTest.txt`
   (Python `difflib.unified_diff`, zero context lines). `cmp_hashes-detail.txt` lists the changed, removed and new
   constants of the same two hash dumps. `cmp_hashes.py` reads the fixed paths `scratch/one-proof/hashes_before.txt`
   and `hashes_after.txt`, which are tracked files from an earlier fold: restore them from the base commit after the
   comparison. The two dumps of this fold (25,613 and 25,739 lines) are kept with the fold's hand-off, not committed.

Outputs kept here: `base-DischargesTest.txt`, `after-DischargesTest.txt`, `DischargesTest-normalized.diff`,
`cmp_hashes.txt`, `cmp_hashes-detail.txt`, `after-FoldCheck.log`, `vendor-use.log`, `base-DumpCompact.log`,
`after-DumpCompact.log`, `base-OpenStatements.log`, `after-OpenStatements.log`, `render_open.log`,
`render_open-check.log`.
