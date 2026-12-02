# routec-fold replay

Base: fork main 524abe83. The base dumps were taken at cd4c3b02, whose tree differs from 524abe83 only in `STATUS.md`
and `docs/` (root tree entries compared with `git cat-file`; `ZInQKernel`, `scratch`, `scripts`, `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain` are the same objects). Run from the repository root with Lean v4.35.0.

1. Base world and base dumps (before the generator):

       lake build ZInQKernel.OneProof.Main ZInQKernel.OneProof.Discharges
       lake env lean scratch/one-proof/DumpCompact.lean > base-DumpCompact.log      # writes scratch/one-proof/compact_hashes.txt
       cp scratch/one-proof/compact_hashes.txt scratch/one-proof/hashes_before.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > base-DischargesTest.txt
       lake env lean scripts/one_proof/OpenStatements.lean > base-OpenStatements.log   # 36

2. The fold (named inputs only; every substitution asserted). `ZInQKernel/Contrib/OneProof/HRankV1/RouteC/Fold.lean`
   is a new add-only file (copied blocks, see its `-- copied from` lines); the generator edits only
   `ZInQKernel/OneProof/Main.lean`; the records script (the records lane's list 18) edits the ledgers:

       python3 scratch/routec-fold/gen_routec_fold.py . <empty-scratch-dir>            # dry run: writes only to the scratch dir
       python3 scratch/routec-fold/gen_routec_fold.py . <another-empty-dir> --apply    # writes Main.lean
       python3 scratch/routec-fold/records_routec_fold.py . 430

3. Build and checks:

       lake build ZInQKernel.OneProof.Main ZInQKernel.OneProof.Discharges
       lake env lean scratch/one-proof/DumpCompact.lean > after-DumpCompact.log       # frozenTarget's type and axioms
       cp scratch/one-proof/compact_hashes.txt scratch/one-proof/hashes_after.txt
       python3 scratch/one-proof/cmp_hashes.py > cmp_hashes.txt
       lake env lean scratch/routec-fold/FoldCheck.lean > after-FoldCheck.log
       lake env lean scratch/routec-fold/HeldCheck.lean > held-check.log
       lake env lean scratch/contrib-kit/DischargesTest.lean > after-DischargesTest.txt
       cp after-DischargesTest.txt scratch/contrib-kit/DischargesTest-output.txt
       lake env lean scripts/one_proof/OpenStatements.lean > after-OpenStatements.log  # 36
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py --check
       python3 scripts/guard/check_pr.py rows --base <base> --removes "bcdtThmAPrinted" --adds "es24" > check_pr-rows.log

4. The `#discharges` comparison: `DischargesTest-normalized.diff` is the unified diff (Python `difflib.unified_diff`,
   zero context lines) of `base-DischargesTest.txt` against `after-DischargesTest.txt`. `cmp_hashes.py` reads the
   fixed paths `scratch/one-proof/hashes_before.txt` and `hashes_after.txt`, which are tracked files from an earlier
   fold: restore them from the base commit after the comparison. The two dumps of this fold are kept with the fold's
   hand-off, not committed.
