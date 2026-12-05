# zero-preserving fold replay

Base: fork main b994cec6 (the world was built at 66d9b333; b994cec6 changes no Lean file in `Main`'s import closure:
the blob ids of all 11,907 `ZInQKernel` modules of the closure agree, and of the fold's named inputs only
`docs/research/README.md` differs). Run from the repository root with Lean v4.35.0 (`lean-toolchain`). The vendored
files (`ZInQKernel/Contrib/ProperPushforward/Vendor/AnthropicFLT/`, from `gen_pushforward_vendor.py`), the two proof
modules (`ZInQKernel/Contrib/OneProof/ZeroPreservingLN/`) and the files of `scratch/milne-zeropres/` are added first;
`Main` does not import them at the base.

1. Base world and base outputs (before the generator):

       lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges
       lake build +ZInQKernel.Contrib.OneProof.ZeroPreservingLN.Pushforward
       lake env lean scratch/milne-zeropres/ProofCheck.lean > scratch/milne-zeropres/ProofCheck-output.txt
       lake env lean scratch/one-proof/DumpCompact.lean > base-DumpCompact.txt      # writes scratch/one-proof/compact_hashes.txt
       mv scratch/one-proof/compact_hashes.txt <keep>/scratch/one-proof/hashes_before.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > base-DischargesTest.txt   # = the committed output
       lake env lean scripts/one_proof/OpenStatements.lean > base-OpenStatements.txt    # 28; open-statements.json = committed
       lake env lean scratch/milne-zeropres/FoldCensus.lean                            # writes scratch/milne-zeropres/census.txt
       lake env lean scratch/milne-zeropres/BaseWalk.lean                              # writes scratch/milne-zeropres/base-walk.txt

2. The fold (named inputs only; every substitution asserted):

       python3 scratch/milne-zeropres/gen_zeropres_fold.py . <empty-scratch-dir>            # dry run
       python3 scratch/milne-zeropres/gen_zeropres_fold.py . <another-empty-dir> --apply    # TailZ122.lean, Main.lean, kinds.tsv
       python3 scratch/milne-zeropres/records_zeropres_fold.py . leaf-fold-zeropres-1204 59 # the "Audits and reviews" count at the base

3. Build and checks:

       lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges
       lake env lean -DwarningAsError=true -DautoImplicit=false ZInQKernel/OneProof/H/TailZ122.lean   # prints only the axioms line
       lake env lean scratch/one-proof/DumpCompact.lean > after-DumpCompact.txt
       mv scratch/one-proof/compact_hashes.txt <keep>/scratch/one-proof/hashes_after.txt
       (cd <keep> && python3 <repo>/scratch/one-proof/cmp_hashes.py) > scratch/milne-zeropres/cmp_hashes.txt
       lake env lean scratch/milne-zeropres/FoldCheck.lean > scratch/milne-zeropres/FoldCheck-output.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > scratch/contrib-kit/DischargesTest-output.txt
       lake env lean scripts/one_proof/OpenStatements.lean > after-OpenStatements.txt   # 27
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py > render_open.txt
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py --check > render_open-check.txt

4. The `#discharges` comparison: `DischargesTest-normalized.diff` is the unified diff of `base-DischargesTest.txt`, with
   the bundle label `OpenResearchLeaves92` read as `OpenResearchLeaves93`, against the after output (Python
   `difflib.unified_diff`, zero context lines).

Outputs kept here: `ProofCheck-output.txt`, `census.txt`, `BaseWalk-output.txt`, `FoldCheck-output.txt`,
`cmp_hashes.txt`, `DischargesTest-normalized.diff`, `base-DischargesTest.txt`, `base-OpenStatements.txt`,
`after-OpenStatements.txt`, `base-DumpCompact.txt`, `after-DumpCompact.txt`, `render_open.txt`, `render_open-check.txt`.
`base-walk.txt` (one line per constant of the base closure) and the two hash dumps are kept with the fold's hand-off,
not committed.
