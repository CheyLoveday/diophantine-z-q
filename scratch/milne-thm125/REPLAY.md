# Thm125 fold replay

Base: fork main dee29f9a (the world was built at 0f52317a; the fold was applied at 1d9d17f0 and replayed at dee29f9a;
neither changes a Lean file in `Main`'s import closure: the blob ids of all `ZInQKernel` modules of the after-fold
closure agree at the three commits, apart from the 64 modules this work adds, and of the fold's named inputs only
`docs/one-proof/kinds.tsv` (the `hRC` row), `docs/research/README.md` and the generated `docs/one-proof/OPEN.md` differ).
Run from the repository root with Lean v4.35.0 (`lean-toolchain`). The vendored
files (`ZInQKernel/Contrib/TorsionDensity/Vendor/AnthropicFLT/`, from `gen_torsion_density_vendor.py`), the two proof
modules (`ZInQKernel/Contrib/TorsionDensity/Bridges.lean`, `MilneThm125.lean`) and the files of
`scratch/milne-thm125/` are added first; `Main` does not import them at the base.

0. Vendor (named upstream files only; round trip), with the instance census of the 26 overlapping renamed copies first
   and the port check of the attribute entries:

       lake env lean scratch/milne-thm125/Census26.lean > scratch/milne-thm125/census26.txt   # before vendoring
       python3 scratch/milne-thm125/gen_torsion_density_vendor.py <aflt checkout at 6e837e75> . --check
       lake env lean --run scratch/milne-thm125/AttrCheck.lean <one vendored file>            # per file with removed entries
       lake env lean scratch/milne-thm125/InstanceCensus.lean > scratch/milne-thm125/InstanceCensus-output.txt

1. Base world and base outputs (before the generator):

       lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges
       lake build +ZInQKernel.Contrib.TorsionDensity.MilneThm125
       lake env lean scratch/milne-thm125/ProofCheck.lean > scratch/milne-thm125/ProofCheck-output.txt
       lake env lean scratch/one-proof/DumpCompact.lean > base-DumpCompact.txt      # writes scratch/one-proof/compact_hashes.txt
       mv scratch/one-proof/compact_hashes.txt <keep>/scratch/one-proof/hashes_before.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > base-DischargesTest.txt   # = the committed output
       lake env lean scripts/one_proof/OpenStatements.lean > base-OpenStatements.txt    # 27; open-statements.json = committed
       lake env lean scratch/milne-thm125/FoldCensus.lean                             # writes scratch/milne-thm125/census.txt
       lake env lean scratch/milne-thm125/BaseWalk.lean                               # writes scratch/milne-thm125/base-walk.txt

2. The fold (named inputs only; every substitution asserted):

       python3 scratch/milne-thm125/gen_thm125_fold.py . <empty-scratch-dir>             # dry run
       python3 scratch/milne-thm125/gen_thm125_fold.py . <another-empty-dir> --apply     # TailZ123.lean, Main.lean, kinds.tsv
       python3 scratch/milne-thm125/records_thm125_fold.py . leaf-fold-thm125-1205 60    # the "Audits and reviews" count at the base

3. Build and checks:

       lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges
       lake env lean -DwarningAsError=true -DautoImplicit=false ZInQKernel/OneProof/H/TailZ123.lean   # prints only the axioms line
       lake env lean scratch/one-proof/DumpCompact.lean > after-DumpCompact.txt
       mv scratch/one-proof/compact_hashes.txt <keep>/scratch/one-proof/hashes_after.txt
       (cd <keep> && python3 <repo>/scratch/one-proof/cmp_hashes.py) > scratch/milne-thm125/cmp_hashes.txt
       lake env lean scratch/milne-thm125/FoldCheck.lean > scratch/milne-thm125/FoldCheck-output.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > scratch/contrib-kit/DischargesTest-output.txt
       lake env lean scripts/one_proof/OpenStatements.lean > after-OpenStatements.txt   # 26
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py > render_open.txt
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py --check > render_open-check.txt
       lake env lean scratch/milne-thm125/GlueHeldMain.lean > scratch/milne-thm125/GlueHeldMain-output.txt   # glue held reach in Main's environment
       lake env lean scratch/milne-thm125/VendorHeld.lean > scratch/milne-thm125/VendorHeld-output.txt       # vendored files' held reach, same
       lake env lean scratch/milne-thm125/ModAttr.lean > scratch/milne-thm125/ModAttr-output.txt             # attribution of shared names, glue-first order

4. The `#discharges` comparison: `DischargesTest-normalized.diff` is the unified diff of `base-DischargesTest.txt`, with
   the bundle label `OpenResearchLeaves93` read as `OpenResearchLeaves94`, against the after output (Python
   `difflib.unified_diff`, zero context lines).

The walkers (`ProofCheck.lean`, `BaseWalk.lean`, `FoldCensus.lean`, `FoldCheck.lean`, `CheckpointCheck.lean`) follow walk
rule 24: types and values, inductives to their constructors, `all` and recursor, constructors to their inductive,
recursors to `all`; each stops at a held constant (the kit held gate: defining-module patterns, the CST name component
or substring, lower-case `_`-stripped name patterns) before any lookup of it.

Outputs kept here: `census26.txt`, `InstanceCensus-output.txt`, `CheckpointCheck-output.txt`, `ProofCheck-output.txt`,
`census.txt`, `BaseWalk-output.txt`, `FoldCensus-output.txt`, `FoldCheck-output.txt`, `GlueHeldMain-output.txt`,
`VendorHeld-output.txt`, `ModAttr-output.txt`, `cmp_hashes.txt`, `DischargesTest-normalized.diff`,
`base-DischargesTest.txt`, `base-OpenStatements.txt`, `after-OpenStatements.txt`, `base-DumpCompact.txt`,
`after-DumpCompact.txt`, `render_open.txt`, `render_open-check.txt`, `build-summary.md`. `base-walk.txt` (one line per
constant of the base closure) and the two hash dumps are kept with the fold's hand-off, not committed.

The held classification of a name that both the vendored Jacobian library and the vendored good-reduction library
declare depends on which module the environment imports first (`ModAttr-output.txt`). `ProofCheck.lean` imports the glue
before `Main`; `GlueHeldMain.lean`, `VendorHeld.lean`, `BaseWalk.lean` and `FoldCheck.lean` use `Main`'s environment, the
one the work lands in. Each comparison is made within one environment.

The walkers' watch-list test compares a constant's name with the names as listed in walk rule 23, together with its
defining module; the reviewer's corrected full-name matcher supersedes that test for this receipt. Every watch-list item
has a held defining module, so a reached item also appears by its full name among the held stops, which the outputs
list in full.
