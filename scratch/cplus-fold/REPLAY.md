# cplus-fold replay

Base: fork main after route C's frozenTarget edition (routec-fold). Run from the repository root with Lean v4.35.0.
The route C+ Lean files (`ZInQKernel/Contrib/OneProof/HRankV1/RouteC/AtkinLiRow.lean` and `FoldCplus.lean`) are on
main since #435; this edition changes `ZInQKernel/OneProof/Main.lean` and the records only.

1. Base world and base dumps (before the generator):

       lake build ZInQKernel.OneProof.Main ZInQKernel.OneProof.Discharges
       lake env lean scratch/one-proof/DumpCompact.lean > base-DumpCompact.log      # writes scratch/one-proof/compact_hashes.txt
       cp scratch/one-proof/compact_hashes.txt scratch/one-proof/hashes_before.txt
       lake env lean scratch/contrib-kit/DischargesTest.lean > base-DischargesTest.txt
       lake env lean scripts/one_proof/OpenStatements.lean > base-OpenStatements.log

2. The fold (named inputs only; every substitution asserted):

       python3 scratch/cplus-fold/gen_cplus_fold.py ZInQKernel/OneProof/Main.lean <empty-scratch-dir>
       cp <empty-scratch-dir>/Main.lean ZInQKernel/OneProof/Main.lean
       python3 scratch/cplus-fold/records_cplus_fold.py . <pr-number>

3. Build and checks:

       lake build ZInQKernel.OneProof.Main ZInQKernel.OneProof.Discharges
       lake env lean scratch/one-proof/DumpCompact.lean > after-DumpCompact.log
       cp scratch/one-proof/compact_hashes.txt scratch/one-proof/hashes_after.txt
       python3 scratch/one-proof/cmp_hashes.py > cmp_hashes.txt
       lake env lean scratch/cplus-fold/FoldCheck.lean > after-FoldCheck.log
       lake env lean scratch/cplus-fold/HeldCheck.lean > held-check.log
       lake env lean scratch/contrib-kit/DischargesTest.lean > after-DischargesTest.txt
       cp after-DischargesTest.txt scratch/contrib-kit/DischargesTest-output.txt
       lake env lean scripts/one_proof/OpenStatements.lean > after-OpenStatements.log
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py
       ONE_PROOF_HYGIENE_FILE=<site patterns> python3 scripts/one_proof/render_open.py --check
       python3 scripts/guard/check_pr.py rows --base <base> --removes "ddtThm31ae,ddtProp212a,serre1972Sec56a,alThm3,tate1974Thm2" --adds "atkinLiTwistNewform" > check_pr-rows.log

4. The `#discharges` comparison and the hash guard as in `scratch/routec-fold/REPLAY.md`; restore the tracked
   `scratch/one-proof/hashes_{before,after}.txt` from the base commit after the comparison.
