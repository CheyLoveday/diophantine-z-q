# Pazuki focused-check inputs

Prepared on 8 December 2026. The source is frozen at DZQ f4be1734c4fe637733eadf2a40871d5114bf256d with Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. All nine Git dependency records are preserved. The original matrix file matches the pilot archive byte for byte. [Pushed source](https://github.com/CheyLoveday/diophantine-z-q/commit/f4be1734c4fe637733eadf2a40871d5114bf256d) · [Source identities](SOURCES.json)

| Wave | Selected check | Inputs |
| --- | --- | --- |
| 1 | Archived matrix idempotent rigidity, with a two-by-two entrywise consumer | [Selection](algebra/matrix.json) · [Lean scratch](algebra/project/scratch/Wave1Matrix.lean) |
| 2 | Tensor-algebra idempotent and sign rigidity, with a multiplication consumer | [Selection](algebra/scalar.json) · [Lean scratch](algebra/project/scratch/Wave2Scalar.lean) |
| 3 | Whole doubling overlap and swap, with a test-scheme lift | [Lean scratch](dzq/project/scratch/Wave3Overlap.lean) |
| 4 | Kernel-coordinate specialization, square-one cocycle and restricted ratio | [Lean scratch](dzq/project/scratch/Wave4Cocycle.lean) |
| 5 | Available portion covering fpqc descent of the chosen trivialization, the normalized class and recovery of the original field fibre, with a symmetric-class consumer | [Lean scratch](dzq/project/scratch/Wave5Descent.lean) |

Waves 1 and 2 use the same Mathlib-only project and select their own builds. Waves 3–5 use the [DZQ selection](dzq/focused.json). Its source projection keeps all 3,820 required project modules at their original paths with their committed bytes. It declares the two needed libraries using the supported Lake configuration and keeps the accepted helper modules under their existing **lean/** paths. The projection drops the helper's module-system warning setting. Both helper files declare an explicit module header. The notices directory preserves the project and vendor notices at their original relative paths.

Each scratch file contains a typed consumer and a separately stated signature for every selected axiom root. odProof compares the elaborated signature structurally and queries the theorem's transitive axioms in its isolated readback step. Signature witnesses live solely in the scratch. The theorem allowlists are propext, Classical.choice and Quot.sound. [Pinned odProof focused-check specification](https://github.com/CheyLoveday/odproof/blob/cecb980fe7c3c7573418027e3a7b05002fdda442/docs/MODAL_EXECUTION.md#run-focused-checks-and-repair-on-the-same-vm)

Wave 5 still needs the relative doubling identity and the finite number-field model with ampleness and the section-rank equality. These are also prerequisites for wave 6, which targets the full archived **SymmPrincipalDefinedOver**. [Archived endpoint](https://github.com/Deicyde/diophantine-z-q/blob/7f58b0149966df60ccc1008cb9ef2de12df3c66e/ZInQKernel/Contrib/OneProof/PazukiInputs.lean#L105)

## Local preflight

The pinned odProof CLI accepted all three selections with its offline check-only operation. Reassembly from the pinned GitHub archive reproduced all three selection digests through the launcher. The retained previews used a documented example resource envelope for packaging validation. Create a fresh reviewed preview with the approved allocation before a live run. The native type comparison and axiom readback await Lean execution on Modal. [Matrix preflight](preflight/matrix.json) · [Scalar preflight](preflight/scalar.json) · [DZQ preflight](preflight/dzq.json)

## Assemble from the committed inputs

From this directory in the research checkout, run the packager with a fresh output path. It copies the requested source bytes from the pinned revision, verifies their hashes and writes the packet manifest.

~~~sh
python3 prepare.py /path/to/pazuki-packet
~~~

For a sparse checkout with missing blobs, supply the pinned repository archive to the same packager.

~~~sh
gh api 'repos/CheyLoveday/diophantine-z-q/tarball/f4be1734c4fe637733eadf2a40871d5114bf256d' > /path/to/pazuki-source.tar.gz
python3 prepare.py --source-archive /path/to/pazuki-source.tar.gz /path/to/pazuki-packet
~~~

## Launch after authorization

Set ODPROOF_CLI to the approved controller executable, ODPROOF_MODAL_APP, ODPROOF_MODAL_IMAGE and ODPROOF_MODAL_VOLUME to the selected provider resources, and ODPROOF_ALLOCATION and ODPROOF_BUDGET to the approved policy files. ODPROOF_ENVIRONMENT selects the digest-pinned prepared Mathlib archive. The launcher defaults to the previously recorded digest, which must be available in the selected volume.

~~~sh
cd /path/to/pazuki-packet
RESULT=/path/to/fresh/pazuki-matrix-result
export ODPROOF_PREVIEW=/path/to/pazuki-matrix-preview.json
./run.sh matrix preview "$RESULT" > "$ODPROOF_PREVIEW"
./run.sh matrix submit "$RESULT"
~~~

The launcher also accepts **scalar** and **dzq**. Use a fresh result path and preview for each selection in the approved environment. The packet selects focused checks throughout. The local preparation stopped before Lean, Lake and Modal execution.
