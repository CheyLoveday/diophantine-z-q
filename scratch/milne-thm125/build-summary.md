# Build summary (TorsionDensity vendor + glue at main 0f52317a; fold at main 1d9d17f0, replayed at dee29f9a), node world

Build logs are not banked (rule): exit codes and `grep -c error` only.

| step | command (target) | exit | `grep -c error` |
| --- | --- | --- | --- |
| vendor build 1 | `lake --no-cache build` vendored root (no port patches) | 1 | 12 |
| vendor build 2 | same, after the two renames and the TateModule patch | 1 | 8 |
| vendor build 3 | same, after dropping 17 absent attribute entries in natCard Sol | 1 | 8 |
| vendor build 4 | same, after natCard Thm | 1 | 6 |
| vendor build 5 | same, after B06 Sol + Thm | 0 | 0 |
| glue build 1 | `lake --no-cache build` Bridges + MilneThm125 | 0 | 0 |
| glue build 2 | `lake --no-cache build` MilneThm125 (after linter fixes) | 0 | 0 |
| strict Bridges | `lake env lean -DwarningAsError=true -DautoImplicit=false` Bridges.lean | 0 | output 0 bytes |
| strict MilneThm125 | same flags, MilneThm125.lean | 0 | output 0 bytes |
| fold base build (1d9d17f0) | `lake --no-cache build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges` (nothing rebuilt) | 0 | not logged (replayed output only) |
| fold build | same targets, after the generator (TailZ123 and Main rebuilt) | 0 | 0 |
| strict TailZ123 | same flags, TailZ123.lean | 0 | output = the `#print axioms` line only |
| fold replay build (dee29f9a) | `lake --no-cache build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges` (identical sources; nothing rebuilt) | 0 | 0 |

The base for the vendor and glue builds was main 0f52317a; the fold was applied at main 1d9d17f0, which changes no Lean
file in the after-fold import closure (blob ids of all `ZInQKernel` modules agree, apart from the 64 added modules).

Port-check tool: `AttrCheck.lean` (`lake env lean --run`), run on the natCard Sol, natCard Thm and B06 Sol files: each
time the same 17 attribute entries name constants absent from the file's own import closure. The B06 Thm file carries
the same 17 entries (the generator asserts each is found exactly once).
