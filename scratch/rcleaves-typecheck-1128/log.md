# rcleaves-typecheck-1128 results log

Base: main b8f901a1d106686d4d7fc9d7c84fbaf2ffadf442, branch wip/rcleaves-typecheck-1128.

## Inputs

All seven md5s match the brief:

| file | md5 | status |
|---|---|---|
| keys.md | 21fabf6aa11646eba97a75d72da1af47 | OK |
| rc-steps.tsv | 2716cb44c70a51300256852aaa4a6132 | OK |
| scan-report.md | f53e07d5e3ef87e80cab256650a4b873 | OK |
| scan-log.md | e3dc1b5b1ffbf8d98bcc1f2b705e3c93 | OK |
| scan-verdict.md | 71f7f0e1676f0a2f4ce66b43cbcd7c2f | OK |
| skeptic-check-1128.md | 1cc78262a1439b386b569b7dea03577f | OK |

## Package state

`.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean` exists; aesop, batteries, importGraph,
LeanSearchClient, plausible, proofwidgets, Qq have build/lib/lean. Cli has no build dir (a lake-exe
dependency of importGraph, not imported by any Lean module). Toolchain leanprover/lean4:v4.35.0.

## Builds
