# Pazuki interface-first integration review

8 December 2026. Chey Loveday requested the archive review and push to the fork. Codex reviewed and ported the source as a separate pass on its draft.

## Scope

The receiving branch is `CheyLoveday/diophantine-z-q:research/pazuki-line-bundle-descent` at `9994fe28937309b94d09f801a3ff56987ee852f6`, the research branch recorded in the [Pazuki plan](../PLAN.md). The change adds a candidate for normalized descent and exact field-fibre recovery, plus its scratch proof and controls.

The pushed material uses the reviewed source and reproducible mathematical checks. The immutable archive and its historical campaign provenance are retained in the local research bank. The claim board and the original endpoint are outside this integration.

| Requirement | Source | Stage and observation |
| --- | --- | --- |
| Additive contribution modules, unchanged pins and no import of the main assembly | [Contribution guide](../../../CONTRIBUTING.md#implement-and-reuse), [OneProof guide](../../../docs/one-proof/CONTRIBUTING.md#where-it-goes) at the receiving base | Applied to this fork commit. |
| No Lean execution before explicit Modal authorization | DZQ workspace instructions and [branch plan](../PLAN.md#branch-and-verification) | Source review and Python controls only. Modal is the later verifier. |
| No automated Lean on this branch push | [Branch workflow definitions](../../../.github/workflows) at the receiving base | Lean push triggers target main. No open PR with this head was found in the fork, Deicyde repository or original repository on 8 December. |
| Exact theorem statement, build, axiom output and discharge evidence | [OneProof guide](../../../docs/one-proof/CONTRIBUTING.md#how-to-check-it) | Before any future upstream submission or proof admission. The present source remains uncompiled. |

## Review findings

The 7 December draft imported `GR14Printed.FiniteKernel`, absent at the research branch tip. The port uses the branch's `Tangent.KerN` and `MulRigidity.diffKer` on the same multiplication map. It derives finiteness directly from the preserved pullback of `[2]` along the zero section. The other direct project imports were checked against the draft base.

The source correspondence was traced from the scheme pullback and the actual specialization through the scalar square-one identity and descent of the chosen isomorphism. Recovery uses the same special class along the original field map. The remaining mathematical input to that declaration is the relative doubling identity for the normalized spread. The finite number-field assembly and the analytic height argument are separate obligations.

## Executed checks

- The input ZIP has 21 members. All 20 manifest entries and the three listed native Python Git blob identities matched.
- All three archived Python replays reproduced their retained results, excluding elapsed times. Extending the reference convolution to `F₅` agreed independently on 390,625 eligible matrices, 272 idempotents and one zero-specializing idempotent, the zero matrix.
- The [local control](check_overlap_controls.py) reproduced the [retained output](CONTROL-RESULTS.json) byte for byte.
- Static source checks covered the receiving revision, dependency pins, imports, changed paths and the source overlay. No elaboration or transitive axiom check was performed.
