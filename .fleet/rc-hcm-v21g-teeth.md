# rc-hcm-v21g-teeth hand-off

**Retired frozen field:** none yet.

**Error verdicts:** none.

**Main result: teeth (b) proved.** New file `ZInQKernel/Contrib/OneProof/RC/HCMV21/SeparableTeeth.lean` (imports `PrimeModelReach` only; Lean, ON THE SPOT, provenance (c); no new candidate, leaf or GLUE; no statement of an existing declaration changed).
- Item 2: `not_isSeparableMor_frobenius_affineLine` (`:86`): the `k`-linear Frobenius `X ↦ X^q` of the affine line is not `IsSeparableMor`, so the definition is not trivially true. Helpers `not_isSeparable_of_pow_mem` (`:35`), `pow_eq_expand` (`:62`), `X_mul_expand_ne` (`:68`).
- Item 3: `not_isSeparableMor_primeFrobBC` (`:241`): `¬ IsSeparableMor (primeFrobBC q k A).hom` for `(A.baseChange k).dim = 1`, under the candidate's binders; with `isNonconstant_primeFrobBC` (`:177`), `r = 0` fails at an admissible `ψ` of `SilvermanII212PrimeModel`, for every `A` over `F_q` with `dim A_k = 1` (the tree builds no such `A`, so the Lean result is universal). Non-perfectness of the function field: `not_forall_exists_pow_eq_functionField` (`:191`; DVR stalk at the origin from `originPt_dims`, no `SmoothOfRelativeDimension`). The vacuity concern at `r = 0` is now closed in Lean as well. The rating of `SilvermanII212PrimeModel` is unchanged (UNVERIFIED, UNCERTAIN).
- Docs: review doc findings fixed (audit-table locators, binder lists, `N = 1` sentence with the reach binder, Jetchev–Kane scope as audit A052's UNVERIFIED reading, docstring nits); integrator items done (`RC/GoodRowWire/Row.lean:12`, `:72`; withdrawn v21f scope error in `pm-adelic-join.md`, `rc-pm-geometry.md`, `rc-stage-kummer.md`). The report's Known issues list, for the integrator, the other reports that still assert the withdrawn claim, nine stale `RC/PMWire/Assembly.lean` locators, and the `JetchevKane` docstring (`RC/PMAdelic/Comparison.lean:80–83`).
- Builds (one at a time, throttled): `ZInQKernel.Contrib.OneProof.RC.HCMV21.SeparableTeeth` OK (13572 jobs), `ZInQKernel.Contrib.OneProof.RC.GoodRowWire.Assembly` OK (13747 jobs). `scratch/rc-hcm-v21g/Check.lean`: 78 `#print axioms` (17 added), all `propext`, `Classical.choice`, `Quot.sound` (`scratch/rc-hcm-v21g-teeth/axioms.txt`).
- What remains (unchanged from the fixup): surjectivity of `levelDeuringClass` and the `Equiv`, `OperatorComparison` (hCM lane's next run), `isSeparableIsogeny_of_isEtaleIsogeny` (open). `AllContrib.lean` not edited; the fold adds `SeparableTeeth`.

Final SHA: see the commit that adds this file (its parent is d5fcfe192).
