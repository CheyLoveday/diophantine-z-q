# Y3X6: the moduli row over `Y₃` without an `X₆` witness

The chain's moduli row (`HDec.LeafAdopt.R1R2fpRepW` and its `_r5` copy on the CM-branch route)
carries an `X₆ = X₀(6,1)` witness `(X, Ψ, fY, π₆)` with the clauses `X6Props`, `R2X6PropsIff` and
`X6Surj`. The readers of those clauses need three facts on `Y₃` only: R2 on `Y₃`, `π` onto
`P¹(ℚ̄)`, and the converse CM clauses (a point over `0`, `∞` or `−16/27` has CM). All three are
clauses of `Y3P1j.Y3ToP1jAt`, the clauses of the leaf `Y3P1j.Y3ToP1j` (the manuscript's map
`Y₃ → P¹_j`, diophantine_zq.tex L420-440). This directory restates the row over `Y₃`
(`Y3X6.R1R2fpY3`), reproves its readers on it, and copies the CM-branch route of
`HDec.HSyn.sixContactMin_of_open77_cm` (`CMFoldRebase/Open77.lean`) with that row. The research
fields `x6CoarseModuliIdeal` and `elkiesX6StarEveryIdeal` of `OpenResearchLeaves58CM` are dropped,
and the fields `y3ToP1j` and `heckeSqrtBranchAny` take their place. The top theorem is
`HDec.HSyn.sixContactMin_of_open78_y3x6`, which gives `ZInQ.SixContactMin`.

## Main results

`Row.lean` (namespace `Y3X6`, hand-written; it opens `LeafQM`, `LeafQM.AV` and
`HDec.QMSplit.Moduli`):

* `R1R2fpY3`: there are `Y : Over (Spec ℚ)`, a fine witness `Φ : PtEquiv Y` and `π : ToP1 Y.left`
  with `R1fpProps Y Φ`, `R1heckeProps Y Φ` (the Hecke operators), `Y3P1j.Y3ToP1jAt Y Φ π` (fibres
  are `Aut 𝒪`-twist classes; CM by `ℤ[i]`, `ℤ[ζ₃]`, `ℤ[√−6]` exactly over `0`, `∞`, `−16/27`;
  `π` onto `P¹(ℚ̄)`; fibres of at most 324 points) and `R1recProps Y Φ` (reciprocity). No `X₆`.
* `r2fp_of_at` proves `R2fpProps Y Φ π` from `Y3ToP1jAt Y Φ π`.
* `r1r2fpY3_of` proves `R1R2fpY3` from the leaf `Y3P1j.Y3ToP1j` and the ray-class leaf
  `ShimuraGlue.Ray.RayClassCM`, with the Hecke operators from
  `HDec.QMSplit.Moduli.heckeOfFine_proof`.
* The readers of the `X₆` clauses, each proved from the hypothesis `R1R2fpY3`:
  * `r1r2fp_Y`: some `(Y, Φ, π)` has `R1fpProps`, `R1heckeProps` and `R2fpProps` (the form of
    `LeafQM.AV.R1R2fp_Y`);
  * `residue_unramified_over_branch`: some `(Y, Φ, π)` has `R1fpProps`, `R2fpProps`, and every
    `ℚ̄`-point `y` with `π(y) ∈ {0, ∞, −16/27}` has `UnramifiedAbove5` of its residue field
    (Lemma NV step 2);
  * `exists_fibre_object`: some `(Y, Φ, π)` has `R1fpProps`, `R2fpProps`, and over every
    `t ∈ P¹(ℚ̄)` a `ℚ̄`-point `y` with an object `P : QML3 ℚ̄`, `Φ y = M3.mk P` and `π(y) = t` (A4);
  * `cm_objects`: there are objects `P : QML3 ℚ̄` with `HasCM4 P.q`, with `HasCM3 P.q` and with
    `HasCM24 P.q`;
  * `r1rec_of_row`: `LeafQM.AV.R1rec`.

`Top.lean` (generated; the bundles and the top theorem in namespace `HDec.HSyn`, the last two
conversions in `HDec.HSyn.GR9`):

* `OpenResearchLeaves59Y3` is `OpenResearchLeaves58CM` (`CMFoldRebase/Open77.lean`) without
  `x6CoarseModuliIdeal` and `elkiesX6StarEveryIdeal`, with `y3ToP1j : Y3P1j.Y3ToP1j` and
  `heckeSqrtBranchAny : SGRDirect.HeckeSqrtBranchAny`.
* `sixContactMin_of_open78_y3x6` proves `ZInQ.SixContactMin` from
  `r : OpenResearchLeaves59Y3`, `t : OpenTextbookLeaves18` and `l : OpenAddedLeaves27`. It runs
  through the copied chain to `HDec.HSyn.GR9.sixContactMin_of_open48_eb_k954_cm2_y3`, with the
  CM inputs from `r` and `HDec.CMBranch.coxProperLattice_proof`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Row.lean` | `CMFoldRebase.Top3`, `Y3ToP1j` | `R1R2fpY3`, `r1r2fpY3_of`, `r2fp_of_at` and the five readers |
| `Copy1.lean` | `Row` | part 1 of 5 of the copied route (`_r5` renamed `_y3`): `LeafQM.AV.R1R2fp_y3` and `HDec.LeafAdopt.R1R2fpRepW_y3` defined as `Y3X6.R1R2fpY3`, wrappers of the readers, `HDec.X6Kummer.X6ConicModel_y3 := True`, the patched `GapST.cm_pointW_y3` and `HDec.HSyn.G0Split.FibreQM.PeriodMapH.LeafQCheck.descend_main_y3`, `HDec.QMSplit.Moduli.pairsLift_of_rep_y3` (`PairsLift` from `pairsLift_of_t5`) |
| `Copy2.lean` | `Copy1` | part 2: bundle generations and conversions copied from `OneProof/H/EichlerBoundCopy.lean` |
| `Copy3.lean` | `Copy2` | part 3: copies from `EichlerBoundCopy`, `TailZ74`, `TailZ80`, `CMBranch/Top2.lean` and one block each from `CMBranch/Localize.lean`, `CMBranch/NonCM.lean`, `CMBranch/Open4.lean`; `HDec.HSyn.x6Rows_of_open14_hf_gm_pz_eb_y3` builds the row by `r1r2fpY3_of r.y3row`, `HDec.HSyn.openGlue7_of_OpenGlue8_hf_gm_pz_eb_y3` reads `r.heckeSqrtY3`; the `HDec.HSyn` route ends at `HDec.HSyn.sixContactMin_of_open48_eb_k954_cm2_y3`, followed by the `GR9` bundles `OpenResearchLeaves34EBCF_y3` down to `OpenResearchLeaves31EB_y3` from `TailZ80` |
| `Copy4.lean` | `Copy3` | part 4: the `HDec.HSyn.GR9` bundle generations and conversions from `TailZ80`, with the replacements `HDec.HSyn.GR9.x6Rows_of_open14_hf_gm_pz_eb_y3` and `HDec.HSyn.GR9.openGlue7_of_OpenGlue8_hf_gm_pz_eb_y3` |
| `Copy5.lean` | `Copy4` | part 5: copies from `TailZ80` and `CMFoldRebase/Top3.lean`, ending at `HDec.HSyn.GR9.sixContactMin_of_open48_eb_k954_cm2_y3` |
| `Top.lean` | `Copy5`, `CMBranch.CoxProof` | the bundles `_y3x6` without the `X₆` fields, the conversions down to `GR9.OpenResearchLeaves34EBCF_y3` (`y3row := n.y3ToP1j`, `heckeSqrtY3 := n.heckeSqrtBranchAny`), `sixContactMin_of_open78_y3x6` |

`Copy*.lean` are generated by `scratch/y3-x6b/gen/gen_y3b.py`: every declaration in them is a
verbatim copy of the block named in its `-- copied from` comment, with `_r5` renamed `_y3`, except
the hand-written replacements and deletions listed in the generator. The generated bundles carry
the leaf as `y3row` and the glue as `heckeSqrtY3`. `Top.lean` is generated by
`scratch/y3-x6b/gen/gen_top_b.py`; its bundles are those of `CMFoldRebase/Open77.lean` without the
two `X₆` fields and with the two added ones. There is no umbrella module;
`Contrib/OneProof/Y3X6Fold.lean` imports `Top` and defines `HDec.HSyn.sixContactMin_y3x6b`, an
alias of the top theorem.

## How the chain uses it

* `OneProof/H/Y3Copy1.lean` imports `Row.lean`. `OneProof/H/Y3Copy1.lean` to `Y3Copy6.lean` and
  `OneProof/H/Y3Open.lean`, each after the first importing the one before, carry `Y3X6.R1R2fpY3`
  and the readers of `Row.lean` (the row built by `Y3X6.r1r2fpY3_of` in `Y3Copy3.lean` and
  `Y3Copy5.lean`) into `HDec.HSyn.sixContactMin_of_open82` (`OneProof/H/TailZ89.lean`, which
  imports `Y3Open.lean`).
* `Copy*.lean` and `Top.lean` are not imported by the chain. Their only importer outside the
  directory is `Contrib/OneProof/Y3X6Fold.lean`, which `Contrib/OneProof/HeckeSqrtFold.lean`
  imports. There, `openResearchLeaves59Y3_of_60Y3` fills the field `heckeSqrtBranchAny` of
  `OpenResearchLeaves59Y3` with `SGRDirect.heckeSqrtBranchAny_proof`
  (`Contrib/OneProof/HeckeSqrt.lean`) applied to `y3ToP1j`.

## What is assumed

* `Y3P1j.Y3ToP1j` (`Contrib/OneProof/Y3ToP1j.lean`), the field `y3ToP1j`: for every fine witness
  `(Y, Φ)` with `R1fpProps`, some `π : Y → P¹` satisfies `Y3ToP1jAt`. Its docstring records that
  no print states it for the level-3 curve; the manuscript derives it from the adelic computation
  (L425-436) and the normalizer quotient cited at L420-422.
* `SGRDirect.HeckeSqrtBranchAny` (`Contrib/OneProof/SGRDirectNV.lean`), the glue field
  `heckeSqrtBranchAny`: for every `(Y, Φ, π)` with `R1fpProps`, `R1heckeProps`, `R2fpProps` and
  every finite Galois `E/ℚ(X)` with `NormalizationModel Y π E`, there are `c ∈ ℚ`, `c ≠ 0`, and
  `s ∈ E` with `s² = c(27X + 16)`. On the `X₆` route it came from Elkies' model of `X₆`. The
  manuscript's tame local equation (L517-526) is local at `p > 324` and gives no global square
  root, so it does not supply this field. Inside this directory it is assumed; outside it,
  `SGRDirect.heckeSqrtBranchAny_proof` derives it from `Y3P1j.Y3ToP1j`.
* `ShimuraGlue.Ray.RayClassCM` is a hypothesis of `r1r2fpY3_of`. In `Copy3.lean` and `Copy4.lean`,
  `x6Rows_of_open14_hf_gm_pz_eb_y3` gets it from the bundle field `rayClassCMAb` through
  `LeafQM.AV.R1UnivRigid.rayClassCM_iff_ab_gl`, with the group law
  `LeafQM.AV.R1UnivRigid.qmFamilyGroupLaw_of_dvr` applied to the field `mumfordGroupLaw`. Neither
  field is in `OpenResearchLeaves59Y3`: earlier conversions fill `rayClassCMAb` by
  `RayClassCFT.rayClassCMAb_of_leaves` and `mumfordGroupLaw` by
  `ZInQ.Contrib.GoodModelIso.mumfordGroupLawDVR_of_dedekind` (`Copy2.lean`, `Copy4.lean`).
* The conic model of `X₆` (row H-43) is read by no theorem of the CM-branch route, so it is carried
  as `HDec.X6Kummer.X6ConicModel_y3 := True`.
* The other fields of `OpenResearchLeaves59Y3`, `OpenTextbookLeaves18` and `OpenAddedLeaves27` are
  those of the `CMFoldRebase` route, unchanged.

Research notes: `docs/research/y3-x6b.md` describes the files of this directory (§2, the readers;
§3, closure scan and axioms; §4, `HeckeSqrtBranchAny` on the `Y₃` route). `docs/research/y3-x6.md`
is the same construction on an earlier base route (`HDec.HSyn.sixContactMin_of_open73_cm`, with
`Base.lean` and `Copy1-3.lean`, which are not in this tree); its §2 lists the readers and their
re-sourcing.
