# CMFoldRebase: the manuscript's CM branch on the TailZ83 chain

This directory regenerates the CM-branch route of `CMBranch` (the manuscript's CM paragraph,
`diophantine_zq.tex` L581-631, in place of the chain's NoCM base and González–Rotger's Thm 5.12)
on the chain as it stands at `ZInQKernel/OneProof/H/TailZ83.lean`. The top theorem of that
generation, `HDec.HSyn.sixContactMin_of_open76`, runs through the copied chain `HDec.HSyn.GR9` of
`TailZ80`, whose bundles carry `gaudronRemondSec9LowerAnSS` in place of `bostLowerBoundAnSS`, so
the `CMBranch` route (built over the uncopied bundles) could not be fed from
`OpenResearchLeaves57`. The directory copies the GR9 chain with the CM-branch inputs threaded,
carries the moduli row in its weak form, and drops the research field
`gonzalezRotgerThm512X6RCF`. The result is a top theorem for `ZInQ.SixContactMin` over the bundle
`OpenResearchLeaves58CM`: `OpenResearchLeaves57` without `gonzalezRotgerThm512X6RCF` and with the
five CM-branch inputs.

## Main results

Theorems and bundles are in `HDec.HSyn` (the copies in `HDec.HSyn.GR9`); `CMBranch.` names are in
`HDec.CMBranch`.

* `sixContactMin_of_open77_cm` (`Open77.lean`): `ZInQ.SixContactMin` from
  `r : OpenResearchLeaves58CM`, `t : OpenTextbookLeaves18` and `l : OpenAddedLeaves27`.
  `OpenResearchLeaves58CM` has 31 fields: the fields of `OpenResearchLeaves57` (`TailZ83`) except
  `gonzalezRotgerThm512X6RCF`, plus `cmFibreSplit : CMBranch.CMFibreSplit`,
  `fowlerProp27 : CMBranch.FowlerProp27`, `cmjDegree : CMBranch.CMjDegree`,
  `cmPotentialGood : CMBranch.CMPotentialGood` and `cmHeight62 : CMBranch.CMHeight62`. The sixth
  input of `CMBranch.CMInputs2`, `CoxProperLattice`, is filled by `CMBranch.coxProperLattice_proof`
  (`CMBranch/CoxProof.lean`).
* `sixContactMin_of_open76_cmfold` (`CMFoldRebase.lean`): `ZInQ.SixContactMin` from the bundles of
  `sixContactMin_of_open76` (`r : OpenResearchLeaves57`, `t : OpenTextbookLeaves18`,
  `l : OpenAddedLeaves27`) and `c : CMBranch.CMInputs3` (the five CM-branch inputs). It builds
  `OpenResearchLeaves58CM` from `r` and `c` and applies `sixContactMin_of_open77_cm`; the field
  `r.gonzalezRotgerThm512X6RCF` is not read.
* `GR9.sixContactMin_of_open48_eb_k954_cm2` (`Top3.lean`): `ZInQ.SixContactMin` from
  `r : OpenResearchLeaves31EB`, `t : OpenTextbookLeaves16`, `l : OpenAddedLeaves26` and
  `c : CMBranch.CMInputs2`. It is `GR9.sixContactMin_of_open48_eb_k954` with `c` threaded down the
  chain; the bottom callee is `CMBranch`'s `sixContactMin_of_open7_hf_pz_eb_cm2`
  (`CMBranch/Top2.lean`), whose base `sixContactMin_of_open4_hf_pz_eb_cm2` is the manuscript's CM
  branch in place of the NoCM base.
* `GR9.sixContactMin_of_open48_eb_k954_cm2_r5` (`R5GR9.lean`): the same over the weak-row bundle
  `GR9.OpenResearchLeaves31EB_r5`, in which the conjunct `LeafQM.AV.R5ptProps X Ψ`
  (González–Rotger's Thm 5.12 on points of `X₆`) is replaced by `True`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Top3.lean` | `OneProof.H.TailZ83`, `CMBranch.R5Prune` | the 27 theorems `GR9.sixContactMin_of_open8_hf_pz_eb_cm2` to `GR9.sixContactMin_of_open48_eb_k954_cm2`: `TailZ80`'s GR9 chain copied with `c : CMBranch.CMInputs2` threaded |
| `R5GR9_1.lean` | `Top3` | weak-row copies, part 1: `GR9.OpenResearchLeaves34EBCF_r5` down to `GR9.OpenResearchLeaves20GMEB_r5` and their conversions |
| `R5GR9.lean` | `R5GR9_1` | weak-row copies, part 2: `GR9.OpenResearchLeaves19GMEB_r5` down to `GR9.OpenResearchLeaves8EB_r5`, the conversions, the height-row and other producers, and the `_cm2_r5` copies of `Top3`'s chain |
| `Open77.lean` | `R5GR9`, `CMBranch.CoxProof` | `OpenResearchLeaves58CM`; `OpenResearchLeaves56_cm`, `55_cm`, `54_cm`, `GR9.OpenResearchLeaves36EBCF_cm`, `GR9.OpenResearchLeaves35EBCF_cm` (without the González–Rotger field); the conversions down to `GR9.OpenResearchLeaves34EBCF_r5`; `sixContactMin_of_open77_cm` |
| `../CMFoldRebase.lean` (umbrella) | `CMFoldRebase.Open77`, `CMBranch2` | `sixContactMin_of_open76_cmfold` |

Apart from `OpenResearchLeaves58CM` and `sixContactMin_of_open77_cm`, the declarations of `Top3`,
`R5GR9_1`, `R5GR9` and `Open77` are generated copies: of `TailZ80`'s GR9 chain and bundles, of
`Top3`'s theorems, or (in `Open77`) of the bundles `OpenResearchLeaves54` to `56` and
`GR9.OpenResearchLeaves35EBCF`, `36EBCF` with their conversions. Each copy renames references,
replaces `R5ptProps X Ψ` by `True`, or drops the line of the González–Rotger field. The
conversions into `GR9.OpenResearchLeaves34EBCF_r5` fill its field `gonzalezRotgerX6Ab` from
`x6CoarseModuli` and `shimuraMainThmIDeligneY3AbU` by
`HDec.QMSplit.Moduli.gonzalezRotgerX6Ab_r5_of_coarse` (`CMBranch/R5Prune1.lean`). The directory
contains no `sorry` and declares no `axiom`.

## Hypotheses and the chain

The CM-branch inputs are hypotheses here: `CMFibreSplit` (glue: A8 at a CM fibre and the matrix
units, L520-562 and L581-586) and the leaves `FowlerProp27` (Fowler, Prop. 2.7, L588-590),
`CMjDegree` (`#Pic(R) ≤ [L:ℚ]`, L586-587), `CMPotentialGood` (CM elliptic curves have potentially
good reduction, L596-597) and `CMHeight62` (Barquero-Sanchez et al., Eq. (6.2), L600-605).
`CoxProperLattice` is proved (`CMBranch.coxProperLattice_proof`), and so are
`HeightAdditivityUpper` (`CMBranch.heightAdditivityUpper_of_t35`) and `ReducedCMPeriod`
(`CMBranch.reducedCMPeriod_of_leaves`, which also takes `CoxProperLattice`), by `CMBranch`'s base
from the textbook statements `t35`, `homLatticeCorr` and `t11b`; `OpenTextbookLeaves18` has no
fields, so these are supplied by the chain's conversions. The `_r5` and `_cm` bundles are weaker
than their originals (a conjunct replaced by `True`, or an unread field dropped), so the theorems
over them assume less.

No generation of the chain calls `sixContactMin_of_open77_cm` or `sixContactMin_of_open76_cmfold`.
`TailZ88.lean` removes `gonzalezRotgerThm512X6RCF` (unread on the CM-branch route) and adds the same
five inputs through its own copies of the chain (`OneProof/H/CMTopLive.lean`, `CMR5*.lean`,
`CMOpen.lean`). Later generations remove each input:

* `TailZ92.lean` fills `cmFibreSplit` by `HDec.CMBranch.FibreSplit.cmFibreSplit_of_liveInputs_nos`
  from research fields of the bundle (`neronSchemeExtensionDedekind`, `silverbergZarhinThm35`,
  `elliotWildInertiaTrivial`, `y3FullThreeRepZ30`, `deligneCanonicalModelY3EveryPrint`,
  `y3ToP1j`).
* `TailZ94.lean` fills `fowlerProp27` by `HDec.CMBranch.FowlerBridges.fowlerProp27_of_canonical`
  from the printed leaf `fowlerProp27PrintCanonical`, which it adds. At 3d7fd0759 that leaf is a
  field of `OpenResearchLeaves89` (`TailZ118.lean`), so a hypothesis of `ZInQ.OneProof.frozenTarget`
  in `ZInQKernel/OneProof/Main.lean`, and `docs/one-proof/OPEN.md` lists it as open.
* `TailZ96.lean` fills `cmPotentialGood` by
  `HDec.CMSerreTate.cmPotentialGood_of_neronSchemeExtensionDedekind` from the field
  `neronSchemeExtensionDedekind`, which `TailZ99.lean` fills by
  `NeronDVR.neronSchemeExtensionDedekind_proof`.
* `TailZ98.lean` fills `cmjDegree` by `HDec.CMBranch.CMjBridges.cmjDegree_of_print_closed` from the
  printed leaf `cmjDegreePrint`, which it adds. `TailZ114.lean` removes `cmjDegreePrint` without
  proving it, by a reroute through the copy chain of `CMjReroute` (top
  `HDec.HSyn.sixContactMin_of_open106_cmj`, `CMjReroute/Chain4.lean`).
* `TailZ115.lean` fills `cmHeight62` by `ZInQ.Contrib.CMHeight62Full.cmHeight62_unconditional`,
  which takes no hypotheses.

Use by other modules: `Y3X6/Row.lean` imports `Top3` (and names none of its declarations), and
`OneProof/H/Y3Copy1.lean` imports `Y3X6/Row.lean`, so `Top3` is in the import closure of
`ZInQKernel/OneProof/Main.lean`; `R5GR9_1`, `R5GR9`, `Open77` and the umbrella are not, and no
module under `ZInQKernel/OneProof/` names a declaration of this directory.
`CMCurveOrder/Fold.lean` imports `Open77` and reuses its bundles and conversions on a route where
`CMFibreSplit` is derived from other hypotheses
(`HDec.CMBranch.FibreSplit.cmFibreSplit_of_curveOrder324`). `Y3X6Fold.lean`
(`HDec.HSyn.sixContactMin_y3x6b`) and `Y3X6/Top.lean` describe their routes as that of
`sixContactMin_of_open77_cm`, with the two `X₆` fields of `OpenResearchLeaves58CM` replaced by the
leaf `Y3P1j.Y3ToP1j` and the glue `SGRDirect.HeckeSqrtBranchAny`; neither imports this directory.

Research note: `docs/research/cm-fold-rebase.md` (construction in §3, build and closure checks in
§4); the `CMBranch` route it regenerates is described in `docs/research/cm-branch2.md`.
