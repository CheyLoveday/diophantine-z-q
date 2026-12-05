# ModuliHolReroute: the TailZ118 chain with the holomorphy of the moduli map

`Chain1.lean` copies the top of the copy chain in `VonKanelReroute/` (the bundles
`HDec.HSyn.OpenResearchLeaves87_vk` and `HDec.HSyn.OpenResearchLeaves88_vk` with the four theorems
above them) under the suffix `_h`, and in both bundles replaces the two fields
`boutotCarayolRepresentabilityPrint` and `milneShimuraFamilyPrint` by one field,
`moduliMapHolomorphic : DelignePSMilne.ModuliMapHolomorphic`. The original chain reads the two
fields only in the Deligne row `deligneCanonicalModelY3EveryPrint` of
`HDec.HSyn.OpenResearchLeaves83CMJ_vk`, through
`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne`, which passes them to
`DelignePSMilne.holFamily_of_prints`; the copy fills that row by
`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol`. Outside the directory, at f8285faa2,
`Chain1.lean` is imported by `ZInQKernel/Contrib/AllContrib.lean`, by the generation
`ZInQKernel/OneProof/H/TailZ118.lean` and by the copy chain
`ZInQKernel/OneProof/H/AbProjChain.lean`. `TailZ118.lean` uses it: that generation
replaces the two fields by `moduliMapHolomorphic` (its "Fields replaced" line), its bundle
`OpenResearchLeaves89` carries the field `moduliMapHolomorphic`,
`openResearchLeaves88_vk_h_of_OpenResearchLeaves89` passes its fields into
`OpenResearchLeaves88_vk_h`, and `sixContactMin_of_open111` is `sixContactMin_of_open110_vk_h`
after that conversion. At 37abc100c, `ZInQKernel/OneProof/Main.lean` imports `TailZ118`, and
`ZInQ.OneProof.frozenTarget` takes `r : HDec.HSyn.OpenResearchLeaves89` (with `t`, `l` and the
root hypotheses `hRC`, `hCT` and `hRank`) and goes through `HDec.HSyn.sixContactMin_of_open111`,
so at that commit `Chain1.lean` is on the route of `frozenTarget`.

At f8285faa2 this directory is off the route of `frozenTarget`: the generation `TailZ119.lean`
routes through the copy chain `ZInQKernel/OneProof/H/AbProjChain.lean` instead. At f8285faa2,
`Main.lean` imports `TailZ119`, and `ZInQ.OneProof.frozenTarget` takes
`r : HDec.HSyn.OpenResearchLeaves90`, `t : HDec.HSyn.OpenTextbookLeaves18`,
`l : HDec.HSyn.OpenAddedLeaves31` and the root hypotheses `hRC`, `hCT`, `es24`,
`gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`. It gets `ZInQ.SixContactMin` from
`HDec.HSyn.sixContactMin_of_open112 r t l` (`TailZ119.lean`); pole completeness comes from
`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus` applied to `es24`,
`gzThm73NonTorsionAtLevel`, `atkinLiTwistNewform`, `hRC` and `hCT`, outside the H chain.
`sixContactMin_of_open112` passes the fields of `r` into `OpenResearchLeaves88_vk_h_ab`
(`openResearchLeaves88_vk_h_ab_of_OpenResearchLeaves90`) and calls
`sixContactMin_of_open110_vk_h_ab`. `AbProjChain.lean` copies the two bundles of `Chain1.lean` and
its four copied theorems (not `openResearchLeaves88_vk_h_of_OpenResearchLeaves88_vk`), and
`OpenResearchLeaves83CMJ_vk` (`VonKanelReroute/Chain7.lean`) with the two theorems that take it,
`openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk` and `sixContactMin_of_open104_cmj_vk`, under
the further suffix `_ab`. It drops the fields `egaIV1757SmoothNormal` and `raynaudLNM119Normal`,
and `sixContactMin_of_open104_cmj_vk_ab` hands over to the original
`sixContactMin_of_open101_cmj_vk` (`VonKanelReroute/Chain7.lean`). The copies keep the replacement
made here: `moduliMapHolomorphic` is a field of `OpenResearchLeaves90` and of both `_ab` bundles,
and `openResearchLeaves83CMJ_of_OpenResearchLeaves87_vk_h_ab` fills
`deligneCanonicalModelY3EveryPrint` by `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol`.
`AbProjChain.lean` names declarations of `Chain1.lean` only in its docstring and its
`-- copied from` lines, so at f8285faa2 none of this directory's declarations is on the route of
`frozenTarget`. The import is needed all the same: at f8285faa2 `AbProjChain.lean` imports only
`Chain1.lean` and `AbelianProjective.Assembly`, and the second does not import
`VonKanelReroute/Chain7.lean`, `DelignePrintShapedMilne/ModuliHol.lean` or `H/TailZ113.lean`, so
`AbProjChain.lean` reaches `sixContactMin_of_open101_cmj_vk`,
`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol` and
`openAddedLeaves30_of_OpenAddedLeaves31` through `Chain1.lean`'s imports. At f8285faa2 the one
module that uses this directory's declarations is `TailZ118.lean`; `TailZ119.lean` imports it but
uses none of its declarations, no declaration outside it uses its top `sixContactMin_of_open111`,
and `Main.lean` names that theorem only in its module docstring.

## Main results

All declarations are in the namespace `HDec.HSyn`. Each copied block names its source in its
`-- copied from` lines; the originals in `VonKanelReroute/Chain8.lean` and `Chain9.lean` are
unchanged.

* `OpenResearchLeaves87_vk_h`: the 25 fields of `OpenResearchLeaves87_vk` other than
  `boutotCarayolRepresentabilityPrint` and `milneShimuraFamilyPrint`, plus `moduliMapHolomorphic`.
* `openResearchLeaves83CMJ_of_OpenResearchLeaves87_vk_h`: from `n : OpenResearchLeaves87_vk_h`, the
  bundle `OpenResearchLeaves83CMJ_vk`. Its field `deligneCanonicalModelY3EveryPrint` is
  `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol` applied to the fields
  `voightQMComplexModuliPrint`, `boutotCarayolPolarizationPrint`, `moduliMapHolomorphic` and
  `milneCanonicalModelPrint`; `cmHeight62` is `ZInQ.Contrib.CMHeight62Full.cmHeight62_unconditional`
  as in the original; the other fields are passed through.
* `sixContactMin_of_open109_vk_h (r : OpenResearchLeaves87_vk_h) (t : OpenTextbookLeaves18)
  (l : OpenAddedLeaves31) : ZInQ.SixContactMin`, through `sixContactMin_of_open104_cmj_vk`
  (`VonKanelReroute/Chain7.lean`) and `openAddedLeaves30_of_OpenAddedLeaves31`.
* `OpenResearchLeaves88_vk_h`: `OpenResearchLeaves88_vk` with the same replacement. Like the
  original, it has the fields `silverbergZarhinThm34Printed`, `afConradThm514` and
  `gaudronRemondDuke163Bost` where `OpenResearchLeaves87_vk_h` has `silverbergZarhinThm34`,
  `afCharpolyDS965` and `gaudronRemondSec9LowerGR1Weak`.
* `openResearchLeaves87_of_OpenResearchLeaves88_vk_h`: `OpenResearchLeaves88_vk_h` gives
  `OpenResearchLeaves87_vk_h`, with `afCharpolyDS965` from
  `AfTateLam.Conrad.afCharpolyDS965_of_conrad`, `silverbergZarhinThm34` from
  `ZInQ.OneProof.SZ34Printed.silverbergZarhinThm34_of_printed` and `gaudronRemondSec9LowerGR1Weak`
  from `ZInQ.GRDuke163.gaudronRemondSec9LowerGR1Weak_of_duke163`.
* `sixContactMin_of_open110_vk_h (r : OpenResearchLeaves88_vk_h) (t : OpenTextbookLeaves18)
  (l : OpenAddedLeaves31) : ZInQ.SixContactMin`: the top of the copy chain.
* `openResearchLeaves88_vk_h_of_OpenResearchLeaves88_vk`: `OpenResearchLeaves88_vk` gives
  `OpenResearchLeaves88_vk_h`, with `moduliMapHolomorphic` from
  `DelignePSMilne.moduliMapHolomorphic_of_prints` applied to the two replaced fields. So the
  hypotheses of `sixContactMin_of_open110_vk_h` follow from those of `sixContactMin_of_open110_vk`,
  with one row fewer. At f8285faa2 nothing outside `Chain1.lean` refers to this theorem.

The three declarations the copy rests on are in
`ZInQKernel/Contrib/OneProof/DelignePrintShapedMilne/ModuliHol.lean`, not here.
`DelignePSMilne.ModuliMapHolomorphic` says: for every scheme `Y` over `ℚ` with a points
correspondence `Φ` satisfying the fine-moduli clause list `Y3Fix.R1fpPropsAbP Y Φ`, and every `Ψ`
sending `(z, g)` to a `ℂ`-point of `Y` with `Φ ℂ (Ψ z g) = M3.mk P` for each level object `P` of
`[z, g]` (`DelignePS.IsLevelPoint`), the family `τ ↦ Ψ(τ, g)` is holomorphic on the upper half-plane
(`ShimuraSplit.IsHolFamily`), for every `g`. `DelignePSMilne.moduliMapHolomorphic_of_prints` proves
it from `DelignePSMilne.BoutotCarayolRepresentabilityPrint` and
`DelignePSMilne.MilneShimuraFamilyPrint`, and
`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol` proves
`Y3Hodge.DeligneCanonicalModelY3EveryPrint` from `DelignePS.VoightQMComplexModuliPrint`,
`DelignePS.BoutotCarayolPolarizationPrint`, `DelignePSMilne.ModuliMapHolomorphic` and
`DelignePSMilne.MilneCanonicalModelPrint`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Chain1.lean` | `VonKanelReroute.Chain9`, `DelignePrintShapedMilne.ModuliHol` | the bundles `OpenResearchLeaves87_vk_h` and `OpenResearchLeaves88_vk_h`, the four copied theorems with suffix `_h`, and `openResearchLeaves88_vk_h_of_OpenResearchLeaves88_vk` |

## What the results assume

The theorems prove `ZInQ.SixContactMin` from the bundles, `OpenTextbookLeaves18` and
`OpenAddedLeaves31`; `Chain1.lean` contains no `sorry` and declares no `axiom`. Every field of the
two bundles is a hypothesis. The field the directory introduces, `moduliMapHolomorphic`, follows
from the two it replaces (`DelignePSMilne.moduliMapHolomorphic_of_prints`); no converse is proved in
Lean, and the docstring of `TailZ118.lean` states that the field does not imply what it replaces, so
it is a different hypothesis, not a proved one. At 37abc100c it is a field of
`HDec.HSyn.OpenResearchLeaves89` (`TailZ118.lean`) and is listed in `docs/one-proof/OPEN.md`, as are
`voightQMComplexModuliPrint`, `boutotCarayolPolarizationPrint` and `milneCanonicalModelPrint`, the
other three inputs of the Deligne row. At f8285faa2 the field is in `HDec.HSyn.OpenResearchLeaves90`
(`TailZ119.lean`), the research bundle of `frozenTarget`, and `docs/one-proof/OPEN.md` lists it and
the same three inputs.

The docstrings of the copied blocks are verbatim, so the docstring of `OpenResearchLeaves87_vk_h`
still lists `boutotCarayolRepresentabilityPrint` and `milneShimuraFamilyPrint` among the fields it
adds over `OpenResearchLeaves83CMJ`. The docstring of the field `moduliMapHolomorphic` names Milne,
*Points on Shimura varieties mod p*, Proc. Sympos. Pure Math. 33 (1979), Part 2, Thm 1.2 and §2, as
a candidate source. The reading of that paper in `docs/research/y3-adversarial-readings.md`,
section 15, finds that it proves only the pointwise classification (Lemma 1.1 and Theorem 1.2,
pp. 169-170); the analytic family is outlined, and the proper smooth model and its comparison with
the analytic quotient are asserted. Section 15.3 lists six steps a further source or Lean would have
to supply: algebraization of the analytic family, the fine moduli model, holomorphy of regular
functions for the quotient structure, the level structure as global sections at `K₃`, relative
dimension 1 and smallness at `K₃`, and the convention bridge. For `ModuliMapHolomorphic` it notes
that steps 2 and 3 (the model and the holomorphy of regular functions) for one fine moduli curve
suffice, since the comparison isomorphism `DelignePSMilne.compare_iso_P` transfers the holomorphic
charts to every other one. Section 16 reads the same row against Milne, *Shimura varieties and
moduli*, Handbook of Moduli, Vol. II (2013), Theorem 11.18(a), and lists the steps between that
theorem and the row. Section 13 of the same note reads the two replaced rows.
