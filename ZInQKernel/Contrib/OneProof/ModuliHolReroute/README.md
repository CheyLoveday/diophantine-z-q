# ModuliHolReroute: the live chain with the holomorphy of the moduli map

`Chain1.lean` copies the top of the copy chain in `VonKanelReroute/` (the bundles
`HDec.HSyn.OpenResearchLeaves87_vk` and `HDec.HSyn.OpenResearchLeaves88_vk` with the four theorems
above them) under the suffix `_h`, and in both bundles replaces the two fields
`boutotCarayolRepresentabilityPrint` and `milneShimuraFamilyPrint` by one field,
`moduliMapHolomorphic : DelignePSMilne.ModuliMapHolomorphic`. The original chain reads the two
fields only in the Deligne row `deligneCanonicalModelY3EveryPrint` of
`HDec.HSyn.OpenResearchLeaves83CMJ_vk`, through
`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne`, which passes them to
`DelignePSMilne.holFamily_of_prints`; the copy fills that row by
`DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol`. Outside the directory, `Chain1.lean` is
imported by `ZInQKernel/Contrib/AllContrib.lean` and by the generation
`ZInQKernel/OneProof/H/TailZ118.lean`, and the chain uses it in `TailZ118.lean`: that generation
replaces the two fields by `moduliMapHolomorphic` (its "Fields replaced" line), its bundle
`OpenResearchLeaves89` carries the field `moduliMapHolomorphic`,
`openResearchLeaves88_vk_h_of_OpenResearchLeaves89` passes its fields into
`OpenResearchLeaves88_vk_h`, and `sixContactMin_of_open111` is `sixContactMin_of_open110_vk_h`
after that conversion. At 37abc100c, `ZInQKernel/OneProof/Main.lean` imports `TailZ118`, and
`ZInQ.OneProof.frozenTarget` takes `r : HDec.HSyn.OpenResearchLeaves89` and goes through
`HDec.HSyn.sixContactMin_of_open111`, so this file is on the route of `frozenTarget`.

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
  with one row fewer. At 37abc100c nothing outside this file refers to this theorem.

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
other three inputs of the Deligne row.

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
charts to every other one. Section 13 of the same note reads the two replaced rows.
