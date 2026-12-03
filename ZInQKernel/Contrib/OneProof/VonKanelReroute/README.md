# VonKanelReroute: the H chain with von Känel's Lemma 4.1 in place of the Javanpeykar row

The H chain read Javanpeykar's Theorem 1.1.1 (bundle field `javanpeykarThm111An`, and
`javanpeykarBound` and `r18` in lower bundles) in one place: the bound `G0Split.JavanpeykarJ1` on
the stable Faltings height of `J₁(N)`, which the non-CM branch
`HDec.CMBranch.nonCMBranch_of_u_y3c_nos` uses. The row `VonKanelJ1.vonKanelLemma41Print` (von
Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, in `VonKanelJ1/Print.lean`) does not imply the
old row, so it cannot be bridged in at the top of the chain. This directory copies instead every
bundle and theorem of the chain under `HDec.HSyn.sixContactMin_of_open110` that carries the row:
52 bundles and 124 theorems, each with the suffix `_vk` and in its original namespace. In the
copies, `vonKanelLemma41Print` replaces the Javanpeykar field; at the hand-off from the
generation-8 bundle to the generation-7 bundle it fills the field `j1 : G0Split.JavanpeykarJ1`
(which replaces `r18`) through `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`, and the copied
non-CM branch reads `r.j1`. Each copied block keeps the scope and options of its source block
(named in its `-- copied from` line) and, apart from the docstrings of the replaced fields, its
docstrings; the originals are unchanged. The generation `ZInQKernel/OneProof/H/TailZ118.lean` uses
the copy, through `ModuliHolReroute/Chain1.lean`, to replace `javanpeykarThm111An` by
`vonKanelLemma41Print`.

## Main results

All nine files are free of `sorry`. Each theorem takes a copied bundle among its hypotheses.

- `HDec.HSyn.sixContactMin_of_open110_vk` (`Chain9.lean`): `ZInQ.SixContactMin` from
  `r : OpenResearchLeaves88_vk`, `t : OpenTextbookLeaves18` and `l : OpenAddedLeaves31`. The
  bundle `HDec.HSyn.OpenResearchLeaves88_vk` is `OpenResearchLeaves88` (`TailZ117.lean`) with the
  field `vonKanelLemma41Print : VonKanelJ1.vonKanelLemma41Print` in place of `javanpeykarThm111An`.
- `HDec.HSyn.sixContactMin_of_open109_vk` (`Chain8.lean`): the same from `OpenResearchLeaves87_vk`,
  `OpenTextbookLeaves18` and `OpenAddedLeaves31`, through
  `openResearchLeaves83CMJ_of_OpenResearchLeaves87_vk` and `openAddedLeaves30_of_OpenAddedLeaves31`.
- `HDec.HSyn.sixContactMin_of_open104_cmj_vk` (`Chain7.lean`): `ZInQ.SixContactMin` from
  `OpenResearchLeaves83CMJ_vk`, `OpenTextbookLeaves18` and `OpenAddedLeaves30`.
- `HDec.HSyn.GR9.researchLeaves7_of_open8_hf_eb_sf_u_y3c_nos_ds_vk` (`Chain3.lean`), the hand-off:
  the generation-7 bundle `OpenResearchLeaves7EBU_y3cNOSDS_vk` from the generation-8 bundle
  `GR9.OpenResearchLeaves8EBSFU_y3cNOSDS_vk` and `OpenTextbookLeaves8HF`. It sets `j1` to
  `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F` applied to `r.vonKanelLemma41Print`, Néron-model
  existence (`ZInQ.Contrib.NeronC.neronModelExists_of_extension t.neronSchemeExtensionExists`),
  `r.faltingsSemistableHeightBC` and the semistable reduction theorem
  (`ZInQ.SSFaltings.semistableReductionThm_of_IF r.semistableReductionThmIF`).
- `HDec.CMBranch.nonCMBranch_of_u_y3c_nos_vk` (`Chain1.lean`): `NonCMBranch` from
  `r : HDec.HSyn.ResearchLeaves3EBU_y3cNOS_vk`, `t : HSyn.TextbookLeavesHFPZ` and the hypotheses
  `DimFinite`, `DimBaseChange`, `ZInQ.H5Neron.ProductModelHeight`, `StableHeightBaseChange`,
  `ProductExists`, `ReverseIsogeny`, `ThetaPointOfFibre`, `HSyn.HeightCopiesAgree`,
  `FibreSimpleNC`, `ModularConstituentNC` and `R20Lower`. The bound on the height of `J₁(N)` is
  `r.j1`, where the original applied `javanpeykarJ1_of_le` to the Javanpeykar row.

The other theorems are the copied conversions between consecutive bundles, the copied
top theorems of the intermediate generations, and the copied theorems that read the bundles.

## Files

Each of `Chain2` to `Chain9` imports the previous file and the source of its copies; `Chain1`
imports its source `NOSNarrowChain`. `Chain1` and `Chain3` also import `VonKanelJ1.LiveBridge`.
Module names in the table are relative to `ZInQKernel.Contrib.OneProof`, except `OneProof.H.…`,
which is relative to `ZInQKernel`.

| File | Imports inside the tree | Content |
|---|---|---|
| `Chain1.lean` | `NOSNarrowChain`, `VonKanelJ1.LiveBridge` | from `NOSNarrowChain.lean`: bundle `ResearchLeaves3EBU_y3cNOS_vk` (field `j1` in place of `r18`) and 5 theorems, down to `nonCMBranch_of_u_y3c_nos_vk` |
| `Chain2.lean` | `Chain1`, `DS965Reroute.Chain1` | from `DS965Reroute/Chain1.lean`: 16 bundles, 13 theorems; `OpenResearchLeaves2`, `5`, `7` (field `j1`) and `GR9.OpenResearchLeaves34` to `21` (field `vonKanelLemma41Print`) with their conversions |
| `Chain3.lean` | `Chain2`, `DS965Reroute.Chain2`, `VonKanelJ1.LiveBridge` | from `DS965Reroute/Chain2.lean`: 9 bundles, 28 theorems; `GR9.OpenResearchLeaves20` to `14`, `9`, `8` with their conversions, the hand-off `GR9.researchLeaves7_of_open8_hf_eb_sf_u_y3c_nos_ds_vk`, and other copied theorems that read the bundles of generations 14 to 3 (among them `GR9.researchLeaves9_of_open14_hf_gm_pz_eb_sf_u_c8_y3c_nos_ds_vk`, `GR9.ss1_ss3_of14NF_hf_gm_pz_eb_sf_u_c8_y3c_nos_ds_vk` and `researchLeaves5_of_open7_pz_eb_u_c8_y3c_nos_ds_vk`) |
| `Chain4.lean` | `Chain3`, `DS965Reroute.Chain3` | from `DS965Reroute/Chain3.lean`: 5 bundles, 5 theorems; the `_y3x6` bundles `60`, `59`, `54`, `36`, `35` and their conversions, down to `GR9.openResearchLeaves34_y3c_of_35EBCFSFU_y3x6_nos_ds_vk` |
| `Chain5.lean` | `Chain4`, `CMjReroute.Chain1` | from `CMjReroute/Chain1.lean`: 4 bundles, 32 theorems; the tops `sixContactMin_of_open4_cm_u_c8_y3c_nos_ds_cmj_vk` to `GR9.sixContactMin_of_open45_pz_eb_sf_u_hm_cm_y3c_nos_ds_cmj_vk`, bundles `OpenResearchLeaves63NOSDSCMJ_vk` to `66DSCMJ_vk` and two conversions |
| `Chain6.lean` | `Chain5`, `CMjReroute.Chain2` | from `CMjReroute/Chain2.lean`: 8 bundles, 8 theorems; `OpenResearchLeaves67DSCMJ_vk` to `74DSCMJ_vk` and their conversions |
| `Chain7.lean` | `Chain6`, `CMjReroute.Chain3` | from `CMjReroute/Chain3.lean`: 7 bundles, 29 theorems; `OpenResearchLeaves75DSCMJ_vk` to `83CMJ_vk` with their conversions, the tops `sixContactMin_of_open82_nos_ds_vp_cmj_vk` to `sixContactMin_of_open104_cmj_vk` |
| `Chain8.lean` | `Chain7`, `OneProof.H.TailZ116` | from `TailZ116.lean`: `OpenResearchLeaves87_vk`, `openResearchLeaves83CMJ_of_OpenResearchLeaves87_vk`, `sixContactMin_of_open109_vk` |
| `Chain9.lean` | `Chain8`, `OneProof.H.TailZ117` | from `TailZ117.lean`: `OpenResearchLeaves88_vk`, `openResearchLeaves87_of_OpenResearchLeaves88_vk`, `sixContactMin_of_open110_vk` |

## How the chain uses it

Outside the directory, two modules import it: `ModuliHolReroute/Chain1.lean` imports `Chain9`, and
`ZInQKernel/Contrib/AllContrib.lean` imports all nine files.

`ModuliHolReroute/Chain1.lean` copies the two bundles and four theorems of `Chain8` and `Chain9`
with the further suffix `_h`, replacing `milneShimuraFamilyPrint` and
`boutotCarayolRepresentabilityPrint` by `moduliMapHolomorphic` in both bundles. Its
`sixContactMin_of_open109_vk_h` calls this directory's `sixContactMin_of_open104_cmj_vk`. The
generation `TailZ118.lean` defines `OpenResearchLeaves89`, with the field `vonKanelLemma41Print`,
and its top `HDec.HSyn.sixContactMin_of_open111` calls `sixContactMin_of_open110_vk_h`. The next
generation, `TailZ119.lean`, defines `OpenResearchLeaves90`, which keeps `vonKanelLemma41Print`, and
its top `HDec.HSyn.sixContactMin_of_open112` calls `sixContactMin_of_open110_vk_h_ab` in the copy
chain `ZInQKernel/OneProof/H/AbProjChain.lean`, whose `sixContactMin_of_open104_cmj_vk_ab` calls
this directory's `sixContactMin_of_open101_cmj_vk` (`Chain7`). At 791a02181,
`ZInQKernel/OneProof/Main.lean` imports `TailZ119` and `ZInQ.OneProof.frozenTarget` reaches
`ZInQ.SixContactMin` through `sixContactMin_of_open112`; so declarations of `Chain1` to `Chain7`
lie on its route, from `sixContactMin_of_open101_cmj_vk` down to `nonCMBranch_of_u_y3c_nos_vk`. No
declaration of `Chain8` or `Chain9` lies on that route: the route uses the `_ab` copies of their
`_h` copies.

## What is assumed and left open

- **The row.** `VonKanelJ1.vonKanelLemma41Print` is a printed statement, not proved anywhere in
  the tree. It is the second of the three bounds of von Känel's Lemma 4.1: for every `N ≥ 1`, every
  stable Faltings height `x` witnessed by a semistable Néron model
  (`VonKanelJ1.IsStableFaltingsHeight`) of `J₁(N)`, the Jacobian over `ℚ` of a model of `X₁(N)`
  characterized by its function field, satisfies `x ≤ 17·10³ N¹²`. `JavanpeykarJ1` asks for the
  weaker `13·10⁶ N¹²`. At 791a02181 the row is the field
  `HDec.HSyn.OpenResearchLeaves90.vonKanelLemma41Print`, a hypothesis of `frozenTarget` through
  its bundle argument `r`, and is listed in `docs/one-proof/OPEN.md`.
- **The bridge's inputs.** `javanpeykarJ1_of_vonKanelLemma41F` identifies
  `IsStableFaltingsHeight J x` with `stableFaltingsHeight J = x` by
  `ZInQ.SSFaltings.isStableFaltingsHeight_iffF`, which takes Néron-model existence
  (`ZInQ.H5Neron.NeronModelExists`), `ZInQ.SSFaltings.FaltingsSemistableHeightBC` and
  `ZInQ.HeightSplit.SemistableReductionThm`. At the hand-off these come from the fields and the
  textbook leaf named above. At 791a02181 none of them is a hypothesis of `frozenTarget`: higher
  theorems of the copied chain fill them.
  - `semistableReductionThmIF` is given by `GR9.ss1_ss3_of14NF_hf_gm_pz_eb_sf_u_c8_y3c_nos_ds_vk`
    (`Chain3`, through `ZInQ.SSFaltings.semistableReductionThmIF_of_raynaud`), which
    `GR9.sixContactMin_of_open20_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk` (`Chain5`) passes down.
  - `neronSchemeExtensionExists`, a textbook field that `TailZ50.lean` replaced by the leaf
    `neronSchemeExtensionDedekind`, is filled in
    `GR9.sixContactMin_of_open45_pz_eb_sf_u_hm_cm_y3c_nos_ds_cmj_vk` (`Chain5`) by
    `HDec.HSyn.openTextbookLeaves13HF_of_open16_P` (`C8Poincare.lean`), through
    `ZInQ.Contrib.GroupLawNeron.neronSchemeExtensionExists_of_dedekind`.
  - `faltingsSemistableHeightBC`, removed by `TailZ93.lean`, is filled in
    `openResearchLeaves66_of_OpenResearchLeaves67_ds_cmj_vk` (`Chain6`) by
    `ZInQ.FaltingsRestate.faltingsSemistableHeightBC_of_faltingsLemma1Print` from
    `faltingsLemma1DVRPrint`, `silverbergZarhinThm35` and `neronSchemeExtensionDedekind`.
  - `TailZ99.lean` removes `neronSchemeExtensionDedekind` and `faltingsLemma1DVRPrint`; the copy
    fills them in `openResearchLeaves72_of_OpenResearchLeaves73_ds_cmj_vk` (`Chain6`) by
    `NeronDVR.neronSchemeExtensionDedekind_proof` and
    `ZInQ.FaltingsRestate.faltingsLemma1DVRPrint_proof`. `TailZ102.lean` replaces
    `silverbergZarhinThm35` by `silverbergZarhinThm34`, and `TailZ117.lean` replaces that by
    `silverbergZarhinThm34Printed`: the copy gets `silverbergZarhinThm35` from
    `SZRaynaud.silverbergZarhinThm35_of_sz34` (in
    `openResearchLeaves75_of_OpenResearchLeaves76_ds_cmj_vk`, `Chain7`), and on the route of
    `frozenTarget` at 791a02181 `silverbergZarhinThm34` comes from the field
    `silverbergZarhinThm34Printed` of `OpenResearchLeaves90` through
    `ZInQ.OneProof.SZ34Printed.silverbergZarhinThm34_of_printed` (in
    `openResearchLeaves87_of_OpenResearchLeaves88_vk_h_ab`,
    `ZInQKernel/OneProof/H/AbProjChain.lean`).
- **The relation to the replaced row.** Von Känel derives Lemma 4.1 from Javanpeykar's Theorem
  1.1.1 together with the index and genus formulas of Diamond-Shurman §3.9; no Lean theorem
  derives either row from the other. Lemma 4.1 covers only the three modular families and does
  not imply Javanpeykar's row, which is why the chain is copied rather than bridged.
- **Everything else.** All other fields and hypotheses of the copied bundles and theorems are as
  in their sources, and the copied docstrings describe the source declarations.

The adversarial reading of the row, made when it still stated all three bounds of Lemma 4.1, and
of its relation to the replaced row (§3 and §5) is
`docs/research/vonkanel-lemma41-readings-1128.md`.
