# CMCurveOrder: the CM curve order without the surface hypothesis, and the CM fibre split

The umbrella module `ZInQKernel/Contrib/OneProof/CMCurveOrder.lean` proves the step of the
manuscript's CM paragraph at `thm:height`, proof, L582-586: an elliptic isogeny factor `E` of an
abelian variety `A` over a number field, with geometric endomorphism algebra `M₂(ℚ(√d))` and
`d < 0`, has as geometric endomorphism ring an order of an imaginary quadratic field. The
statement, `CMCurveOrder324`, is the body of `CMCurveOrder` at commit `324f0655a`, before the
hypothesis `A.dim = 2` was added to it, and its proof uses only T6
(`ZInQ.Contrib.OneProof.HomFreeC.HomFreeFiniteC`). From it the module derives
`CMBranch.CMFibreSplit`, the glue for a CM fibre (A8 and L583-586) that was the research bundle
field `cmFibreSplit`. `R6U.lean` derives the same split on the good-reduction route through the
proper full-level-three model, and `Fold.lean` is a generated copy of the open77 CM route with the
split discharged.

The only module outside the directory that imports one of its modules is
`CMCurveOrderLive.lean`, which imports `R6U.lean` (`scratch/` excluded); the umbrella is imported
only by `R6U.lean` and `Fold.lean`. The chain reaches the directory through
`CMCurveOrderLiveNOS.lean`, which imports `CMCurveOrderLive.lean` and is imported by
`OneProof/H/TailZ92.lean` and `CMjReroute/LiveBL.lean`. `TailZ92` removes the bundle field
`cmFibreSplit` and fills it with `cmFibreSplit_of_liveInputs_nos` (`CMCurveOrderLiveNOS.lean`);
the copy chains `DS965Reroute/Chain4.lean` and `VpDualMerge/Chain.lean` fill it the same way.
From `TailZ114` on, the route under `Main.lean` (with `TailZ116` folding onto the copy chain's
bundle `HDec.HSyn.OpenResearchLeaves83CMJ`) fills the field in `CMjReroute/Chain3.lean` with
`HDec.CMBranch.CMjReroute.cmFibreSplitBL_of_liveInputs_nos` (`CMjReroute/LiveBL.lean`, imported by
`CMjReroute/Chain1.lean`); at 682898088 the route reaches the same filler in the copy
`openResearchLeaves65_of_OpenResearchLeaves66_ds_vp_cmj_vk` (`VonKanelReroute/Chain7.lean`). Both
suppliers get the curve order as `cmCurveOrder_of_324 (cmCurveOrder324_of hHF)`.

All declarations below are in the namespace `HDec.CMBranch.FibreSplit` unless a prefix is given.

## Main results

- **`CMCurveOrder324`** (definition, umbrella). For a number field `L`, an abelian variety `A/L`,
  an algebraically closed algebraic extension `Ω` of `L` and `d < 0` with
  `End⁰(A_Ω) ≃ₐ[ℚ] M₂(Kd d)` (`Kd d` is `ℚ(√d)`, the `AdjoinRoot` of `X² - d`): every `E/L` of
  dimension 1 with `i : E → A`, `h : A → E` and the composite `E → A → E` equal to `[n]`, `n > 0`,
  has `End(E_{L̄}) ≅ R` for some order `R` of an imaginary quadratic field `k`
  (`IsImagQuadOrder k R ∧ IsCMBy E k R`). Nothing is assumed about the dimension of `A`.
- **`cmCurveOrder324_of`** (umbrella) proves `CMCurveOrder324` from `hHF : HomFreeFiniteC`. Over
  `Ω`, `ε = (1/n) i h` is an idempotent of `M₂(k)`. It is nonzero, and it is not `1`: otherwise
  `g ↦ h g i` would embed `End(A_Ω)`, of rank 8, in `End(E_Ω)`, of rank at most 4 by T6 (the
  private lemma `reverse_split_impossible`). The trace on its corner gives an injective ring map
  `End(E_Ω) → k` with integral image (T6 again) containing a nonzero integer multiple of `√d`, so
  the image has nonzero conductor. The isomorphism `Ω ≃ₐ[L] AlgebraicClosure L` carries the result
  to `E_{L̄}`.
- **`cmCurveOrder_of_324`** (umbrella): `CMCurveOrder324 → CMCurveOrder`, where `CMCurveOrder`
  (`CMFibreSplit/Curve.lean`) is the same statement with the hypothesis `A.dim = 2`.
- **`cmFibreSplit_of_curveOrder324`** (umbrella) proves `CMBranch.CMFibreSplit` from Yu's
  dichotomy `QMLattice.YuB6Alg`, T6, the fibre cover `G0ModField.FibreCoverExists` (G2),
  `PkgI2.NeronOggShafarevich`, `PkgI2.RaynaudCriterionNF` and `PkgI2.TorsionStructure`, through
  `cmFibreSplit_of_curveOrder` of `CMFibreSplit.lean`. Its only reader is `Fold.lean`.
- **`cmHomFieldModel_of_R6U`** (`R6U.lean`) proves `CMHomFieldModel` (A8's Hom field, L540-561)
  from `G0ModField.FibreCoverExists`, `HomFreeFiniteC`, `PkgI2.NeronOggShafarevich`,
  `D2A6.R6U` and `PkgI2.TorsionStructure`. Good reduction outside `T u` comes from the integral
  model, through `HDec.G0ModField.KernelField.good_of_QML3U` (`D2A6Wrap.lean`, which reads the
  second component of `D2A6.R6U`) with `HDec.D2A6.T324_subset_T u`; `PkgI2.RaynaudCriterionNF`
  is not a hypothesis. `HDec.D2A6.R6U` is `SZRaynaud.RaynaudWildNF ∧ Y3RouteA.Y3FullThreeRepZ30`
  (`D2A6Wrap.lean`).
- **`cmFibreSplit_of_curveOrder324_R6U`** (`R6U.lean`) proves `CMBranch.CMFibreSplit` from
  `QMLattice.YuB6Alg`, `HomFreeFiniteC`, `G0ModField.FibreCoverExists`,
  `PkgI2.NeronOggShafarevich`, `D2A6.R6U` and `PkgI2.TorsionStructure`, by `cmFibreSplit_of`
  with `cmHomFieldModel_of_R6U` and the matrix-unit split `cmMatrixUnitSplit_of` applied to
  `cmCurveOrder_of_324 (cmCurveOrder324_of hHF)`.
- **`HDec.HSyn.sixContactMin_of_open78_cm`** (`Fold.lean`) proves `ZInQ.SixContactMin` from
  `HDec.HSyn.OpenResearchLeaves59CMFS` (the open77 CM research bundle without `cmFibreSplit`, 30
  fields), `OpenTextbookLeaves18` and `OpenAddedLeaves27`. It goes through 30 generated theorems
  `..._cmorder` (open4 to open48, in `HDec.HSyn` and `HDec.HSyn.GR9`) that take the four remaining
  CM inputs as one argument `CMInputsOrder` (`fowlerProp27`, `cmjDegree`, `cmPotentialGood`,
  `cmHeight62`); at open4, `HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_cmorder` supplies the split
  by `cmFibreSplit_of_curveOrder324`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `../CMCurveOrder.lean` (umbrella) | `CMFibreSplit`, `CMFibreSplit.Curve` | `CMCurveOrder324`, `reverse_split_impossible` (private), `cmCurveOrder324_of`, `cmCurveOrder_of_324`, `cmFibreSplit_of_curveOrder324` |
| `R6U.lean` | `CMBranch`, `CMCurveOrder`, `D2A6Wrap` | `cmHomFieldModel_of_R6U`, `cmFibreSplit_of_curveOrder324_R6U` |
| `Fold.lean` | `CMCurveOrder`, `CMFoldRebase.Open77` | generated by `scratch/cm-curve-order/gen_fold.py`: `CMInputsOrder`, the `..._cmorder` chain, `HDec.HSyn.OpenResearchLeaves59CMFS`, `HDec.HSyn.openResearchLeaves56_cm_of_59CMFS`, `HDec.HSyn.sixContactMin_of_open78_cm` |

None of the three modules contains `sorry` or declares an `axiom`.

## Assumptions and what is left open

- **The order statement.** `cmCurveOrder324_of` takes only T6. On the chain's routes T6 is
  `HomFreeC.homFreeFiniteC hU hM`, from `uniformizationLeafAll_proof` and
  `ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof` (`CMCurveOrderLiveNOS.lean`,
  `CMjReroute/LiveBL.lean`); `Main.lean` lists `HomFreeC.HomFreeFiniteC` as proved.
- **The split.** The split theorems take Yu's dichotomy, T6, G2, Néron-Ogg-Shafarevich, torsion
  structure and `PkgI2.RaynaudCriterionNF` or `D2A6.R6U` as named hypotheses. The chain's
  suppliers derive them from proved statements and six research inputs. Each input was removed
  as a bundle field by a later generation, and the route under `Main.lean` repeats those
  conversions in the copy chain `CMjReroute/Chain2.lean` and `Chain3.lean`:
  - `NeronSchemeExtensionDedekind`: removed by `TailZ99`, filled by its proof
    `NeronDVR.neronSchemeExtensionDedekind_proof`.
  - `ElliotWildInertiaTrivial`: removed by `TailZ97`, filled by `SZRaynaud.elliot_of_sz33` from
    the leaf `silverbergZarhinThm33`, which `TailZ100` removes and fills by its proof
    `SZRaynaud.silverbergZarhinThm33_proof`.
  - `SilverbergZarhinThm35`: removed by `TailZ102`, filled by
    `SZRaynaud.silverbergZarhinThm35_of_sz34` from the leaf `silverbergZarhinThm34`; `TailZ117`
    fills that leaf by `ZInQ.OneProof.SZ34Printed.silverbergZarhinThm34_of_printed` from the leaf
    `silverbergZarhinThm34Printed`.
  - `Y3FullThreeRepZ30`: removed by `TailZ109`; after `TailZ110` and `TailZ111` it is filled by
    `Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud` from the leaves
    `buzzardXDV15Lit`, `milneProp207At3`, `milneTorsionCount`, `buzzardLemma22Full5`,
    `milneThm125Pts`, `milneZeroPreservingHomLN`, `egaIV1757SmoothNormal`,
    `raynaudLNM119Normal` and `milneProp207At5`.
  - `DeligneCanonicalModelY3EveryPrint`: removed by `TailZ112` (filled there by
    `DelignePS.deligneCanonicalModelY3EveryPrint_of_prints`); on the route under `Main.lean`,
    `TailZ116` fills it by `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne` from the
    leaves `voightQMComplexModuliPrint`, `boutotCarayolPolarizationPrint`,
    `boutotCarayolRepresentabilityPrint`, `milneShimuraFamilyPrint` and
    `milneCanonicalModelPrint`; `TailZ118` replaces the third and fourth by `moduliMapHolomorphic`,
    and its route fills the field by `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol`
    (`ModuliHolReroute/Chain1.lean`).
  - `Y3ToP1j`: removed by `TailZ99`, filled by `Y3P1j.y3ToP1j_of_printed_moduli` from
    `y3FullThreeRepZ30` and `deligneCanonicalModelY3EveryPrint`.

  The statements still open are the hypotheses of `ZInQ.OneProof.frozenTarget`, listed in
  `docs/one-proof/OPEN.md`.
- **The NOS hypothesis.** `R6U.lean`'s theorems take `PkgI2.NeronOggShafarevich`.
  `CMCurveOrderLiveNOS.lean` copies them as `cmHomFieldModel_of_R6U_nos` and
  `cmFibreSplit_of_curveOrder324_R6U_nos`, which take the forward implication
  `NOSNarrow.NOSForward` in its place; the suppliers pass its proof `NOSNarrow.nosForward_proof`,
  and the chain uses the copies. Outside `R6U.lean` the originals are read only by
  `cmFibreSplit_of_liveInputs` in `CMCurveOrderLive.lean`, which no chain module calls.
- **`Fold.lean`** is imported only from `scratch/`. Its bundle `OpenResearchLeaves59CMFS` belongs
  to the open77 route; the chain removed `cmFibreSplit` through `TailZ92` instead. Later
  generations removed the four fields of `CMInputsOrder`: `TailZ94` replaces `fowlerProp27` by the
  open leaf `fowlerProp27PrintCanonical` (`HDec.CMBranch.FowlerBridges.fowlerProp27_of_canonical`);
  `TailZ96` fills `cmPotentialGood` by
  `HDec.CMSerreTate.cmPotentialGood_of_neronSchemeExtensionDedekind`, whose input `TailZ99`
  proves; `TailZ98` replaces `cmjDegree` by the leaf `cmjDegreePrint`
  (`HDec.CMBranch.CMjBridges.cmjDegree_of_print_closed`), which `TailZ114` removes by the
  `CMjReroute` copy chain without proving it; `TailZ115` fills `cmHeight62` by its proof
  `ZInQ.Contrib.CMHeight62Full.cmHeight62_unconditional`.
- **Readings.** The dichotomy comes from the chain's Yu supplier, not from the Hodge-centralizer
  argument the manuscript gives at L564-577; `docs/research/cm-curve-order.md` records this
  difference (Known issues) and the proof sketch of the order statement (Manuscript check and
  proof). `docs/research/cm-port2.md` records the R6U route, its suppliers and the manuscript
  check of L529-530, L557-561 and L814-818.
