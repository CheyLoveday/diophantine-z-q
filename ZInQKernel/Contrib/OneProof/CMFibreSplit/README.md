# CMFibreSplit: the CM split of a fibre, from A8's Hom field and matrix units

This directory and its umbrella module `ZInQKernel/Contrib/OneProof/CMFibreSplit.lean` prove
`HDec.CMBranch.CMFibreSplit` (defined in `CMBranch.lean`; manuscript `thm:height`, proof,
L581-586) from six named hypotheses, with no `sorry` and no `axiom`. The statement says: for
moduli data `Y`, `Φ`, `π` satisfying `R1fpProps` and `R2fpProps`, if a fibre `u ∉ contactSet` has
a `ℚ̄`-point over `J(u)` with CM (`¬ NoCMAt Y Φ π u`), there are a number field `L` with
`[L:ℚ] ≤ heightD`, a model `A/L` of the fibre surface (`FibreOver`), an elliptic curve `E/L` whose
geometric endomorphism ring is an order `R` of an imaginary quadratic field `k`, the product
`E² = E × E` and an `L`-isogeny `E² → A`.

`ZInQKernel/OneProof/H/TailZ88.lean` adds `cmFibreSplit` (of type `CMFibreSplit`) to the research
bundle, and `TailZ92.lean` removes it, filling it with
`HDec.CMBranch.FibreSplit.cmFibreSplit_of_liveInputs_nos` (`CMCurveOrderLiveNOS.lean`), which ends
in this directory's `cmFibreSplit_of` and `cmMatrixUnitSplit_of`. `TailZ114.lean` removes
`cmjDegreePrint` without proving it, through the copy chain `CMjReroute/Chain1.lean` to
`Chain4.lean`. In that chain the field `cmFibreSplit` has type
`HDec.CMBranch.CMjReroute.CMFibreSplitBL` and is filled by
`HDec.CMBranch.CMjReroute.cmFibreSplitBL_of_liveInputs_nos` (`CMjReroute/LiveBL.lean`), in the
conversion `HDec.HSyn.openResearchLeaves65_of_OpenResearchLeaves66_ds_vp_cmj`
(`CMjReroute/Chain3.lean`). `TailZ116.lean` builds its generation on that chain's
`OpenResearchLeaves83CMJ` (its `sixContactMin_of_open109` calls `sixContactMin_of_open104_cmj`),
and the later generations build on `TailZ116`; at 682898088 the route from `TailZ118.lean`
(through `ModuliHolReroute/Chain1.lean`) uses the copy
`openResearchLeaves65_of_OpenResearchLeaves66_ds_vp_cmj_vk` (`VonKanelReroute/Chain7.lean`), with
the same filler. So on the route of `frozenTarget` the CM split comes from
`cmFibreSplitBL_of_liveInputs_nos`, which re-runs
the proof of `cmFibreSplit_of` keeping the fibre data (`CMjReroute.cmFibreSplitBL_of`,
`CMjReroute/SplitBL.lean`); `TailZ92`'s conversion stays imported as history. No hypothesis of
`frozenTarget` is a statement of this directory.

Declarations are in the namespace `HDec.CMBranch.FibreSplit`, except the theorems of `Fold.lean`,
which are in `HDec.HSyn` (its structure `CMInputsFS` is in `HDec.CMBranch.FibreSplit`).

## Main results

* `cmFibreSplit_of_leaves` (umbrella module): `CMFibreSplit` from Yu's dichotomy
  (`QMLattice.YuB6Alg`), T6 (`ZInQ.Contrib.OneProof.HomFreeC.HomFreeFiniteC`), G2
  (`G0ModField.FibreCoverExists`), Néron-Ogg-Shafarevich (`PkgI2.NeronOggShafarevich`),
  Raynaud's criterion (`PkgI2.RaynaudCriterionNF`) and the torsion structure
  (`PkgI2.TorsionStructure`). `cmFibreSplit_of_curveOrder` is the same with `CMCurveOrder` as a
  further hypothesis.
* `cmFibreSplit_of` (`Reduction.lean`): `CMFibreSplit` from `YuB6Alg`, `HomFreeFiniteC`,
  `CMHomFieldModel` and `CMMatrixUnitSplit`.
* `CMHomFieldModel`, `cmHomFieldModel_of` (`Reduction.lean`): at every fibre context
  (`G0ModField.FibreCtx Y Φ π u P`) there are a number field `L ⊆ ℚ̄` with `[L:ℚ] ≤ heightD`,
  an abelian variety `A/L`, mutually inverse homomorphisms `A_ℚ̄ ⇄ P.A`, and `End(A) → End(A_ℚ̄)`
  (`G0ModField.KernelField.endBC`) is onto. `cmHomFieldModel_of` proves it from
  `FibreCoverExists`, `HomFreeFiniteC`, `NeronOggShafarevich`, `RaynaudCriterionNF` and
  `TorsionStructure`, with no NoCM and no conjugacy maps (manuscript A8, L540-561, `L = E ⊔ K`).
* `endBC_surjective_of_homField` (`Reduction.lean`): for `K ≤ L`, both finite Galois over `ℚ`, an
  abelian variety `B/K`, and every `σ` fixing `L` acting trivially through
  `G4WeilRes.conjAction K B`, every endomorphism of `(B_L)_ℚ̄` is defined over `L`. `paste_iso`
  gives the pasting isomorphism `(B_L)_ℚ̄ ≅ B ×_K ℚ̄` used there.
* `end0Matrix_of_noncentral` (`Reduction.lean`): under `YuB6Alg` and `HomFreeFiniteC`, if the
  `𝒪`-centralizer of a QM surface `P` over `ℚ̄` contains an endomorphism that is not an
  integer, then `End⁰(P.A) ≅ M₂(ℚ(√d))` for some `d < 0` (`Kd d = ℚ[X]/(X² - d)`). It uses
  `end_eq_iota_of_B` (under `HomFreeFiniteC`, `End⁰ ≅ B` forces `End = ι(𝒪)`) and `central_O`
  (the centre of `𝒪` is `ℤ`).
* `exists_scaledMatrixUnits` (`Curve.lean`): if `ℚ ⊗ M ≅ M₂(k)` and `M → ℚ ⊗ M` is injective,
  `M` contains `n`-scaled matrix units for some `n > 0` (`IsScaledMatrixUnits`).
* `matrixUnit_isogeny` (`Curve.lean`): for an abelian surface `A` over a number field `L`
  (`A.dim = 2`) and `n`-scaled matrix units `f i j` in `End(A)`, `n > 0`, there are an abelian
  variety `E/L` with `dim E = 1`, a closed immersion `i : E → A` and `h : A → E` with
  `i ∘ h = f 0 0` and `h ∘ i = [n]`, a product `Pr = E × E` of dimension 2 and an isogeny
  `Pr → A`. The image `E` comes from Cartier's theorem
  (`ZInQ.Contrib.OneProof.CartierSmooth.cartierSmooth_proof`).
* `CMMatrixUnitSplit` (`Reduction.lean`), `cmMatrixUnitSplit_of` (`Curve.lean`): `CMCurveOrder`
  implies that an abelian surface `A/L` with `End(A) → End(A_Ω)` onto (`Ω` algebraically closed
  and algebraic over `L`) and `End⁰(A_Ω) ≅ M₂(ℚ(√d))`, `d < 0`, has `E`, `E²`, an isogeny
  `E² → A`, and `E` CM by an imaginary quadratic order.
* `CMCurveOrder` (`Curve.lean`), `cmCurveOrder_of` (`CurveOrder.lean`): `CMCurveOrder` states that
  for an abelian surface `A/L` (`A.dim = 2`) with `End⁰(A_Ω) ≅ M₂(ℚ(√d))`, `d < 0`, an elliptic
  curve `E/L` and `i : E → A`, `h : A → E` with `h ∘ i = [n]`, `n > 0`, there is an order `R` of
  an imaginary quadratic field `k` with `IsImagQuadOrder k R` and `IsCMBy E k R`;
  `cmCurveOrder_of` proves it from `HomFreeFiniteC`. Supporting results: `idem_two` (an
  idempotent `ε ≠ 0, 1` of `M₂(K)` has trace 1 and `ε y ε = tr(y ε) ε`), `trEquiv`
  (`End(X_Ω) ≃+* End(X_{Ω'})` for an `L`-isomorphism `Ω ≃ Ω'`) and `conductor_ne_zero_of_mem` (a
  subring of `𝓞_k`, `k` quadratic, containing an element not in `ℚ` has nonzero conductor).
* `HDec.HSyn.sixContactMin_of_open73_cmfs` (`Fold.lean`): `ZInQ.SixContactMin` from
  `OpenResearchLeaves54CMFS`, `OpenTextbookLeaves18` and `OpenAddedLeaves27`. It is
  `CMBranch/Open73.lean`'s `HDec.HSyn.sixContactMin_of_open73_cm` with `cmFibreSplit` supplied by
  `cmFibreSplit_of_leaves` at the open4 generation
  (`HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_cmfs`) and `CMInputsFS` (the four CM leaves
  `FowlerProp27`, `CMjDegree`, `CMPotentialGood`, `CMHeight62`) in place of `CMBranch.CMInputs2`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Reduction.lean` | `CMBranch.Localize`, `OneProof.H.TailF` | `Kd`, `CMHomFieldModel`, `CMMatrixUnitSplit`, `end_eq_iota_of_B`, `central_O`, `end0Matrix_of_noncentral`, `endEquivOfIso`, `end0EquivOfIso`, `paste_iso`, `endBC_surjective_of_homField`, `cmHomFieldModel_of`, `cmFibreSplit_of` |
| `Curve.lean` | `Reduction`, `CartierSmooth`, `Contrib.Dim.IntegralHom` | `IsScaledMatrixUnits`, the composition calculus `cmp` (`cancel_closedImm`, `cancel_surj`), `matrixUnit_isogeny`, `exists_scaledMatrixUnits`, `CMCurveOrder`, `cmMatrixUnitSplit_of` |
| `CurveOrder.lean` | `Curve`, `CMBranch.CoxProof` | `ℚ(√d)` as an imaginary quadratic number field (`numberField_kd`, `isTotallyComplex_kd`, `root_not_rat`), `conductor_ne_zero_of_mem`, `trEquiv`, `idem_two`, `homBC`, `includeRight_injective`, `cmCurveOrder_of` |
| `Fold.lean` | `CMBranch.Open73`, the umbrella `CMFibreSplit` | generated dry run: `CMInputsFS`, `sixContactMin_of_open4_hf_pz_eb_cmfs`, the copies open6 to open48, `OpenResearchLeaves54CMFS`, `openResearchLeaves36EBCF_cm_of_54fs`, `sixContactMin_of_open73_cmfs` |

The umbrella module `ZInQKernel/Contrib/OneProof/CMFibreSplit.lean` imports `Reduction`, `Curve`
and `CurveOrder` and states `cmFibreSplit_of_curveOrder` and `cmFibreSplit_of_leaves`.

Modules outside the directory that import it (`scratch/` aside): the umbrella;
`CMCurveOrder.lean` (the umbrella and `Curve`); `CMjReroute/CMPoint.lean` (`CurveOrder`);
`CMjReroute/MatrixUnitRestrict.lean` (`Curve`); and
`ZInQKernel/Contrib/CloudR2CM/SerreTate/BaseChangeEndTransportProof.lean` (`CurveOrder`,
`Reduction`), which reuses `trEquiv`, `cσ` and `endEquivOfIso`. The umbrella is imported by
`CMCurveOrder.lean` and by `Fold.lean`.

## What the chain uses, and what is assumed

* **The supplier at `TailZ92`.** `cmFibreSplit_of_curveOrder324_R6U_nos`
  (`CMCurveOrderLiveNOS.lean`) is `cmFibreSplit_of` applied to `cmHomFieldModel_of_R6U_nos`, a copy
  of `cmHomFieldModel_of` with `NOSNarrow.NOSForward` and `D2A6.R6U` in place of
  `NeronOggShafarevich` and `RaynaudCriterionNF`, and to
  `cmMatrixUnitSplit_of (cmCurveOrder_of_324 (cmCurveOrder324_of hHF))`.
  `cmFibreSplit_of_liveInputs_nos` derives Yu, T6, G2 and the torsion structure from proved
  statements and six inputs (`NeronSchemeExtensionDedekind`, `SilverbergZarhinThm35`,
  `ElliotWildInertiaTrivial`, `Y3FullThreeRepZ30`, `DeligneCanonicalModelY3EveryPrint`,
  `Y3ToP1j`). Later generations remove all six from the bundles (the "Fields removed" lines of
  `TailZ97`, `TailZ99`, `TailZ102`, `TailZ109` and `TailZ112`; on the copy chain that the route of
  `frozenTarget` follows, `TailZ116` fills `deligneCanonicalModelY3EveryPrint` with
  `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_milne`, and from `TailZ118` on with
  `DelignePSMilne.deligneCanonicalModelY3EveryPrint_of_hol`), and none of them is a hypothesis
  of `frozenTarget`. `docs/one-proof/OPEN.md` lists the statements still open.
* **The supplier on the route of `frozenTarget`.**
  `CMjReroute.cmFibreSplitBL_of_liveInputs_nos` takes the same six inputs and calls
  `CMjReroute.cmFibreSplitBL_of` (in place of `cmFibreSplit_of`) with `cmHomFieldModel_of_R6U_nos`
  and `CMjReroute.cmMatrixUnitSplitBL_of (cmCurveOrder_of_324 (cmCurveOrder324_of hHF))`.
  `cmFibreSplitBL_of` uses `end0Matrix_of_noncentral` and `end0EquivOfIso`;
  `cmMatrixUnitSplitBL_of` uses `CMCurveOrder`, `exists_scaledMatrixUnits` and
  `matrixUnit_restrict` (`CMjReroute/MatrixUnitRestrict.lean`: `matrixUnit_isogeny` with an
  injective restriction of the centre of `End(A)` to `End(E)`); `cmHomFieldModel_of_R6U_nos` uses
  `paste_iso` and `endBC_surjective_of_homField`. `CMCurveOrder.lean`, `CMjReroute/CMPoint.lean`
  and `CMjReroute/Descent.lean` reuse lemmas of `CurveOrder.lean`. Outside the directory,
  `cmFibreSplit_of` and `cmMatrixUnitSplit_of` are called only by `CMCurveOrder/R6U.lean` and
  `CMCurveOrderLiveNOS.lean`, and `cmFibreSplit_of_curveOrder` only by `CMCurveOrder.lean`'s
  `cmFibreSplit_of_curveOrder324`; `cmHomFieldModel_of`, `cmCurveOrder_of` and
  `cmFibreSplit_of_leaves` have no caller outside the directory and `scratch/`.
* **`CMCurveOrder` assumes `A.dim = 2`.** The body without that hypothesis, as stated at commit
  `324f0655a`, is `CMCurveOrder324` in `CMCurveOrder.lean`, proved from `HomFreeFiniteC` by
  `cmCurveOrder324_of`; `cmCurveOrder_of_324` specializes it to `CMCurveOrder`
  (`docs/research/cm-curve-order.md`).
* **Readings.** The CM case is entered through Yu's dichotomy (`YuB6Alg`), not through the
  manuscript's L563-577 (Milne and the Hodge centralizer). `IsCMBy E k R` reads the geometric
  endomorphism ring as `End(E_{AlgebraicClosure L}) ≃+* R`; `cmCurveOrder_of` computes over an
  algebraic closure `Ω` and transports along `trEquiv`.
* **`Fold.lean` is a dry run.** Only scratch files import it, and its bundle
  `OpenResearchLeaves54CMFS` is `CMBranch/Open73.lean`'s `OpenResearchLeaves54CM` without
  `cmFibreSplit`, not a generation of `ZInQKernel/OneProof/H/`.

Research note: `docs/research/cm-fibre-split.md` (the manuscript check of L581-586, the proof
sketches and the intermediate Props). `docs/research/cm-port2.md` describes cm-port2's supplier
`cmFibreSplit_of_liveInputs` (`CMCurveOrderLive.lean`, seven inputs including the NOS field), of
which `CMCurveOrderLiveNOS.lean` is the copy without that field.
