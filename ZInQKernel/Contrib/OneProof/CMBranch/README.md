# CMBranch: the manuscript's CM fibres and the case split of the six-contact estimate

The original base of the H chain, `HSyn.sixContactMin_of_open4_hf_pz_eb`, proves
`ZInQ.SixContactMin` through NoCM (`G0FibreSimple.FibreComTrivial`): no point over `J(u)` carries
complex multiplication. The manuscript instead splits the two cases at L578-580 and treats CM fibres
in their own paragraph (diophantine_zq.tex L581-631). This directory, together with the umbrella
module `ZInQKernel/Contrib/OneProof/CMBranch.lean` outside it, formalizes that route. For a CM fibre
it produces `GlueAssembly.CMOutput h_F(A)`, the `Or.inr` disjunct of `GlueAssembly.GlueOutputs`. For
fibres without CM it reuses the chain's non-CM proof, localized so that NoCM becomes the hypothesis
`NoCMAt Y Φ π u`. Copies of the chain's one-step theorems then carry this base up the H chain in
place of the original one.

The chain uses it. `ZInQKernel/OneProof/H/CMTopLive.lean` imports it through `CMBranchUC8.lean`
(which imports `Open4.lean`) and `CMBranch2.lean` (which imports `R5Prune.lean`, hence `Top2.lean`,
and `CoxProof.lean`). Its base `HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm` replaces the live
chain's base `HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8` (`OneProof/H/C8Chain.lean`) and calls
`CMBranch.reducedCMPeriod_of_leaves`, `CMBranch.coxProperLattice_proof` and
`CMBranch.heightAdditivityUpper_of_t35`. `ZInQKernel/OneProof/H/CMR5.lean` also calls
`CMBranch.cmBranchOut_of` and `CMBranch.sixContactMin_of_branches`. `OneProof/H/TailZ88.lean`
imports both modules through `CMOpen.lean` (`CMOpen` imports `CMR5`, which reaches `CMTopLive`
through `CMR5_2` and `CMR5_1`), and `OneProof/Main.lean` reaches `TailZ88.lean` through the later
`TailZ` generations. No module of `ZInQKernel/` imports `Top.lean`. From `TailZ114.lean` on, the
top runs through the generated copy chain `Contrib/OneProof/CMjReroute/Chain1.lean` to
`Chain4.lean`, which replaces `CMBranch.cmBranchOut_of` by `CMBranch.CMjReroute.cmBranchOut_of_bl`
and still calls `CMBranch.reducedCMPeriod_of_leaves`, `CMBranch.coxProperLattice_proof`,
`CMBranch.heightAdditivityUpper_of_t35`, `CMBranch.sixContactMin_of_branches`,
`CMBranch.fibreSimpleNC_of_pieces_hf` and `HSyn.modularConstituentNC_of_field_hf_pz`.

Declarations of `CMBranch.lean`, `NonCM.lean`, `ReducedPeriod.lean`, `PeriodLattice.lean`,
`CoxProof.lean` (with the subnamespace `CoxCore`), the structures `CMInputs` (`Top.lean`) and
`CMInputs2` (`Top2.lean`), `FibreCtxNC` (`Localize.lean`) and the end of `HeightAdd.lean` live in
`HDec.CMBranch`; the start of `HeightAdd.lean` lives in `HDec.ZInQ.Metrization.CMB2`. `Arith.lean`
uses the root namespace `CMBranch`. The `sixContactMin_…` theorems of `Open4.lean`, `Top.lean`,
`Top2.lean`, the `R5Prune` files and `Open73.lean` live in `HDec.HSyn`. The copied declarations of
`Localize.lean` and the `R5Prune` files keep the namespaces of their originals (`HDec.HSyn` and its
subnamespaces, `HDec.G0ModField`, `HDec.LTLocal`, `HDec.QMSplit.Moduli`, `LeafQM.AV` and others).

## Main results

* **The CM arithmetic** (`Arith.lean`, pure Mathlib). `summand62_eq_archSummand`: for `Im τ > 0` the
  summand `−(1/12) log(|Δ(τ)| (Im τ)⁶)` of [cmheight, Eq. (6.2)], with `Δ = (2π)¹² η²⁴`, equals
  `−log 2π + π y/6 − ½ log y − 2 Σ_{n≥1} log|1 − e^{2πinτ}|` (L601-604). `neg_tsum_log_le`: for
  `Im τ > 0`, `−Σ_{n≥1} log|1 − qⁿ| ≤ ρ/(1 − ρ)²` with `ρ = e^{−2π Im τ}`. `archSummand_le`: for
  `√3/2 ≤ Im τ` the summand is at most `π Im τ/6 + 1` (L605-611). `bcm_of_fowler`:
  `s ≤ 2D² e^{21000 D²}` gives `π s/12 + 1 ≤ D² 3^{21000 D²} + 1` (L611-612).
* **`h_F(E) ≤ B_cm`** (`CMBranch.faltingsHeight_le_bcm`). For an elliptic curve `E/L` with
  `End(E_{L̄}) ≅ R`, `R` an imaginary quadratic order, and `[L:ℚ] ≤ heightD`, the Faltings height is
  at most `heightBcm`. Hypotheses: `StableHeightFinite`, `FowlerProp27`, `CMjDegree`,
  `CMPotentialGood`, `CMHeight62`, `ReducedCMPeriod`.
* **The CM output** (`CMBranch.cmOutput_of`). From `h_F(E) ≤ B_cm`, a product `Pr ≅ E × E` of
  dimension 2, an isogeny `Pr → A` and `[L:ℚ] ≤ heightD`, it proves
  `GlueAssembly.CMOutput (faltingsHeight A)`, under `StableHeightFinite`, `HeightAdditivityUpper`,
  `R19_GaudronRemond` and `R20Lower`. `le_heightCcm_of_cmOutput` turns any `CMOutput hA` into
  `hA ≤ heightCcm`.
* **The branches and the case split.** `CMBranch.cmBranchOut_of` proves the CM interface
  `CMBranchOut` from `StableHeightFinite`, `DimBaseChange`, `ThetaPazuki`, `CMFibreSplit`,
  `FowlerProp27`, `CMjDegree`, `CMPotentialGood`, `CMHeight62`, `ReducedCMPeriod`,
  `HeightAdditivityUpper`, `R19_GaudronRemond` and `R20Lower`. `CMBranch.nonCMBranch_of`
  (`NonCM.lean`) proves `NonCMBranch` from the bundles `HSyn.ResearchLeaves3EB` and
  `HSyn.TextbookLeavesHFPZ`, the chain's `DimFinite`, `DimBaseChange`, `ProductModelHeight`,
  `StableHeightBaseChange`, `ProductExists`, `ReverseIsogeny`, `ThetaPointOfFibre`,
  `HeightCopiesAgree`, `R20Lower`, and `FibreSimpleNC` and `ModularConstituentNC` (the two Props
  restricted to fibres with `NoCMAt u`). `CMBranch.glueOutputs_of_branches` proves
  `GlueAssembly.GlueOutputs Mult.S_mul` from both interfaces and a moduli datum `(Y, Φ, π)` with
  `R1fpProps`, `R2fpProps` and a point over every value, by cases on `NoCMAt Y Φ π u`;
  `CMBranch.sixContactMin_of_branches` then gives `ZInQ.SixContactMin`.
* **NoCM localized.** `CMBranch.fibreSimpleNC_of_pieces_hf` proves `FibreSimpleNC` from Yu's
  `QMLattice.YuB6Alg` and four `G0FibreSimple` pieces, with NoCM replaced by `NoCMAt u`.
  `HSyn.modularConstituentNC_of_field_hf_pz` (`Localize.lean`) proves `ModularConstituentNC` from
  `TextbookLeavesHFPZ`, `G0ModField.FibreCoverExists`, `G0ModField.KernelField.KernelFieldExistsNC`,
  `G0ModField.UnramifiedSup` and `HSyn.G0AssembleMod.AfterG7NC`: the chain's own path, copied over
  the context `CMBranch.FibreCtxNC Y Φ π u P := G0ModField.FibreCtx Y Φ π u P ∧ NoCMAt Y Φ π u`.
* **Two glue Props proved.** `CMBranch.reducedCMPeriod_of_leaves` (`PeriodLattice.lean`) proves
  `ReducedCMPeriod` (for `E/K` with CM by `R`, a period `τ` at every `σ` with
  `√3/2 ≤ Im τ ≤ √|orderDisc R|/2`) from `ZInQ.LeafPush2.UniformizationExists` (T35),
  `HomUnify.HomLatticeCorr`, `ZInQ.LeafPush2.T11b_Rigidity` and `CMBranch.CoxProperLattice`.
  `CMBranch.coxProperLattice_proof` (`CoxProof.lean`) proves `CoxProperLattice` with no hypothesis.
  `CMBranch.heightAdditivityUpper_of_t35` (`HeightAdd.lean`) proves `HeightAdditivityUpper`,
  `h_F(A × Z) ≤ h_F(A) + h_F(Z)`, from T35 alone.
* **Top-level theorems.** `HSyn.sixContactMin_of_open4_cm` (`Open4.lean`) proves `SixContactMin`
  from the inputs of `sixContactMin_of_open4_hf_pz_eb` (the bundles `OpenResearchLeaves2EB`,
  `OpenTextbookLeaves4HFPZ`, `OpenAddedLeaves4PZ`, `OpenGlue4`, with `R20Lower`, `YuB6Alg` and a
  theta-ratio hypothesis) and the seven CM Props `CMFibreSplit`, `FowlerProp27`, `CMjDegree`,
  `CMPotentialGood`, `CMHeight62`, `ReducedCMPeriod`, `HeightAdditivityUpper`, without NoCM.
  `HSyn.sixContactMin_of_open67_cm` (`Top.lean`, over `CMBranch.CMInputs`, seven fields) and
  `HSyn.sixContactMin_of_open72_cm2` (`Top2.lean`, over `CMBranch.CMInputs2`, six fields) are
  copies of `HSyn.sixContactMin_of_open67` (`OneProof/H/TailZ74.lean`) and
  `HSyn.sixContactMin_of_open72` (`TailZ79.lean`) with that base and the extra argument `c`.
  `HSyn.sixContactMin_of_open72_cm2_r5` (`R5Prune.lean`) is the same with the moduli row weakened
  (see below). `HSyn.sixContactMin_of_open73_cm` (`Open73.lean`) proves `SixContactMin` from
  `OpenResearchLeaves54CM`, `OpenTextbookLeaves18` and `OpenAddedLeaves27`, where
  `OpenResearchLeaves54CM` is `OpenResearchLeaves53` without `gonzalezRotgerThm512X6RCF` and with
  `CMFibreSplit`, `FowlerProp27`, `CMjDegree`, `CMPotentialGood` and `CMHeight62` as fields.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `../CMBranch.lean` (umbrella) | `OneProof.H.LPrefix`, `Arith` | `IsImagQuadOrder`, `orderDisc`, `IsCMBy`, `IsPeriodAt`, `NoCMAt`; the leaf and glue Props; `faltingsHeight_le_bcm`, `cmOutput_of`, `cmBranchOut_of`, the case split |
| `Arith.lean` | Mathlib | expansion of the (6.2) summand, q-series bound, `archSummand_le`, `bcm_of_fowler` |
| `NonCM.lean` | `CMBranch`, `OneProof.H.EichlerBoundCopy`, `HomFreeFiniteAlgClosedReroute.Consumers` | `FibreSimpleNC`, `ModularConstituentNC`, `fibreSimpleNC_of_pieces_hf`, `nonCMBranch_of`, `sixContactMin_of_cmBranch` |
| `Localize.lean` | `NonCM` | the chain's path to `ModularConstituent` copied over `FibreCtxNC`; `modularConstituentNC_of_field_hf_pz` |
| `Open4.lean` | `Localize` | `HSyn.sixContactMin_of_open4_cm` |
| `Top.lean` | `Open4`, `OneProof.H.TailZ74` | `CMInputs`; the chain from `open4` to `sixContactMin_of_open67_cm` with the CM base |
| `ReducedPeriod.lean` | `CMBranch` | `latticeMultipliers`, `CMPeriodLattice`, `CoxProperLattice`, `im_le_of_quadratic`, `exists_reduced_basis`, `reducedCMPeriod_of` |
| `PeriodLattice.lean` | `ReducedPeriod`, `OneProof.H.TailF` | `End(A) ≅ latticeMultipliers Λ` (`end_ringEquiv_mult`), `cmPeriodLattice_of`, `reducedCMPeriod_of_leaves` |
| `CoxProof.lean` | `ReducedPeriod` | `CoxCore.discr_order`, `mult_iff_dvd`, `coxProperLattice_proof` |
| `HeightAdd.lean` | `CMBranch`, `OneProof.H.TailI`, `HeightBC.Main` | product lattices and metrizations (namespace `HDec.ZInQ.Metrization.CMB2`), `productMetrization_of_t35`, `heightAdditivityUpper_of_t35` |
| `Top2.lean` | `Open4`, `HeightAdd`, `PeriodLattice`, `OneProof.H.TailZ79` | `CMInputs2`; the chain to `sixContactMin_of_open72_cm2` |
| `R5Prune1.lean`, `R5Prune2.lean`, `R5Prune3.lean`, `R5Prune.lean` | `Top2`, then each the previous | generated `_r5` copies with `R5ptProps` replaced by `True`; `QMSplit.Moduli.gonzalezRotgerX6Ab_r5_of_coarse`; `sixContactMin_of_open72_cm2_r5` |
| `Open73.lean` | `CMBranch2` | `OpenResearchLeaves54CM` and two intermediate bundles; `sixContactMin_of_open73_cm` |

`ZInQKernel/Contrib/OneProof/CMBranch2.lean` (outside the directory) defines `CMBranch.CMInputs3`,
with the five fields `cmFibreSplit`, `fowlerProp27`, `cmjDegree`, `cmPotentialGood` and
`cmHeight62`, which `CMTopLive.lean` takes as its argument `c`. It also defines
`HSyn.sixContactMin_of_open72_cmbranch2`, which calls `sixContactMin_of_open72_cm2_r5` with the
sixth field of `CMInputs2` filled by `coxProperLattice_proof`. `CMBranchUC8.lean` states the CM
branch as `HSyn.sixContactMin_of_open4_cm_u_c8`, over the live bundles `OpenResearchLeaves2EBU` and
`OpenAddedLeaves4PZC8`. Other directories import modules of this one, among them `CMFibreSplit/`,
`CMHeight62/` and `CMFoldRebase/`.

## What is assumed and what is left open

On the routes through `Open73.lean`, `CMBranch2.lean` and `CMTopLive.lean`, the inputs of this
directory that stay hypotheses are the five Props of `CMBranch.CMInputs3` (in `Open73.lean`, fields
of `OpenResearchLeaves54CM`), all stated in `CMBranch.lean`:

1. `FowlerProp27`, printed form of Fowler, *Math. Proc. Cambridge Philos. Soc.* 180 (2026), Prop.
   2.7: for an imaginary quadratic order `R` and `n ≥ 1` with `#Pic(R) ≤ n`,
   `√|orderDisc R| ≤ 2n² exp(21000 n²)`. Readings: `h(Δ) = #Pic(R)`, and `orderDisc R = f² d_k` with
   `f` the conductor; the docstrings mark the Cox theorem numbers for both as unverified.
   `CoxCore.discr_order` proves, for a quadratic field `k` and an order `R = ℤ + ℤθ ⊆ 𝓞_k` with
   `θ ∉ ℚ` and `θ² + bθ + N = 0`, that `b² − 4N = [𝓞_k : R]² d_k`.
2. `CMHeight62`, consequence form of Barquero-Sanchez, Cadwallader, Cannon, Genao and Masri, *Res.
   Number Theory* 3 (2017), Eq. (6.2), stated as the inequality the manuscript uses: for an
   elliptic curve `E/K`, a proper group model of `E_L` over a number field `L ⊇ K`, and for each
   `σ : L → ℂ` a period `τ σ` of `E` at `σ|_K` with positive imaginary part, `h_F^st(E)` is at most
   the average over `σ` of `summand62 (τ σ)`.
3. `CMjDegree`: `#Pic(R) ≤ [L:ℚ]` for an elliptic curve `E/L` with CM by an imaginary quadratic
   order `R` (L586-587); classical, uncited in the manuscript.
4. `CMPotentialGood`: an elliptic curve with CM by an imaginary quadratic order has a proper group
   model over some finite extension (L596-597); classical, uncited in the manuscript.
5. `CMFibreSplit`, glue for the manuscript's step A8 at a CM fibre (L520-562) and the matrix units
   (L583-586): for a moduli datum `(Y, Φ, π)` with `R1fpProps` and `R2fpProps` and `u ∉ contactSet`
   with `¬ NoCMAt Y Φ π u`, a model `A/L` of the fibre (`FibreOver Y Φ π u L A`) with
   `[L:ℚ] ≤ heightD`, an elliptic curve `E/L` with CM by an imaginary quadratic order `R`, a product
   `Pr ≅ E × E` of dimension 2 and an isogeny `Pr → A`. The chain's A8
   (`G0ModField.KernelFieldExists`) goes through `G0ModField.KernelField.ConjMapsNoCM`, so this
   directory proves only its restriction to fibres without CM
   (`G0ModField.KernelField.kernelFieldExistsNC_of_split_hf`, from the chain's leaves);
   `docs/research/cm-branch2.md` §2.3 records that A8 at a CM fibre needs the manuscript's
   Weil-restriction argument.

These five are hypotheses of the directory's theorems. On the chain, later generations fill them.
`TailZ92.lean` derives `cmFibreSplit` from other fields of its bundle
(`CMBranch.FibreSplit.cmFibreSplit_of_liveInputs_nos`, `Contrib/OneProof/CMCurveOrderLiveNOS.lean`).
`TailZ94.lean` derives `fowlerProp27` from the printed leaf `fowlerProp27PrintCanonical`
(`CMBranch.FowlerBridges.fowlerProp27_of_canonical`), which is still open
(`docs/one-proof/OPEN.md`). `TailZ96.lean` derives `cmPotentialGood` from the field
`neronSchemeExtensionDedekind` (`CMSerreTate.cmPotentialGood_of_neronSchemeExtensionDedekind`).
`TailZ98.lean` derives `cmjDegree` from the leaf `cmjDegreePrint`, which `TailZ114.lean` removes by
rerouting its one reader, `faltingsHeight_le_bcm`, through `Contrib/OneProof/CMjReroute/`.
`TailZ115.lean` fills `cmHeight62` with `ZInQ.Contrib.CMHeight62Full.cmHeight62_unconditional`,
which has no hypotheses.

`ReducedCMPeriod` and `HeightAdditivityUpper` are glue in `CMBranch.lean` and fields of `CMInputs`.
`Top2.lean` and `CMTopLive.lean` discharge `HeightAdditivityUpper` from the textbook field `t35` and
`ReducedCMPeriod` from `t35`, `homLatticeCorr`, `t11b` and `CoxProperLattice`. `CoxProperLattice` is
a field of `CMInputs2`; `CMTopLive.lean`, `CMBranch2.lean` and `Open73.lean` fill it with
`coxProperLattice_proof`. On the way, `cmPeriodLattice_of` proves `CMPeriodLattice` from T35,
`HomLatticeCorr` and T11b, and `productMetrization_of_t35` proves
`ZInQ.G0HeightAdd.ProductMetrization` from T35.

The `_r5` declarations of the `R5Prune` files are copies in which the conjunct `R5ptProps`
(González–Rotger Thm 5.12 on points of `X₆`) is replaced by `True`, so the moduli row they assume is
weaker; the field `gonzalezRotgerX6Ab` of `OpenResearchLeaves34EBCF_r5` is filled by
`gonzalezRotgerX6Ab_r5_of_coarse` from `RayClassCFT.ShimuraMainThmIDeligneY3AbU` and
`GRX6AbPrint.X6CoarseModuli`. `Top.lean` keeps the original bundles, so `r5count`,
`cmOptimalEmbedding` and `x6ConicModel` are carried there but unread, and `R5ptProps` stays a
conjunct of the row `r1r2`.

Two docstrings lag the proofs. `NonCM.lean`'s module docstring calls `ModularConstituentNC` an open
glue Prop; `Localize.lean` proves it, and `Open4.lean` uses that proof. The docstring of
`ProductLatticeFacts` (`HeightAdd.lean`) says it is not yet proved; `productLatticeFacts` in the
same file proves it.

Research notes: `docs/research/cm-branch.md` (the CM paragraph, the case split, the localization of
the non-CM chain, known issues in §8) and `docs/research/cm-branch2.md` (the proofs of
`HeightAdditivityUpper` and `ReducedCMPeriod` in §2, `CMFibreSplit` in §2.3, the `R5ptProps` bypass
in §3).
