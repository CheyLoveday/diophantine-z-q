# ThetaDirect: algebraic theta-null ratios on the QM curve, with no hypotheses

`gluePieces_of_open4` (`ZInQKernel/OneProof/H/TailK.lean`) builds the piece `thetaPoint`
(`ThetaPointOfFibre`) from `FibreQMPeriod` and the statement
`HDec.HSyn.G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM` (`TailK.lean`, l.310), which it receives
as the binder `hθ : PkgI1.QMHauptmodul → ThetaRatiosAtQM`. `ThetaRatiosAtQM` says: for `τ` in the
upper half-plane with `j_θ(Ω(τ)) = jNum(Ω(τ))/jDen(Ω(τ)) = q ∈ ℚ ∖ {0}`, where `Ω(τ)`
(`PkgI1.Omega`) is the period matrix of the QM lattice `ι(𝒪)(τ, 1)ᵀ` for the maximal order of the
quaternion algebra of discriminant 6, some theta constant `θ_{m₀}(Ω(τ))` is nonzero and every
ratio `θ_m(Ω(τ))/θ_{m₀}(Ω(τ))` is algebraic over `ℚ`. The umbrella module `../ThetaDirect.lean`,
built on this directory, proves `ThetaRatiosAtQM` with no hypotheses. It is the use form of the
universal field `thetaRatiosAlgebraic` (`HDec.HSyn.G0Split.ThetaPt.ThetaRatiosAlgebraic`,
`ZInQKernel/OneProof/H/TailA.lean` l.4372: the same conclusion at every Siegel period matrix of a
uniformization of every `PkgI3.AbVar K` over a number field `K`), whose one reader was
`gluePieces_of_open4` (umbrella docstring). At 583a46e94 no bundle that `frozenTarget` takes, and
no bundle on its route, has that field; the older bundles that keep it are listed below.

`ZInQKernel/OneProof/H/TailZ25.lean` imports the umbrella module
`ZInQKernel/Contrib/OneProof/ThetaDirect.lean`; its `HDec.HSyn.sixContactMin_of_open19` passes
`HDec.ThetaDirect.thetaRatiosAtQM_of_qmHauptmodul` as `hθ` to `sixContactMin_of_open18`. TailZ25
is the lowest generation that can import the umbrella, whose imports reach TailZ24 (TailZ25
docstring), and the copy chains built above it pass the same term. At 583a46e94,
`ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean` l.441) takes the bundles
`HDec.HSyn.OpenResearchLeaves90`, `HDec.HSyn.OpenTextbookLeaves18` and
`HDec.HSyn.OpenAddedLeaves31` and the hypotheses `hRC`, `hCT`, `es24`,
`gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`. It gets `ZInQ.SixContactMin` from
`HDec.HSyn.sixContactMin_of_open112 r t l` (TailZ119, l.216) and pole completeness from
`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus` applied to the five
hypotheses. Following the `sixContactMin_of_*` calls (in `HDec.HSyn` and `HDec.HSyn.GR9`) down
from TailZ119, the route passes through the copy chain `ZInQKernel/OneProof/H/AbProjChain.lean`
(`sixContactMin_of_open110_vk_h_ab`, l.812, down to `sixContactMin_of_open104_cmj_vk_ab`, l.289),
then through `VonKanelReroute/Chain7.lean` (`sixContactMin_of_open101_cmj_vk`, l.1517, down to
`sixContactMin_of_open82_nos_ds_vp_cmj_vk`, l.786), and reaches
`HDec.HSyn.GR9.sixContactMin_of_open19_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk` in
`ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain5.lean` (l.403), which supplies `hθ` as
`HDec.ThetaDirect.thetaRatiosAtQM_of_qmHauptmodul` (l.413). The base of that copy chain,
`HDec.HSyn.sixContactMin_of_open4_cm_u_c8_y3c_nos_ds_cmj_vk` (`Chain5.lean` l.29), builds
`ThetaPointOfFibre` itself by applying `ThetaSplit.thetaPointOfFibre_of_qm_atQM` to a proof of
`FibreQMPeriod` and to `hθ l.qmHauptmodul` (l.90-97), so on this route `hθ` is read there rather
than in TailK's `gluePieces_of_open4`. `VonKanelReroute/README.md` describes that copy chain.
Besides the umbrella, one module outside this directory imports one of its files: at 583a46e94,
`ZInQKernel/Contrib/OneProof/QMHauptmodul/Proved.lean` imports `Valence.lean` and uses
`HDec.ThetaDirect.valenceGS`, and no module imports `QMHauptmodul/Proved.lean`. At 583a46e94,
`docs/one-proof/OPEN.md` names neither `thetaRatiosAlgebraic` nor `QMHauptmodul`.

## Main results

Declarations of this directory are in namespace `HDec.ThetaDirect` unless a prefix is given;
`ThetaGlue`, `ThetaSplit` and `IgusaAlgFinal` stand for `HDec.HSyn.G0Split.ThetaPt.ThetaGlue`,
`HDec.HSyn.G0Split.ThetaPt.ThetaSplit` and `HDec.HSyn.G0Split.ThetaPt.IgusaAlgFinal`.
`ThetaRatiosAtQM` is `ThetaSplit.ThetaRatiosAtQM` (`TailK.lean` l.310), `FibreQMPeriod` is
`HDec.HSyn.G0Split.ThetaPt.FibreQMPeriod` (`TailA.lean` l.4329) and `ThetaPointOfFibre` is
`HDec.HSyn.G0Split.ThetaPointOfFibre`. Declarations from outside the directory are named as their
source files name them.

* `thetaRatiosAtQM_proof : ThetaRatiosAtQM` (`ThetaDirect.lean`), with no hypotheses.
* `thetaRatiosAtQM_of_qmHauptmodul : PkgI1.QMHauptmodul → ThetaRatiosAtQM`: the same theorem in
  the shape of the binder `hθ`; the argument is discarded.
* `thetaPointOfFibre_of_qmPeriod (hQM : FibreQMPeriod) : ThetaPointOfFibre`: missing piece 9 from
  the glue statement `FibreQMPeriod` alone, through `ThetaSplit.thetaPointOfFibre_of_qm_atQM`
  (`TailK.lean` l.334).
* `QMThetaSymmetricAlg` and `qmThetaSymmetricAlg_proof`: for `τ` in the upper half-plane with
  `j_θ(Ω(τ)) = q ∈ ℚ ∖ {0}`, every elementary symmetric function `e_k`, `k ≤ 10`, of the ten
  `θ_m(Ω(τ))⁸` (`m` even), divided by `(Σ_m θ_m(Ω(τ))⁸)^k`, is algebraic.
  `thetaRatiosAtQM_of_symAlg` turns this into `ThetaRatiosAtQM`: each `θ_m⁸/Σθ⁸` is a root of a
  monic polynomial with algebraic coefficients (`mem_of_esymm_mem`).
* `rel1`, `rel2` (`Relations.lean`), with `c1_mem`, `c2_mem`, `c3_mem` (`ThetaDirect.lean`): for
  `Im z > 0`, `ψ₆(Ω(z))·Σθ⁸(Ω(z)) = c₁·∏θ²(Ω(z))` and
  `Σθ⁸(Ω(z))²·χ₁₂(Ω(z)) = c₂·Σθ⁸(Ω(z))⁵ + c₃·∏θ²(Ω(z))²`, with `c1`, `c2`, `c3` algebraic. Here
  `ψ₆ = ThetaGlue.psi6Th` and `χ₁₂ = ThetaGlue.chi12Th` are explicit polynomials in the ten even
  `θ_m²`, and `c1`, `c2`, `c3` are defined by values at the points `τ₂₄` and `√2 + i`.
* `eq_zero_of_nodes` (`Valence.lean`): if `F`, `F₂` are analytic on the upper half-plane, both
  satisfy `Auto m` (exact automorphy of weight `2m` for `Γ*`), `F` vanishes and `F₂` does not
  vanish on a finite set `T` of pairwise `Γ*`-inequivalent points, and `m < 12·|T|`, then
  `F = 0` on the upper half-plane. It uses the valence formula for `Γ*` (`valenceGS`, from
  `valenceFormulaCocompactEq_proof` and `shimizuCovolumeO1_proof`), `ellipticOrderDvd_proof` and
  `ellipticOrderLe6_proof`.
* `autoGS` (`Valence.lean`): for even `w` and `S` with
  `S(M·Ω(z)) = spFactor M (Ω(z))^w · S(Ω(z))` for `M = M4, M6` and all `Im z > 0`, the function
  `GS w S z = S(Ω(z))/((z−3)(z+1))^w` satisfies `Auto w` (`Γ*` is generated as in
  `gammaStarGen_proof`).
* `psi6Th_M4`, `psi6Th_M6`, `chi12Th_M4`, `chi12Th_M6` (`Modular.lean`): for
  `Ω ∈ PkgI1.SiegelH2` and `M = M4, M6`, `ψ₆(M·Ω) = (spFactor M Ω)⁶ · ψ₆(Ω)` and
  `χ₁₂(M·Ω) = (spFactor M Ω)¹² · χ₁₂(Ω)`, from the squared transformation laws `GapTheta.sq4`,
  `GapTheta.sq6` (`ThetaModularityM46.lean`).
* `nodeAlg_om24 : NodeAlg HDec.LeafQCheck.HM.QMSplit.Value24.Om24` and
  `nodeAlg_cm4 : NodeAlg (PkgI1.Omega (√2 + I))` (`Nodes.lean`): at `Ω₂₄ = Ω(τ₂₄)` and at
  `Ω(√2 + i)` some `θ_{m₀}` is nonzero and every `θ_m/θ_{m₀}` is algebraic.
* From the copied modules: `IgusaAlgFinal.igusaAlg_all` (the polynomial identities
  `ThetaGlue.IgusaAlg k`, `3 ≤ k ≤ 9`, each from one kernel evaluation at a Kronecker point),
  `ThetaGlue.igusaThetaSymmetric_of_alg` (from them, `e_k(θ_m⁸) = P_k(ψ₄, ψ₆, χ₁₀, χ₁₂)` for
  `3 ≤ k ≤ 9` at every `Ω` with `IsSiegel Ω`) and `ThetaGlue.thetaEightSquare`
  (`Σθ_m¹⁶ = (Σθ_m⁸)²/4` at every `Ω` with `IsSiegel Ω`).

Proof of `qmThetaSymmetricAlg_proof`: on a rational fibre, write `Σθ⁸ = ρ²` and `∏θ² = ρ⁵ξ`
with `ξ² = q/3779136`. By `rel1` and `rel2`,
`ψ₄, ψ₆, χ₁₀, χ₁₂ = ρ²/4, ρ³c₁ξ, −ρ⁵ξ/2¹⁴, ρ⁶(c₂ + c₃ξ²)`, so weighted homogeneity of `P_k`
(`igusaP_hom`) makes `e_k(θ⁸)/(Σθ⁸)^k` algebraic for `3 ≤ k ≤ 9`; `k = 2` is
`ThetaGlue.thetaEightSquare`, and `k = 0, 1, 10` are direct.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `../ThetaDirect.lean` (umbrella) | `Relations` | `node_vals`, `c1_mem`, `c2_mem`, `c3_mem`, `QMThetaSymmetricAlg`, `igusaP_hom`, `qmThetaSymmetricAlg_proof`, `mem_of_esymm_mem`, `thetaRatiosAtQM_of_symAlg`, the three main theorems |
| `Kron.lean` | `OneProof.H.TailZ19` | namespace `IgusaAlgEval`: polynomial expressions `PE`, `Data.gen_eq_zero` (an identity from one `decide +kernel` evaluation and a coefficient bound), `gen3_eq_zero` to `gen9_eq_zero` |
| `Split.lean` | `OneProof.H.TailZ19` | namespace `…ThetaPt.ThetaSplit`: `thetaEight`, `QMThetaSymmetric`, `thetaRatiosAtQM_of_symmetric`, `qmR`, `QMThetaSymmetricCore`, `esymm_one`, `esymm_ten`, `two_esymm_two`, `ThetaEightSquare`, `QMThetaSymmetricCurve` |
| `Glue.lean` | `Kron`, `Split` | namespace `…ThetaPt.ThetaGlue`: duplication formula `thetaConst_sq_eq`, `thetaEightSquare`, `psi4Th`, `psi6Th`, `chi10Th`, `chi12Th`, `igusaP`, `LinYangThetaCurve`, `IgusaThetaSymmetric`, `IgusaAlg`, `igusaThetaSymmetric_of_alg`, `igusaAlg3` to `igusaAlg9`; namespace `…ThetaPt.IgusaAlgFinal`: `igusaAlg_all`, `thetaRatiosAtQM_of_linYang`, `thetaPointOfFibre_of_linYang` |
| `Analytic.lean` | `Glue` | `thetaConst_omega_analyticAt`: each `θ_m(Ω(τ))` is analytic on the upper half-plane |
| `Valence.lean` | `Analytic`, `ThetaModularityM46`, `ValenceCocompact`, `GammaStarArea` | `valenceGS`, `eq_zero_of_nodes`, `auto_mul`, `auto_sub`, `auto_const_mul`, `auto_pow`, `GS`, `SAuto`, `autoGS` |
| `Nodes.lean` | `Valence` | `NodeAlg`, `nodeAlg_of_sq`, `thetaConst_ne_of_prod`, `nodeAlg_om24`, `nodeAlg_cm4` |
| `Modular.lean` | `Nodes` | the signs and permutations at `M4`, `M6` (by `decide`, `norm_num`), `psi6Th_M4`, `psi6Th_M6`, `chi12Th_M4`, `chi12Th_M6` |
| `Relations.lean` | `Modular` | `auto6`, `auto12`, the nodes `tau4`, `tau24`, `c1`, `c2`, `c3`, `rel1_G`, `rel1`, `rel2_G`, `rel2` |

`Kron.lean`, `Split.lean` and `Glue.lean` are verbatim copies, apart from their import lines, of
modules of an earlier contribution (commit 8e3dbdea) whose Lean modules are not in this tree
(their headers name the source; reference copies are in
`scratch/theta-direct/tf_LinYang{Kron,Split,Glue,Printed}.lean.txt`); `Analytic.lean` copies one
section of the same contribution with the namespace changed.

## What is assumed and what is left open

* The main theorems take no named Prop and no leaf. The directory and the umbrella contain no
  `sorry` and declare no `axiom`; the umbrella's docstring states that `thetaRatiosAtQM_proof`
  uses only `propext`, `Classical.choice` and `Quot.sound`. There is no `#print axioms` file
  here; the printout, run on the contribution's own base, is recorded in
  `docs/research/theta-direct.md` (§1).
* Inputs proved elsewhere in the tree: the valence formula for `Γ*`, elliptic-order divisibility
  and the bound on elliptic orders, the generation of `Γ*`, `GapTheta.thetaModularity_proof` (for
  `G8`, `G20`), the squared theta transformation laws at `M4`, `M6`, the theta values at `Ω₂₄`
  (`CM24.mpoly_theta`) and the factorization of `θ_m(Ω(√2 + i))`.
* `thetaRatiosAtQM_of_qmHauptmodul` ignores its `QMHauptmodul` argument.
  `thetaPointOfFibre_of_qmPeriod` takes `FibreQMPeriod`; at 583a46e94 no module outside this
  directory uses it, and the theorems that build `thetaPoint` (TailK's `gluePieces_of_open4`;
  `Chain5.lean` l.29 on `frozenTarget`'s route) use `ThetaSplit.thetaPointOfFibre_of_qm_atQM` and
  `hθ` instead.
* The universal `ThetaRatiosAlgebraic` is not proved here. At 583a46e94 it remains a field only of
  older bundles off `frozenTarget`'s route: `GluePieces2` (`TailA.lean` l.4908), `GluePieces3`
  (`TailD.lean` l.462), `OpenAddedLeaves2` (`TailE.lean` l.6520), `OpenAddedLeaves3`
  (`TailI.lean` l.152), `OpenAddedLeaves5` (`TailN.lean` l.174), `OpenAddedLeavesQ5` to
  `OpenAddedLeavesQ10` (`TailO.lean` l.2583-2717), `OpenAddedLeaves10` (`TailZ17.lean` l.188)
  and `OpenAddedLeaves11` (`TailZ18.lean` l.1209). `docs/research/theta-fold2.md` (§1.2) gives
  the same list and the eleven bundles from which the field was deleted (`OpenAddedLeaves4`, `6`
  to `9` and `12` to `17`); no TailZ generation's "Fields removed" line names it.
* The copied modules state Props that the main theorems do not assume: `ThetaGlue.LinYangThetaCurve`
  (marked LEAF in `Glue.lean`: Lin–Yang's Example 29 in Igusa's theta expressions, locators
  UNVERIFIED), `ThetaGlue.IgusaThetaSymmetric`, and `ThetaSplit.QMThetaSymmetric`,
  `ThetaSplit.QMThetaSymmetricCore`, `ThetaSplit.QMThetaSymmetricCurve` and
  `ThetaSplit.ThetaEightSquare`. `IgusaAlgFinal.thetaRatiosAtQM_of_linYang` proves
  `ThetaRatiosAtQM` under `LinYangThetaCurve`, and `IgusaAlgFinal.thetaPointOfFibre_of_linYang`
  proves `ThetaPointOfFibre` under `FibreQMPeriod` and `LinYangThetaCurve`. The route of
  `thetaRatiosAtQM_proof` uses instead `ThetaGlue.igusaThetaSymmetric_of_alg` with the proved
  `IgusaAlgFinal.igusaAlg_all`, the proved `ThetaGlue.thetaEightSquare` and
  `qmThetaSymmetricAlg_proof`.
* That `psi4Th`, `psi6Th`, `chi10Th`, `chi12Th` are Igusa's theta expressions for the Siegel
  modular forms of weights 4, 6, 10, 12 is a reading (`Glue.lean` §4: Igusa 1967, locators
  UNVERIFIED); the proofs here use them only as explicit polynomials in the `θ_m`. Only the
  algebraicity of `c1`, `c2`, `c3` is proved; `Relations.lean` gives their values under
  `LinYangThetaCurve` and marks them unchecked.
* The umbrella's docstring places the statement `ThetaRatiosAtQM` in `ThetaDirect/UseForm.lean`;
  that file is not on this checkout, and the statement is in `TailK.lean` (l.310).

Research notes: `docs/research/theta-direct.md` (the method: dimension counts with the valence
formula, the two nodes, the rational fibres; file origins), `docs/research/theta-fold2.md` (how
`hθ` is threaded from `gluePieces_of_open4` to TailZ25), and for the copied modules
`docs/research/theta-split.md`, `docs/research/theta-glue.md` and `docs/research/igusa-alg.md`.
