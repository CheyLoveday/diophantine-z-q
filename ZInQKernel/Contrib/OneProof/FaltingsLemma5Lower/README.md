# FaltingsLemma5Lower: the lower half of Faltings' Lemma 5

This directory and its umbrella module `ZInQKernel/Contrib/OneProof/FaltingsLemma5Lower.lean`
(namespace `GapHeight`) prove `ZInQ.HeightSplit.FaltingsLemma5Lower`
(`ZInQKernel/OneProof/H/TailY.lean`). The statement: let `φ : A → B` be an isogeny of abelian
varieties over a number field `K`, let `𝒩_A`, `𝒩_B` be semistable Néron models over `𝓞_K` (the
kernel's `GroupModel`), and let `x = h(𝒩_A)`, `y = h(𝒩_B)` be real. Then
`-(½ log deg φ) ≤ x - y`, that is, `h(𝒩_B) ≤ h(𝒩_A) + ½ log deg φ`. The height is the kernel's
`GroupModel.height`, an infimum over metrizations (`ZInQKernel/HDecomp/Faltings/Height.lean`).

The chain uses it. `HDec.HSyn.sixContactMin_of_open11` (`ZInQKernel/OneProof/H/TailZ13.lean`)
takes the base-change lower half `ZInQ.HeightSplit.FaltingsLemma5BCLower` as a hypothesis `hF5`.
`ZInQKernel/OneProof/H/TailZ23.lean` imports the umbrella module, and its
`HDec.HSyn.sixContactMin_of_open17` fills `hF5` with
`ReductSplit.faltingsLemma5BCLower_final GapHeight.faltingsLemma5Lower` (the base-change form,
`ZInQKernel/OneProof/H/TailZ7.lean`). Commit a74c65909 made this replacement: before it, that spot
read the lower half off the field `faltingsLemma5Printed`, of type
`CToPrinted.FaltingsLemma5Printed` (Faltings 1983, Lemma 5, the full identity,
`ZInQKernel/OneProof/H/TailZ19.lean`), through `CToPrinted.faltingsLemma5BCLower_of_printed`, and
the same commit deleted that field from `OpenResearchLeaves14` and the later research bundles. At
ef9db7fa5, `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) goes through
`HDec.HSyn.sixContactMin_of_open111` (`ZInQKernel/OneProof/H/TailZ118.lean`) down to the copy
`HDec.HSyn.GR9.sixContactMin_of_open17_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk`
(`ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain5.lean`), which passes the same term. At
ef9db7fa5, a field of type `CToPrinted.FaltingsLemma5Printed` occurs only in `CToPrintedLeaves`,
`OpenResearchLeaves12` (`TailZ19.lean`) and `OpenResearchLeaves13` (`TailZ22.lean`), and none of
them is a hypothesis of `frozenTarget`.

At ef9db7fa5, the modules outside the directory that import one of its modules are
`ZInQKernel/OneProof/H/TailZ23.lean` (the umbrella) and
`ZInQKernel/Contrib/OneProof/GRUniformQuasiInverse.lean` (`Ker.lean`).

## Main results

* `GapHeight.faltingsLemma5Lower : ZInQ.HeightSplit.FaltingsLemma5Lower` (umbrella module). It
  takes no hypotheses. Of the statement's hypotheses on the two models, the proof uses only that
  `𝒩_B` is a Néron model, through `CToPrinted.exists_extension` (`TailZ19.lean`). It does not use
  the semistability of either model or the Néron property of `𝒩_A`.
* `GapHeight.faltingsLemma5Lower_of` (`Reduction.lean`) proves `FaltingsLemma5Lower` from three
  statements about a homomorphism `f : 𝒩_A.G ⟶ 𝒩_B.G` that extends `φ` on the generic fibres
  (`CToPrinted.ExtendsIsogeny`). Each statement is a `Prop` taken as a hypothesis:
  * `IsogCotBijective`: `f^*` is bijective on the cotangent spaces at the origin of the generic
    fibres (`GapHeight.cotMap`);
  * `IsogPtsSurjective`: `f` is surjective on complex points for every `τ : K →+* ℂ`;
  * `IsogKerCard`: for every `τ`, the kernel of `f` on complex points is finite, of order at most
    `isogDeg φ`.

  `GapHeight.faltingsLemma5Lower_of_cotBijective` (umbrella module) takes only the first.
* All three statements are proved: `GapHeight.isogPtsSurjective` (`Surj.lean`),
  `GapHeight.isogKerCard` (`Ker.lean`) and `GapHeight.isogCotBijective` (`CotFinal.lean`).
* `GapHeight.height_le_of_metrized` (`Assembly.lean`). Take a metrized model `M` of `A` over a
  number field `L`, a group model `𝒩` of `B`, and a homomorphism `f : M.model.G ⟶ 𝒩.G` that is
  bijective on cotangent spaces, surjective on complex points, and has finite complex kernels of
  order at most `d` at every `τ`. Then `𝒩.height ≤ M.hodge.modelHeight + ½ log d`. The
  metrization of `𝒩` has uniformization `Φ ≫ f` and period lattice `isogPeriods`
  (`Φ⁻¹(ker f(ℂ))`). Its index over `Λ_A` is at most the order of the kernel
  (`relIndex_isogPeriods`). `isogHodge` and `modelHeight_isogHodge_le` compare Faltings' formula
  on both sides.
* `GapHeight.covolume_eq_relIndex_mul` (`Lattice.lean`): for an additive Haar measure on a
  finite-dimensional real normed space and full lattices `L₁ ≤ L₂`,
  `covol L₁ = [L₂ : L₁] · covol L₂`. `discreteTopology_of_le_of_relIndex` and
  `isZLattice_of_le`: a superlattice of finite index of a full lattice is a full lattice.
* `GapHeight.tangent_trivial` (`TanFinite.lean`). Let `K` be a field of characteristic `0` and
  `φ : A.X ⟶ B.X` a homomorphism with `φ.left` finite. A tangent vector `v` of `A` at the origin
  (`AtOrigin A v`, a point over `K[ε]`) with `v ≫ φ = 1` is trivial. The proof is Cartier's
  argument on the Artinian ring `Γ(ker φ)`. `KerRing.lean` describes the points of that ring over
  a `K`-algebra as `K`-algebra maps.
* `GapHeight.derivation_eq_zero` (`CotTan.lean`): for an isogeny `φ` over a number field `K` and
  a homomorphism `f` extending it (`CToPrinted.ExtendsIsogeny`), a derivation of `𝒪_{𝒢,ξ}` at the
  origin that kills `𝓞_K` and `f^*` vanishes. `GapHeight.cotMapK_surjective` (`CotFinal.lean`)
  follows from it. `GapHeight.tangentDim` proves the kernel's
  `ZInQ.DefFaltings.HodgeLattice.TangentDim` from `HodgeLattice.tangentDim_of_regular` and the
  proved facts of `ZInQ.Contrib.Dim`. So both cotangent spaces have dimension `dim A = dim B`
  (`finrank_cotK`), and a surjective `f^*` is bijective.
* `GapHeight.kerEquiv` (`Transport.lean`) identifies the complex kernel of `f` with that of `φ`.
  `GapHeight.kerPts_card` (`Ker.lean`) bounds the complex kernel of a finite homomorphism by its
  `K̄`-kernel.

## Files

The file headers number the parts 1 to 13, and the table follows that order.

| File | Imports inside the tree | Content |
|---|---|---|
| `Gen.lean` | `OneProof.H.TailZ19` | the transport lemmas of `ZInQKernel/Contrib/HeightBC/H5GlueMinimal.lean`, copied for models of two different abelian varieties: `genMap`, `cotMap`, `hodgeMap`, `hodgeMap_detLattice`, `jacDet_comp_genMap` |
| `Lattice.lean` | none (Mathlib only) | `covolume_eq_relIndex_mul`, `discreteTopology_of_le_of_relIndex`, `isZLattice_of_le` |
| `Assembly.lean` | `Gen`, `Lattice` | `ptsHom`, `isogPeriods`, `relIndex_isogPeriods`, `isogHodge`, `modelHeight_isogHodge_le`, `height_le_of_metrized` |
| `Reduction.lean` | `Assembly` | `IsogCotBijective`, `IsogPtsSurjective`, `IsogKerCard`, `faltingsLemma5Lower_of` |
| `Transport.lean` | `Reduction` | `theta` (points of a group model with values in a `K`-scheme are points of `A`), `ptsTheta`, `kerEquiv`, `surjective_of_surjective` |
| `Surj.lean` | `Transport` | `lift_pts` (lifting points along a finite surjective morphism), `isogPtsSurjective` |
| `Ker.lean` | `Surj`, `Contrib.AbVarBC.KerUnit` | the kernel scheme `kerSch`, `kerSchEquiv`, `finite_kerSchPts`, `kerSchPts_surj`, `kerPts_card`, `isogKerCard` |
| `CotPts.lean` | `Ker` | points through the local ring at the origin: `ptAt`, `ptAt_injective`, `εMap` |
| `Cot.lean` | `CotPts` | `jA`, `cotK`, `cotMapK` (`f^*` as a `K`-linear map) |
| `CotTan.lean` | `Cot`, `TanFinite` | `derivation_eq_zero` |
| `CotFinal.lean` | `CotTan` | `cotMapK_surjective`, `tangentDim`, `finrank_cotK`, `isogCotBijective` |
| `KerRing.lean` | `Ker` | kernel points over a `K`-algebra `Λ` as `K`-algebra maps out of `Γ(ker φ)`: `ringOf`, `ptOf`, `ringOf_sh'` |
| `TanFinite.lean` | `KerRing` | `tangent_trivial` |
| `../FaltingsLemma5Lower.lean` (umbrella) | `OneProof.H.TailY`, `CotFinal` | `faltingsLemma5Lower_of_cotBijective`, `faltingsLemma5Lower` |

## Assumptions and what is left open

The directory and the umbrella module contain no `sorry` and declare no `axiom`. The research
note records `[propext, Classical.choice, Quot.sound]` as the axioms of
`GapHeight.faltingsLemma5Lower`. The result has no named hypotheses and no leaves. The three
statements of `Reduction.lean` are hypotheses only of the intermediate theorems
`faltingsLemma5Lower_of` and `faltingsLemma5Lower_of_cotBijective`, and all three are proved.

* **Only the lower half.** `FaltingsLemma5Lower` is weaker than the printed identity
  `CToPrinted.FaltingsLemma5Printed`, `h(B) = h(A) + ½ log deg φ - [K:ℚ]⁻¹ log #s*Ω¹_{G/S}`.
  This directory proves neither that identity nor the upper half
  `h(𝒩_A) ≤ h(𝒩_B) + ½ log deg φ`. The section of `TailY.lean` on the lower halves calls them
  "the only half the chain uses".
* **Metrizations.** The proof bounds each metrization of `𝒩_A` by one of `𝒩_B`, and so bounds
  the infimum. It does not use that the height is independent of the metrization, or that a
  metrization exists.
* **The header of `Cot.lean` is stale.** It describes a first version of the cotangent step,
  which used Milne's quasi-inverse `ψ` with `φ ≫ ψ = [d]` (the bundle field
  `milneIsogenyQuasiInverse`). `ZInQKernel/Contrib/OneProof/MilneQuasiInverse/README.md`
  describes a proof of that statement. No declaration in this directory uses it: commit 8391dc2a
  removed the hypothesis, and `tangent_trivial` proves the step from `v ≫ φ = 1` to `v = 1`.
* **Cartier's argument** in `TanFinite.lean` is standard. The research note gives Mumford,
  *Abelian varieties*, §11, and marks the locator unverified.
* `ZInQKernel/Contrib/OneProof/GRUniformQuasiInverse.lean` imports `Ker.lean` and uses
  `GapHeight.finite_kerSchPts` and `GapHeight.kerSchEquiv`.

Research note: `docs/research/faltings5-lower.md`. It covers the method, the three statements
and the replacement in `TailZ23.lean`; its line numbers refer to its base commit 9a100aa7.
