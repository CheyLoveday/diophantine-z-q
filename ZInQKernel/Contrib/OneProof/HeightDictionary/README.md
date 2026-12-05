# HeightDictionary: the kernel's Faltings height is the printed one

The rows `ZInQ.HeightSplit.BostLowerBound`, `ZInQ.HeightSplit.GaudronRemondThm14`,
`ZInQ.HeightSplit.JavanpeykarBound` and `ZInQ.HeightSplit.PazukiCor13Upper` are stated over the
kernel's `ZInQ.HeightSplit.IsStableFaltingsHeight A x`, whose metric at `τ` is
`torusMetricSq Λ c = |c|² covol(Λ)`, read off an analytic uniformization `Φ : ℂ^g → 𝒢(ℂ)_τ` with
kernel `Λ`. The umbrella module `ZInQKernel/Contrib/OneProof/HeightDictionary.lean` defines a
stable height built from the printed objects, `ZInQ.HeightDict.IsPrintedStableHeight`: the Néron
model over a field of semistable reduction, the lattice `ω = ⋀^g Γ(S, e*Ω¹)` computed from the
stalks of `e*Ω¹`, and the metric `‖η‖²_τ = (i/2)^g ∫_{A_τ(ℂ)} η ∧ η̄` as the mass of an invariant
measure, with no uniformization in the definition. It proves that this height coincides with the
kernel's (under the hypotheses named below) and restates the four rows over it. The three files
prove the steps: the volume of a compact group uniformized by `ℂ^g` (`TorusVolume.lean`), strict
differentiability of holomorphic maps of several variables (`Holomorphic.lean`), and EGA IV 17.2.5
at the stalks (`Conormal.lean`). The directory and the umbrella module contain no `sorry` and
declare no `axiom`.

At 583a46e94 the lattice `ZInQ.HeightDict.printedDetLattice` enters statements that are still open:
two fields of the bundle `HDec.HSyn.OpenResearchLeaves90` (`ZInQKernel/OneProof/H/TailZ119.lean`),
which is the type of the hypothesis `r` of `ZInQ.OneProof.frozenTarget`
(`ZInQKernel/OneProof/Main.lean`), are stated over a height built on it (last section).

## Main results

Namespace `ZInQ.HeightDict` unless stated otherwise.

- **The printed metric** (umbrella). `IsNormalizedBy 𝒢 τ μ η`: for all regular functions
  `f₁, …, f_g` defined at the origin of the generic fibre, with germs in its maximal ideal, and all
  `l` with `η = l · df₁ ∧ ⋯ ∧ df_g`, the image of `μ` under `coordMap 𝒢 τ U s = (f₁, …, f_g)` has
  density `|τ l|²` at the image of the identity relative to Lebesgue measure.
  `IsFaltingsMetricSq 𝒢 τ η r`: every finite left-invariant Borel measure on `A_τ(ℂ)` (analytic
  topology, Borel structure `anBorel`) normalized by `η` has total mass `r`.
- **The printed lattice.** `printedDetLattice 𝒢 g` is the `𝓞_L`-span of the wedges of `g`
  elements of `Conormal.printedOmega 𝒢` in the Hodge line. `printedDetLattice_eq` proves that it
  equals the kernel's `𝒢.detLattice g`.
- **The archimedean dictionary.** `isFaltingsMetricSq_of_metrized`: for a metrized model `M`,
  `IsFaltingsMetricSq M.model τ η (torusMetricSq (M.hodge.periods τ) (M.hodge.coeff τ η))`.
  `exists_isNormalizedBy` (for `η ≠ 0`): a finite left-invariant Borel measure normalized by `η`
  exists. `isFaltingsMetricSq_iff` (for `η ≠ 0`): `IsFaltingsMetricSq M.model τ η r` holds exactly
  when `r` is that `torusMetricSq` value. For an analytic uniformization `Φ`
  (`hΦ : 𝒢.IsAnalyticUniformization τ Λ Φ`), `hasStrictFDerivAt_coordMap`: `coordMap ∘ Φ` is
  strictly differentiable at `0` for any `fᵢ` defined at the origin; `det_fderiv_coordMap`: when
  moreover the germs `fᵢ` lie in the maximal ideal, the determinant of its derivative is
  `𝒢.jacDet Φ f` for the tuple `f` of these germs.
- **The identification.** `isPrintedStableHeight_of`: under
  `ZInQ.DefFaltings.AnalyticUniformizationUnique` and `ZInQ.HeightSplit.UniformizationDim`,
  `IsStableFaltingsHeight A x → IsPrintedStableHeight A x`. `isStableFaltingsHeight_of_printed`:
  the converse, under these two and `ZInQ.HeightSplit.NeronMetrizable`, for `K` a number field.
  `isPrintedStableHeight_iff` combines both, under the same three hypotheses.
- **The rows over the printed height.** `BostLowerBoundPrinted`, `GaudronRemondThm14Printed`,
  `JavanpeykarBoundPrinted` and `PazukiCor13UpperPrinted` are the four rows with
  `IsStableFaltingsHeight` replaced by `IsPrintedStableHeight`. `bostLowerBound_of_printed'` and
  `gaudronRemondThm14_of_printed'` prove the kernel rows from the printed Props under
  `AnalyticUniformizationUnique` and `UniformizationDim`. `bostLowerBound_of_printed`,
  `gaudronRemondThm14_of_printed`, `javanpeykarBound_of_printed` and `pazukiCor13Upper_of_printed`
  prove the kernel rows from the printed Props and the textbook Props
  `BPAnalytic.Uniformization.UniformizationLeafAll` and `AvSplit.MumfordTorsionAlgClosed`, which
  give T35 (`AvSplit.Final.h38`) and through it both uniformization hypotheses.
- **Volume of a uniformized group** (`TorusVolume.lean`, namespace
  `ZInQ.HeightDict.TorusVolume`). `IsUnif Λ Φ`: `Φ : ℂ^g → G` is a continuous surjective
  homomorphism with kernel `Λ`. For `G` Hausdorff and `Λ` a discrete full lattice,
  `IsUnif.torusHomeo` is a homeomorphism `ℂ^g/Λ ≃ₜ G` and `IsUnif.isTopologicalGroup` makes `G` a
  topological group. `volume_eq_of_normalized`: if moreover `μ` is a finite left-invariant Borel
  measure on `G`, `F ∘ Φ` is strictly differentiable at `0` with `ℂ`-linear derivative `D`, and
  `F_* μ` has density `a` at `F(1)`, then `μ(G) = a · |det D|² · covol(Λ)`.
  `piMeasure_normalized`: for such `F` and `D` with `det D ≠ 0`, and `a ≥ 0`, the measure
  `a |det D|² · piMeasure Φ DD` (Lebesgue measure on `DD` pushed forward by `Φ`, where
  `DD ⊇ ball 0 r₀`, `r₀ > 0`, and no point of `DD` differs from a point of that ball by a nonzero
  element of `Λ`) has density `a` at `F(1)`.
- **Holomorphic maps** (`Holomorphic.lean`, namespace `ZInQ.HeightDict.Holomorphic`).
  `continuousAt_fderiv` and `hasStrictFDerivAt`: a map `ℂ^g → E` (`E` a complete normed
  `ℂ`-space) that is `ℂ`-differentiable on an open `U` has `fderiv` continuous on `U` and is
  strictly differentiable at each point of `U`.
- **EGA IV 17.2.5 at the stalks** (`Conormal.lean`, namespace `ZInQ.HeightDict.Conormal`).
  `theta : 𝔪_ξ/𝔪_ξ² → 𝒪_{S,η} ⊗ Ω[𝒪_{𝒢,ξ}/𝓞_L]`, `df ↦ 1 ⊗ df`, is built from Mathlib's
  `kerCotangentToTensor`; `theta'` is its `𝓞_L`-linear form. `printedOmegaAt 𝒢 s` is the image of
  the stalk `𝒪_{S,s} ⊗ Ω[𝒪_{𝒢,e(s)}/𝓞_L]` in the generic fibre. `theta_injective`: `θ` is
  injective. `omegaAt_map`: `θ` maps the kernel's `𝒢.omegaAt s` onto `printedOmegaAt 𝒢 s`.
  `omega_map`: `θ` maps `𝒢.omega` onto `⨅ s, printedOmegaAt 𝒢 s`. `printedOmega_eq`: the
  preimage `printedOmega 𝒢` of that intersection is `𝒢.omega`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `TorusVolume.lean` | none (Mathlib only) | `exists_fundamentalDomain_ball`, `IsUnif`, `IsUnif.torusHomeo`, `IsUnif.isTopologicalGroup`, `piMeasure`, `volume_eq_of_normalized`, `piMeasure_normalized` |
| `Holomorphic.lean` | none (Mathlib only) | `continuousAt_fderiv`, `hasStrictFDerivAt` (each partial derivative as a Cauchy integral) |
| `Conormal.lean` | `ZInQKernel.Contrib.HeightBC.OmegaBC` | `theta`, `theta'`, `printedOmegaAt`, `omegaAt_map`, `theta_injective`, `omega_map`, `printedOmega`, `printedOmega_eq` |
| `../HeightDictionary.lean` (umbrella) | `ZInQKernel.OneProof.H.TailZ4` and the three files above | `anBorel`, `coordMap`, `IsNormalizedBy`, `IsFaltingsMetricSq`, `printedDetLattice`, `IsPrintedStableHeight`, the dictionary theorems, the four printed Props and the kernel rows from them |

Modules under `ZInQKernel/` outside the directory that import it:
`HeightModelM2/GlobalSections.lean` and `HeightModelM3/Theta.lean` import `Conormal.lean`
(`Theta.lean` adds `ZInQ.HeightModelM3.theta_surjective`); `HeightModelM2/GlobalDet.lean`,
`JavanpeykarFix/Basic.lean` and `PrintedStableHeight.lean` import the umbrella module.

## Assumptions, leaves and readings

- **Hypotheses.** The identification takes `AnalyticUniformizationUnique` and `UniformizationDim`
  (the converse also `NeronMetrizable`); the umbrella's docstrings name T35 as their source. The
  four unprimed row theorems (`bostLowerBound_of_printed`, `gaudronRemondThm14_of_printed`,
  `javanpeykarBound_of_printed` and `pazukiCor13Upper_of_printed`) discharge the first two from
  `UniformizationLeafAll` and `MumfordTorsionAlgClosed`.
- **Leaves.** `BostLowerBoundPrinted`, `GaudronRemondThm14Printed`, `JavanpeykarBoundPrinted` and
  `PazukiCor13UpperPrinted` are Props, not proved here. `BostLowerBoundPrinted` uses Deligne's
  normalization `h_D = h_F + (g/2) log π`.
- **Readings.** `docs/research/height-dict.md` §4 lists three: (R1) the stalk of `Ω_{𝒩/S}` at
  `e(s)` is `Ω[𝒪_{𝒩,e(s)}/𝓞_L]`, and the global sections of `e*Ω¹` are the intersection of its
  stalks in the generic fibre; (R2) `A_τ(ℂ)` with its analytic topology is `(𝒢(ℂ)_τ, anTop)`;
  (R3) `(i/2)^g ∫ η ∧ η̄` is the mass of the invariant measure normalized at the identity. On R1,
  `HeightModelM2/GlobalDet.lean` proves `ZInQ.HeightModelM2.globalDetLattice_eq`:
  `globalDetLattice 𝒢 g = printedDetLattice 𝒢 g`, where `globalDetLattice` is the module of
  elements of the Hodge line that are sections of `⋀^g e*Ω¹` near every point. For the sheaf `e*Ω¹`
  built from Mathlib's presheaf of relative differentials,
  `ZInQ.HeightModelM5.printedDetLattice_eq_sheaf` (for `A.dim = g`) proves that the generic germ
  from the global sections of `ε*Ω^g` is injective with image `printedDetLattice`
  (`HeightModelM5/README.md`).
- **No existence clause in the metric.** `IsFaltingsMetricSq` quantifies over normalized measures
  only, so every `r` satisfies it when there is no such measure; `exists_isNormalizedBy` supplies
  one for a metrized model and `η ≠ 0`. `ZInQ.HeightFix.IsPrintedMetricSq`
  (`PrintedStableHeight.lean`) requires the measure to exist, and asks for its density at every
  point instead of invariance. The definition of `ZInQ.HeightFix.IsPrintedStableHeight` uses this
  directory's `anBorel`, `coordMap` and `printedDetLattice`, and `PrintedStableHeight.lean` proves
  its comparison lemmas from `IsNormalizedBy`, `isFaltingsMetricSq_of_metrized`,
  `exists_isNormalizedBy` and `det_fderiv_coordMap` (`docs/research/height-fix.md`, §1).
- **In the chain.** This directory's four printed Props were never bundle fields.
  `ZInQKernel/OneProof/H/TailZ61.lean` removed the fields `bostLowerBound` and
  `gaudronRemondThm14` and added `bostLowerBoundPrinted` and `gaudronRemondThm14Printed`, typed by
  the `ZInQ.HeightFix` Props rather than this directory's; `TailZ68.lean` removed those two and
  added `bostLowerBoundAn` and `gaudronRemondThm14An`. Later, `TailZ108.lean` added
  `gaudronRemondThm14GR1` and `TailZ117.lean` added `gaudronRemondDuke163Bost`; `TailZ119.lean`,
  with its copy chain `H/AbProjChain.lean`, removed `egaIV1757SmoothNormal` and
  `raynaudLNM119Normal` and changed no height field. At 583a46e94, no module under
  `ZInQKernel/OneProof/` names a `ZInQ.HeightDict` declaration, `Main.lean` imports
  `H/TailZ119.lean`, and its import closure contains this directory through
  `PrintedStableHeight.lean` and `JavanpeykarFix/Basic.lean` (whose
  `JavanpeykarFix.javanpeykarBound_of_map` uses `isPrintedStableHeight_of`). The first generation
  whose import closure contains it is `H/TailZ61.lean`, through `PrintedStableHeight.lean`;
  `H/TailZ62.lean` imports `JavanpeykarRebase.lean`, which reaches both. At 583a46e94, the fields
  `gaudronRemondThm14GR1` and `gaudronRemondDuke163Bost` of `OpenResearchLeaves90` are
  stated over `ZInQ.HeightModelM.IsGR1StableHeightOriginal` (`HeightModelM/GR1Height.lean`; see
  `HeightModelM/README.md`), whose lattice is `printedDetLattice` and whose metric
  `ZInQ.R3Residual.IsAnMetricSq` (`AnalyticStableHeight.lean`) is defined on `anBorel`; its field
  `pazukiCor13Upper` is the kernel form `ZInQ.HeightSplit.PazukiCor13Upper`, not
  `PazukiCor13UpperPrinted`.
