# EGAProperLimit: the AxiomMath/Stacks files behind EGA IV₃ 8.10.5 (xii)

This directory is a port of 71 Lean files from AxiomMath/Stacks at revision
`c496df0d9beea9deaeabcea8492605f9a0a2313b` (Apache-2.0). `LICENSE` is the upstream license,
`NOTICE.md` records the port changes and `SOURCE_MANIFEST.json` gives each file's source path, raw
URL, SHA-256 and destination. The files are the import closure of four upstream modules, minus the
13 modules already vendored in `ZInQKernel/Contrib/CloudW01Spread/` and two in
`ZInQKernel/Contrib/CloudB3W16Dimension/`, which are imported from there. The four modules give
Stacks 081F on the hypothesis of Chow's lemma, Stacks 0200 (Chow's lemma over a Noetherian base)
from two named inputs, Stacks 01WD (the Segre embedding over any base) and Stacks 01ZQ
(separatedness descends to a finite stage of a limit). Declaration namespaces are upstream's,
mostly `AlgebraicGeometry` and `Stacks.*`.

No file in the directory refers to the chain or to `EGAIV_8_10_5_xii`. The bridge
`ZInQKernel/Contrib/OneProof/EGAIV_8_10_5_xii.lean`, the one module outside the directory that
imports it, combines its results into
`ZInQ.Contrib.EGAProperLimit.egaIV_8_10_5_xii_proof : ZInQ.Contrib.SpreadOut.EGAIV_8_10_5_xii`,
with no hypotheses. The Prop `EGAIV_8_10_5_xii` (`ZInQKernel/Contrib/SpreadOut/Spread.lean`) says:
for a nonempty directed preorder `J : Type`, an inverse system `D : Jᵒᵖ ⥤ Scheme.{0}` of
quasi-compact quasi-separated schemes with affine transition maps and limit cone `c`, and `Xᵢ` over
a stage `D i` that is locally of finite presentation, quasi-compact and quasi-separated, if the
base change of `Xᵢ` to the limit is proper then its base change to some stage `D j` (`j ⟶ i`) is
proper.

The chain uses the proof for the bundle field `egaIV_8_10_5_xii`, a leaf of the H bundles from
before the TailZ generations (it is a field in `ZInQKernel/OneProof/H/TailK.lean` and `TailX.lean`;
no TailZ file lists it under "Fields added"). `ZInQKernel/OneProof/H/TailZ45.lean` imports the
bridge, lists the field under "Fields removed", leaves it out of the successor bundle
`OpenAddedLeaves19`, and fills it in `HDec.HSyn.openAddedLeaves18_of_OpenAddedLeaves19`. Besides
the bridge, `egaIV_8_10_5_xii_proof` appears in five modules, all in namespace `HDec.HSyn` except
the last. `TailZ45.lean`, `TailZ52.lean` (`openAddedLeaves18_of_OpenAddedLeaves22`),
`ZInQKernel/OneProof/H/PicZeroCharZeroCopy.lean` (`openAddedLeaves18_of_OpenAddedLeaves22_pz`) and
`ZInQKernel/OneProof/H/C8Chain.lean` (`openAddedLeaves18_of_OpenAddedLeaves22_pz_c8`,
`openAddedLeaves18_hm`) fill the field of their bundles with that term; of these four, only
`TailZ45.lean` imports the bridge directly, and the other three reach it through their imports.
`ZInQKernel/Contrib/OneProof/NeronDedekind.lean` imports the bridge and passes the proof, with
`EGAIV_8_8_2_ii_proof` and `EGAIV_17_7_8_ii_proof`, to
`ZInQ.Contrib.SpreadOut.exists_grpObj_descend`, which spreads a smooth proper group scheme over the
limit out to a smooth proper group scheme over a stage, by an isomorphism of group schemes. At
37abc100c, `ZInQKernel/OneProof/Main.lean` imports `TailZ118`; `TailZ45` and `NeronDedekind` are in
its import closure; and `EGAIV_8_10_5_xii` is not among the hypotheses of
`ZInQ.OneProof.frozenTarget` (it is no field of `OpenResearchLeaves89`, `OpenTextbookLeaves18` or
`OpenAddedLeaves31`) and is not listed in `docs/one-proof/OPEN.md`.

## Main results

* `AlgebraicGeometry.exists_isProper_baseChange_of_isLimit_of_hasChowModification`
  (`ProperLimitStage/Basic.lean`), Stacks 081F given Chow: let `D : I ⥤ Scheme` be cofiltered and
  essentially small with affine transition maps and limit cone `c`, and `f₀ : X₀ ⟶ Y₀` a morphism
  over `D.obj i₀`, with `D.obj i₀`, `X₀` and `Y₀` quasi-compact and quasi-separated, `f₀` locally
  of finite type and proper after base change to the limit. Given
  `hchow : HasChowModification f₀.left`, some `hi : i ⟶ i₀` makes the base change of `f₀` to
  `D.obj i` proper.
* `AlgebraicGeometry.HasChowModification f` (`Limits/ChowLemma.lean`) is the conclusion of Chow's
  lemma for `f : X ⟶ S`: some `n`, a proper surjective `π : X' ⟶ X` and an immersion
  `i : X' ⟶ StacksProjectiveSpace n S` with `π ≫ f = i ≫ (ℙⁿ_S ↘ S)`.
  `HasChowModification.of_isPullback` passes it from `f` to its base change `f'` along any
  `g : S' ⟶ S`, given a cartesian square; `HasChowModification.of_isClosedImmersion` passes it from
  `g : Y ⟶ S` to `j ≫ g` for a closed immersion `j : X ⟶ Y`.
* `AlgebraicGeometry.nonempty_chowModification` (`Limits/ChowLemmaNoetherian0200.lean`), Stacks
  0200 from two named inputs: for `S` Noetherian with `HasAffineProjectiveImmersions S` (every
  affine `Y` locally of finite type over `S` immerses into some `ℙⁿ_S` over `S`) and
  `HasSegreEmbeddings S` (each `ℙⁿ_S ×_S ℙᵐ_S` closed-immerses into some `ℙᴺ_S` over `S`), every
  separated, quasi-compact `f : X ⟶ S` locally of finite type has a `ChowModification f`: a Chow
  modification that is an isomorphism over a dense open of `X`.
  `hasAffineProjectiveImmersions_of_isAffine` proves the first input for affine `S`, and
  `hasChowModification_of_hasSegreEmbeddings` is the resulting `HasChowModification f` for `S`
  affine and Noetherian and `f` as above, taking only `HasSegreEmbeddings S`.
* `Stacks.AlgebraicGeometry.SegreProdIso.exists_segreEmbedding` (`SegreProdIso/Main.lean`), Stacks
  01WD: for every scheme `S`, a closed immersion `ℙⁿ_S ×_S ℙᵐ_S ⟶ ℙ^{nm+n+m}_S` over `S`
  (written with `projectiveSpaceOver`). The same file proves that the Segre projection is an
  isomorphism (`isIso_segreProd`) and gives the absolute embedding (`absoluteSegre`).
* `AlgebraicGeometry.exists_isSeparated_baseChange_of_isLimit`
  (`Limits/DescendingMorphisms/Diagonal.lean`), Stacks 01ZQ: in the setting of the first item,
  without the finite-type hypothesis and without `hchow`, if the base change of `f₀` to the limit
  is separated then so is its base change to some stage `i ⟶ i₀`.
* `AlgebraicGeometry.isProper_of_comp_surjective` (`ProperLimitStage/Basic.lean`), the properness
  half of Stacks 03GN: for `f : X ⟶ Y` surjective and `g : Y ⟶ S` separated and locally of finite
  type, if `f ≫ g` is universally closed then `g` is proper.

## How the bridge uses them

`EGAIV_8_10_5_xii.lean` follows its module docstring; its own declarations are in the namespace
`ZInQ.Contrib.EGAProperLimit`. It makes `Xᵢ` separated at a stage `j₁` (01ZQ), takes the disjoint
union `Y₀ ⟶ D j₁` of a finite affine open cover (`exists_affine_surjective_flat`), and proves
`HasChowModification` over the affine `Y₀` (`hasChowModification_of_isAffine`: descend to a
finitely generated `ℤ`-subalgebra of `Γ(Y₀)`, apply `hasChowModification_of_hasSegreEmbeddings`
with the bridge's `hasSegreEmbeddings`, which is 01WD in the form `HasSegreEmbeddings S`, and base
change back). It then applies `exists_isProper_baseChange_of_isLimit_of_hasChowModification` to
`Z ×_{D j₁} Y₀ ⟶ Y₀` and descends universal closedness along the surjective flat quasi-compact
`Y₀ ×_{D j₁} D j ⟶ D j` with Mathlib's flat descent. It restates the upstream
`AlgebraicGeometry.overPullbackObjTransitionIso` (`Limits/EventuallyProperOverLimit.lean`, not
vendored) as `transitionIso`.

## Files

Paths below `StacksFrontier/AlgebraicGeometry/` are written from there.

| File | Content |
|---|---|
| `StacksCore/RingTheory/Spectrum/Prime/Topology.lean` | topology of the prime spectrum, a supplement to Mathlib's |
| `StacksFrontier/RingTheory/GradedAlgebra/Proj/Defs.lean` | graded primes of a graded ring with a homogeneous unit of positive degree |
| `StacksFrontier/RingTheory/HomogeneousLocalization/`: `BaseAlgebra`, `DegreeZero` (imports only), `DegreeZero/Construction`, `DegreeZero/AtPrime`, `DegreeZero/Finiteness` | the base algebra structure on a homogeneous localization; degree-zero localization of a graded ring and module, at a point of `D₊(f)`, and its finiteness |
| `StacksFrontier/RingTheory/Module/Localization/Exactness.lean` | exactness of the sheaf sequence of a standard cover |
| `StacksFrontier/Topology/Dimension/CounterexampleCodimension.lean` | a Noetherian space with an irreducible closed subset of infinite codimension (imported by `Properties/GenericPoints.lean`) |
| `StacksFrontier/Algebra/Category/ModuleCat/`: `Presheaf/Tensor`, `Sheaf/Algebras`, `Sheaf/SheafificationTensor`, `Sheaf/TensorSheafificationComparison`, `Sheaf/ToposPushforwardModules/HasSheafComposeForget` | tensor products of presheaves of modules, bilinear maps and their extension along local bijections, sheafification commutes with tensor products (used by `Constructions/ProjTwist.lean`) |
| `ProjectiveSpectrum/Topology`, `ProjShared/RelevantCover`, `ProjShared/MapDomain` | the topology of `Proj`, its relevant basic opens, the open on which a graded ring homomorphism induces a morphism of projective spectra |
| `Constructions/ProjBasicOpen`, `ProjLocalizedRingMap`, `ProjModuleRestriction`, `ProjStructureSheaf`, `ProjTwist` | standard opens of `Proj`, restriction maps of localizations and of graded modules, the sheaf of a graded module, twists |
| `Constructions/ProjectiveSpace` | `projectiveSpaceOver n S` |
| `ProjTwistChain/MY`, `ProjMapData/Basic` | the morphism of projective spectra induced by a graded ring homomorphism, on standard opens (Tag 01MY part (2)), and its uniqueness |
| `ProjTwistCompare/BaseMap`, `SectionValue`, `Twist` | points, fibres and sections of that morphism, and its comparison maps on twists |
| `RelativeProj/Basic`, `RelativeProj/Local`, `RelativeProjChain/EventualSurjective` | quasi-coherent graded algebras over a base, the local charts of relative `Proj`, graded homomorphisms surjective in all large degrees |
| `Limits/ProjectiveSpace`, `Limits/AffineIntoProjective` | `ProjectiveSpaceZ n` and `StacksProjectiveSpace n S` (upstream `ProjectiveSpace`, renamed); the standard affine chart |
| `Morphisms/PseudoCoherentFrom` | closed immersions into affine space over the base |
| `Morphisms/Closure/SchemeTheoreticallyDense`, `Morphisms/Closure/ImmersionImage`, `SchemeTheoreticImage/Reduced`, `LimitMorphismAt/Dominant` | scheme-theoretically dense opens; scheme-theoretic images of immersions and of reduced schemes; density and rigidity of images |
| `Properties/GenericPoints` | affine neighbourhoods of the generic points of irreducible components |
| `ChowNoetherian/DenseAffineCover`, `Dominance`, `Gluing`, `RelativeProduct` | a finite affine cover with dense intersection, dominance of a dense chart, gluing the proper charts, finite fibre products of relative projective spaces |
| `Limits/ChowLemma` | `HasChowModification` and its stability lemmas |
| `Limits/ChowLemmaNoetherian0200` | `ChowModification`, the two inputs, Stacks 0200 from them (`nonempty_chowModification`) |
| `Segre/Basic` | 01WD reduced to a monomorphism `ℙⁿ_ℤ ×_{Spec ℤ} ℙᵐ_ℤ ⟶ ℙᴺ_ℤ` of the integral models |
| `SegreEmbedding/`: `SegreRing`, `SegrePresentation`, `SegreCharts`, `SegreChartRing`, `PolyChart`, `ProjPoly`, `Reduction`, `TerminalPullback`, `SegreClosedImmersion` | the Segre product ring and its presentation, its standard charts, `Proj` of a polynomial ring, the reduction to the absolute case, the closed immersion from the Segre presentation |
| `SegreProjection/`: `Substitution`, `Projections`, `Handover`; `SegreGlue/`: `Overlap`, `Minor`, `Glue`, `Product` | the substitution homomorphisms and partial Segre projections, glued into the projection to the product |
| `SegreChartProduct/`: `Ring`, `Covers`, `TargetCover`, `Prod`; `SegreProdIso/`: `AwayGeom`, `ChartPullback`, `Main` | the chart ring as a tensor product, the covers on both sides, the Segre projection as an isomorphism; Stacks 01WD (`exists_segreEmbedding`) |
| `Limits/DescendingMorphisms/Diagonal` | diagonals in an over category; Stacks 01ZQ (`exists_isSeparated_baseChange_of_isLimit`) |
| `ProperLimitStage/Basic` | Stacks 03GN (properness half) and Stacks 081F given Chow |

## Assumptions, and what is not here

The vendored theorems take named hypotheses: `hchow : HasChowModification f₀.left` in the 081F
theorem, `HasAffineProjectiveImmersions S` and `HasSegreEmbeddings S` in
`nonempty_chowModification`. The directory proves the first input over an affine base and proves
01WD; the bridge supplies `hchow` for the base change to the affine `Y₀`. So
`egaIV_8_10_5_xii_proof` keeps none of them.

Not here: Chow's lemma over a quasi-compact quasi-separated base (Stacks 0202) and the absolute
Noetherian approximation it needs, and upstream's own proof of 081F
(`Limits/EventuallyProperOverLimit.lean`). Some vendored docstrings cite upstream modules that are
not vendored (for example `Segre/ChartSurjective.lean` and `ProperLimitStage/NoetherianChow.lean`);
those references are to the upstream repository.

The 71 files contain no `sorry` and declare no `axiom`. `NOTICE.md` lists the port changes: import
paths remapped, `set_option maxSynthPendingDepth 3` in each file (upstream sets it in its
lakefile), and four names renamed against `ZInQKernel/Contrib/CloudW07JacobiansCurves/`
(`StacksProjectiveSpace`, `isSchemeTheoreticallyDominant_toImage_stacks`, `val_algebraMap_stacks`,
`val_fromZeroRingHom_stacks`). Another contribution that needs the same upstream files has to
import these copies; two copies of one module cannot share an environment.

The Prop is stated for directed preorders `J : Type` and schemes in `Scheme.{0}`, while the
vendored theorems are universe-polymorphic over cofiltered index categories. The docstring of
`EGAIV_8_10_5_xii` in `Spread.lean` cites EGA IV₃ 8.10.5 (xii) and Stacks 081F and marks both
locators UNVERIFIED; what is proved is the Prop as stated there.

`NOTICE.md`, the bridge's module docstring and `docs/research/ega-limit.md` count 73 vendored
files. `NOTICE.md` explains the difference from the 71 here: two modules of the closure,
`StacksFrontier/RingTheory/MinimalPrimes/Reduced.lean` and
`StacksFrontier/AlgebraicGeometry/Limits/ReducedInducedSubscheme.lean`, are imported from
`ZInQKernel/Contrib/CloudB3W16Dimension/` instead. The research note records the route, the
vendoring, the name clashes and the axiom check (`propext`, `Classical.choice`, `Quot.sound`). It
names the field's bundle `OpenAddedLeaves17` (`TailZ34.lean`); `TailZ44.lean` replaced that bundle
by `OpenAddedLeaves18`, which keeps the field, and `TailZ45.lean` removes it from there.
`docs/research/spread-out.md` records the spreading-out results that take `EGAIV_8_10_5_xii` as a
hypothesis.
