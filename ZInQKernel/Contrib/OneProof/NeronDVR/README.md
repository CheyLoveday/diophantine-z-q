# NeronDVR: Néron models over Dedekind domains by descent from a strict henselization

This directory proves `ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind` with no hypotheses,
as `NeronDVR.neronSchemeExtensionDedekind_proof`. That statement (`MumfordGroupLawNeron.lean`) is
the Lean form of Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.4 Thm. 3: for a Dedekind domain
`D` that is not a field, with fraction field `L`, and an abelian variety `A` over `L`, there is a
smooth, separated, quasi-compact `D`-scheme `N` with `N_L ≅ A` such that every `L`-morphism from
the generic fibre of a smooth `D`-scheme to `A` extends to a `D`-morphism into `N`. The chain uses
it in `ZInQKernel/OneProof/H/TailZ99.lean`: `openResearchLeaves72_of_OpenResearchLeaves73` fills
the field `neronSchemeExtensionDedekind` of `OpenResearchLeaves72` with it and passes it to the
proofs of the fields `r9a` and `r9b`. `RC/ModelTarget/LocalReading.lean` derives
`NeronExt.NeronDVRLocal` from it (`ZInQ.Manuscript.RC.ModelTarget.neronDVRLocal`), and
`FaltingsDVR/FaltingsFinalReduction.lean` and `SZThm33/SemistableComparisonReverse.lean` also
apply it. So does `SZ34Printed.lean`, for the Néron models in
`ZInQ.OneProof.SZ34Printed.silverbergZarhinThm34_of_printed`, which `TailZ117.lean` uses.

The proof follows BLR §6.4 and §6.5. A Néron model exists over a henselian DVR (ported input).
Over a DVR `O`, take it over the strict henselization `P`, spread it to an étale stage `O → R`,
and descend it along `O → R`. Effectivity of the descent datum comes from an invariant Cartier
divisor whose pullback to the model over `P` satisfies the theorem of the square for
translations by points of the identity component. That square identity is proved on the strict
model from the theorem of the cube on the generic fibre and a Picard detection lemma over a DVR.

## Main results

* `NeronDVR.neronSchemeExtensionDedekind_proof : NeronSchemeExtensionDedekind`
  (`RelativeSquare.lean`), as `neronSchemeExtensionDedekind_of_relativeSquare` applied to
  `relativeSquareStrictNeron`.
* `NeronDVR.relativeSquareStrictNeron : RelativeSquareStrictNeron` (`RelativeSquare.lean`). The
  Prop `RelativeSquareStrictNeron` (`RelativeSquareReduction.lean`): let `R` be a henselian DVR
  with separably closed residue field and fraction field `K`, `G` a group object over `Spec R`
  that is a Néron model (`CToPrinted.IsNeronModelOver R K G`) with generic fibre isomorphic to an
  abelian variety `A`, `D` an invertible ideal sheaf on `G` and `L` the class of the dual of `D`.
  For every `R`-point `a` of `G` whose closed point lies in the identity component
  `CToPrinted.idCompSet G`, the pullbacks of `L` along left translation by `a` and by `a⁻¹`
  (`leftTranslationIso G a`, `GroupAmple.lean`) multiply to `L ^ 2` in the Picard group. The
  proof forms `translationSquareClass` on `G ×_R G⁰` (`G⁰` from `exists_identitySubgroup_dvr`).
  It is trivial on the generic fibre (`translationSquareClass_eq_one_over_field`, from
  `H5OriginalDVR.Lane2.AllFieldNativeCube.nativeCubeRelation`) and on the identity slice
  (`map_translationSquareClass_identitySlice`), hence trivial by
  `NeronDVR.GenericFrame.pic_eq_one_of_fractionField_and_section`.
* `NeronDVR.strictHenselizationDescent_of_relativeSquare` (`RelativeSquareReduction.lean`):
  `RelativeSquareStrictNeron → NeronDescentFromStrictHenselization`; with
  `neronSchemeExtensionDedekind_of_relativeSquare` it gives `NeronSchemeExtensionDedekind`.
* `NeronDVR.NeronDescentFromStrictHenselization` (`StrictHenselization.lean`), BLR §6.5 Cor. 3
  for an abelian variety: for a DVR `O` given as a valuation subring of `K`, an extension
  `O → P` satisfying `GapSHPair.IsSHSep` (`P` a strictly henselian DVR, a uniformizer of `O` stays
  irreducible in `P`, separable fraction and residue field extensions), and a Néron model over
  `P` with generic fibre `A_E`, there is a Néron model over `O` with generic fibre `A`.
  `neronSchemeExtensionDedekind_of_strictHenselizationDescent` turns it into
  `NeronSchemeExtensionDedekind`, through `neronSchemeExtensionDVR_of_strictHenselizationDescent`,
  `neronSchemeExtensionDVR_of_valuationSubring` and
  `NeronExtDedekind.neronSchemeExtensionDedekind_of_dvr`.
* `NeronDVR.exists_neron_model_henselian` (`Henselian.lean`): a Néron model over a henselian DVR
  with generic fibre `A`, from the ported henselian existence theorem of
  `CloudR2NeronExistence.Henselian.Main`. `exists_neron_model_strict_henselization` applies it at
  the strict henselization.
* Descent of the model. `neronDescentDatum` (`DescentDatum.lean`) is the descent datum given by
  the mapping property; `neronDescentDatum_groupCompatible` (`GroupDescent.lean`) shows it
  respects the group law. `neron_model_of_compatible_effectivity` (`EffectiveDescent.lean`): for
  a smooth, surjective, quasi-compact `p` with a Cartesian generic-fibre square, it descends a
  Néron model with prescribed generic fibre, given that the datum is effective whenever it is
  group-compatible (`IsGroupCompatible`); it uses `isNeronModelOver_of_fpqc`
  (`MappingDescent.lean`).
* Effectivity. `neronDescentDatum_exists_invariant_affine_open` (`GenericAffine.lean`) gives an
  invariant affine open containing the generic points of the fibres;
  `CategoryTheory.Over.DescentDatum.exists_invariant_effectiveCartier_of_affine_open`
  (`InvariantCartier.lean`) makes its reduced complement an invariant Cartier divisor;
  `effectiveCartier_comap_of_fibre_dense_affine` (`FibreDensityBaseChange.lean`) pulls it back to
  the model over `P`; `exists_affine_nonvanishing_cover_of_relative_square`
  (`IdentitySubgroup.lean`) turns the square identity there into sections of the square of the
  dual line whose affine nonvanishing loci cover that model; and
  `TensorDescent.isEffective_of_invariant_cartierSquare_of_pullback` (`CartierEffectivity.lean`)
  concludes effectivity, through quasi-affine descent
  (`CategoryTheory.Over.DescentDatum.isEffective_of_isQuasiAffine`, `QuasiAffineDescent.lean`).
* Lemmas that modules outside the directory use:
  * `NeronDVR.GenericFrame.pic_eq_one_of_fractionField_and_section` (`RelativePicard.lean`): for
    a smooth geometrically integral `p : X → Y` with a section `j`, `Y` smooth over a DVR with
    uniformizer `π` and `X`, `Y` integral, a Picard class on `X` trivial on the generic fibre
    and along `j` is trivial (used in `DirectWeil/RelativeModelSquare.lean` and
    `SZThm33/PicSpecialization/RelativeDeltaClass.lean`); other `GenericFrame` lemmas are used in
    `SZThm33/PicSpecialization/RelativeConstants.lean` and `ToricFrameGluing.lean`;
  * `NeronDVR.exists_section_in_open_of_strictHenselianDVR` (`GroupAmple.lean`): over a strictly
    henselian DVR, an open of a smooth scheme meeting the special fibre contains the closed
    point of a section (used in `FaltingsDVR/EtaleSections.lean`);
  * the square-class API of `UniversalSquare.lean` and
    `AlgebraicGeometry.Scheme.Pic.subsingleton_spec_localRing` (`LocalPicard.lean`), used in
    `DirectWeil/RelativeModelSquare.lean`;
  * `exists_affine_nonvanishing_cover_of_relative_square` and
    `AlgebraicGeometry.Scheme.isInvertible_vanishingIdeal_compl_of_isAffineOpen`
    (`InvariantCartier.lean`), used in `DirectWeil/RelativeModelPolarization.lean`.

## Files

| File | Content |
|---|---|
| `ValuationBase.lean` | `neronSchemeExtensionDVR_of_valuationSubring`: reduce to DVRs given as valuation subrings |
| `Henselian.lean` | `exists_neron_model_henselian`: Néron models over henselian DVRs |
| `StrictHenselization.lean` | `NeronDescentFromStrictHenselization`; model over the strict henselization; reduction of the Dedekind statement to it |
| `EtaleNeighborhoods.lean` | the stages `NeronSH.Dn` are étale and faithfully flat over `O` and exhaust `P` (`NeronSH.iSup_range_ψa_eq_top`); Cartesian generic-fibre squares |
| `SpreadModel.lean` | spreading a smooth separated quasi-compact model with its generic fibre to a stage of a limit |
| `EtaleStage.lean` | `exists_neron_model_etale_stage_with_strict_model`: a Néron model on an étale stage |
| `MappingDescent.lean` | fpqc descent of the mapping property; `isNeronModelOver_of_fpqc` |
| `DescentDatum.lean` | `neronDescentDatum`; `exists_model_with_generic_fibre` from effectivity |
| `GroupDescent.lean` | `neronDescentDatum_groupCompatible` |
| `EffectiveDescent.lean` | `neron_model_of_effective_descent`, `neron_model_of_compatible_effectivity`; the Prop `EffectiveDescentForDVRGroups` and `neron_model_of_group_effectivity` |
| `StableOpen.lean` | `openCompletion` of a generic-fibre open; invariance under the Néron datum (BLR §6.5, p. 160) |
| `AffineCompletion.lean` | `exists_invariant_quasiAffine_open` containing the fibre-generic points (BLR §6.5, case (b)) |
| `AffinizationDescent.lean` | descent of the affinization of a qcqs scheme with a coaction |
| `QuasiAffineDescent.lean` | `Over.DescentDatum.isEffective_of_isQuasiAffine`: effective fpqc descent of quasi-affine schemes |
| `StableAffine.lean` | `Over.DescentDatum.exists_invariant_affineOpen_between`: invariant affine opens around finite sets |
| `GenericAffine.lean` | `neronDescentDatum_exists_invariant_affine_open` |
| `InvariantComplement.lean` | smooth pullback of the reduced complement of an invariant open |
| `InvariantCartier.lean` | `Over.DescentDatum.exists_invariant_effectiveCartier_of_affine_open` |
| `GenericIntegral.lean` | `isIntegral_of_integral_generic_fibre` for flat schemes over a domain |
| `FibreDensityBaseChange.lean` | flat base change of a fibre-dense Cartier divisor with affine complement |
| `CartierCocycle.lean` | overlap comparisons and the cocycle from a section with Cartier zero locus |
| `SectionDescent.lean` | faithfully flat descent of global sections; `SectionDescent.span_descended_of_isQuasicoherent` |
| `SectionCover.lean` | `Over.DescentDatum.isEffective_of_nonvanishing_cover` from invariant nonvanishing opens |
| `SectionSpanCover.lean` | `Over.DescentDatum.isEffective_of_span_compatible_sections` |
| `ReflectSectionCover.lean` | nonvanishing covers and quasi-affineness after faithfully flat extension |
| `TensorDatum.lean` | tensor coordinates on double and triple overlaps; `TensorDescent.isEffective_of_lineCocycle` |
| `CartierEffectivity.lean` | `TensorDescent.isEffective_of_invariant_cartierSquare` and its `_of_pullback` form |
| `GroupAmple.lean` | `symmetricTranslate`, `leftTranslationIso`; affine nonvanishing covers from symmetric translates (BLR §6.4 Prop. 2); sections over strictly henselian DVRs |
| `IdentitySubgroup.lean` | `exists_identitySubgroup_dvr`; `exists_affine_nonvanishing_cover_of_relative_square` |
| `LocalPicard.lean` | `AlgebraicGeometry.Scheme.Pic.subsingleton_spec_localRing` |
| `RelativePicard.lean` | `GenericFrame`: Picard detection by the generic fibre and a section |
| `UniversalSquare.lean` | `translationSquareClass`, its functoriality, triviality over a field from the cube |
| `RelativeSquareReduction.lean` | `RelativeSquareStrictNeron`; `strictHenselizationDescent_of_relativeSquare`; `neronSchemeExtensionDedekind_of_relativeSquare` |
| `RelativeSquare.lean` | `relativeSquareStrictNeron`; `neronSchemeExtensionDedekind_proof` |

The module `ZInQKernel/Contrib/OneProof/NeronDVR.lean` shares the name but does not import this
directory. It proves the number-field form `GapNeron.NeronSchemeModelExistsDVRNF` from the
hypothesis `ZInQ.Contrib.NeronC.NeronSchemeExtensionExists` (`GapNeron.neronSchemeModelExistsNF`)
and restates consumers of that form; its note is `docs/research/neron-dvr.md`.

## Assumptions and readings

* `neronSchemeExtensionDedekind_proof` and `relativeSquareStrictNeron` take no hypotheses, and no
  file of the directory contains `sorry`. The docstring of `NeronExt.NeronDVRLocal`
  (`NeronSchemeExtensionExists.lean`) records `#print axioms` for the derived local statement as
  `propext`, `Classical.choice`, `Quot.sound`.
* Inputs from outside the directory: Néron existence over henselian DVRs
  (`CloudR2NeronExistence.Henselian.Main`), the theorem of the cube over a field
  (`CMSerreTateSupport/AllFieldNativeCube.lean`), the strict henselization pair `GapSHPair`
  (`StrictHenselizationPair.lean`), the stages `NeronSH.Dn` and their DVR property
  (`NeronBaseChangeStrictHenselization.lean`) and the passage from DVRs to Dedekind domains
  (`NeronDedekind.lean`).
* Reading of the statement: `NeronSchemeExtensionDedekind` has an affine base `Spec D`, renders
  "finite type" as smooth and quasi-compact, asks only for existence of the extension (uniqueness
  is `ZInQ.Contrib.NeronC.pullback_map_injective`) and no group structure. Its docstring marks
  the BLR locators as unverified.
* `EffectiveDescentForDVRGroups` (`EffectiveDescent.lean`, BLR §6.5 Thm. 1 for groups) is a named
  Prop that no file proves; `neron_model_of_group_effectivity` takes it as a hypothesis. The main
  route does not use it: it proves effectivity of the specific Néron datum instead.
* `docs/research/neron-ext.md` §5 proposes the shape of this route as a lead (Néron models over
  henselian DVRs, then descent from the henselization), and an update there records
  `NeronExt.NeronDVRLocal` as derived from `NeronDVR.neronSchemeExtensionDedekind_proof`. No
  research note covers this directory itself.
