# leaf-fold-abproj-1202: the abproj fold (`egaIV1757SmoothNormal`, `raynaudLNM119Normal`)

Fold abproj-fold, 2026-12-02. Base: fork main 00eb8e6b. The fold was first made on b4e9d89c, with base dumps there and
at c05d75ab (byte-identical), and then replayed with the same two scripts on 17a5b91e and on 00eb8e6b, after main
changed records files that the fold also edits. Each replay gives byte-identical Lean files (`AbProjChain.lean`,
`TailZ119.lean`, `Main.lean`) and byte-identical after-check outputs (hash dump, `#discharges`, OpenStatements,
closure); each build reused every module of `Main`'s import closure. The branch is the base plus this fold's commit. This
is model work; a non-author model review reproduced the fold and its checks; no person has reviewed it.

Marks: **VERIFIED** means compiled, or read in a named file.

## 1. Result

**Two research fields leave `ZInQ.OneProof.frozenTarget` and no new leaf enters.**
- The fields are `egaIV1757SmoothNormal` (EGA IV₄ (17.5.7)) and `raynaudLNM119Normal` (Raynaud, LNM 119, Ch. XI).
- The model of `Y₃` over ℤ[1/30] (`y3FullThreeRepZ30`) now comes from the seven printed rows of the moduli chain alone, by `Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final` (`ZInQKernel/Contrib/OneProof/AbelianProjective/Assembly.lean`, on main since #422).
- The count falls from 38 to 36 open hypotheses.

| | top | research bundle | open | headline (H / outside) | strict (H / outside) |
| --- | --- | --- | --- | --- | --- |
| base | `sixContactMin_of_open111` (TailZ118) | `OpenResearchLeaves89` (26 fields) | 38 | 18 LEAF / 20 GLUE (13/16, 5/4) | 29 / 9 (21/8, 8/1) |
| fold | `sixContactMin_of_open112` (TailZ119) | `OpenResearchLeaves90` (24 fields) | 36 | 17 LEAF / 19 GLUE (12/15, 5/4) | 28 / 8 (20/7, 8/1) |

The rows removed are:
- `egaIV1757SmoothNormal`: published, headline LEAF, strict LEAF;
- `raynaudLNM119Normal`: published, GLUE in both counts. It was GLUE because no lawful copy of LNM 119 is known.

The textbook bundle, the added bundle and the nine binders outside the H part are unchanged. `r.carayolThmAFrob`, which pole completeness reads, is still a field.

## 2. The route

The chain read the two fields in one place only: as the arguments `hE` and `hRay` of `Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`.
- `hE` gives normality of the rings of affine opens of the moduli curve.
- `hRay` gives a closed immersion of the universal false elliptic curve into projective space over each affine open.

The abelian-projective route proves the same conclusion, finiteness of the sets in affines for the universal family, without either input:
- On each affine open `U` with domain ring `R`, D1 builds effective Cartier divisors with affine complements.
- D2 and D3 give an invertible sheaf satisfying the fibre condition at every prime: a projective presentation of its cube on the geometric fibre, with finite maps.
- C1 proves that `h⁰` of a power is constant near each prime. It uses Serre vanishing for the finite map, with the twist identification `φ^*O(1) ≅ L³`, and the openness of the perfect locus.
- C2 and C3 turn constant `h⁰` into a projective presentation, then an affine frame cover, over a basic open.
- G glues the local covers into a global affine frame cover of a power of `L`.
- The interface file then derives `FiniteSetsInAffines` and `Y3RouteA.Y3FullThreeRepZ30` from the seven rows.

All eight interface statements (`ZProp`, `D1Prop`, `D2Prop`, `D3Prop`, `C1Prop`, `C2Prop`, `C3Prop`, `GProp`) are proved, with the standard axioms only. The sources are 12 files, 3,182 lines, under `ZInQKernel/Contrib/OneProof/AbelianProjective/`.

## 3. The fold: a copy reroute

**Consumers.** An environment census of the closure of `frozenTarget` found the two fields in exactly four bundles and one reader. This fold's closure check (§4) confirms it.
- The bundles are `OpenResearchLeaves89` (TailZ118), `OpenResearchLeaves88_vk_h` and `OpenResearchLeaves87_vk_h` (`Contrib/OneProof/ModuliHolReroute/Chain1.lean`), and `OpenResearchLeaves83CMJ_vk` (`Contrib/OneProof/VonKanelReroute/Chain7.lean`).
- The reader is `openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk` (Chain7). It hands over to `OpenResearchLeaves80CMJ_vk`, whose field `y3FullThreeRepZ30` carries neither row.
- Nothing in the closure produces either field.

**Copies.** `ZInQKernel/OneProof/H/AbProjChain.lean` copies the three lower carrying bundles and the six theorems between them on the live chain, each with the suffix `_ab`, in its original namespace:
- `OpenResearchLeaves83CMJ_vk_ab`, `openResearchLeaves80_of_OpenResearchLeaves83_cmj_vk_ab`, `sixContactMin_of_open104_cmj_vk_ab`;
- `OpenResearchLeaves87_vk_h_ab`, `openResearchLeaves83CMJ_of_OpenResearchLeaves87_vk_h_ab`, `sixContactMin_of_open109_vk_h_ab`;
- `OpenResearchLeaves88_vk_h_ab`, `openResearchLeaves87_of_OpenResearchLeaves88_vk_h_ab`, `sixContactMin_of_open110_vk_h_ab`.

The copies change in four ways:
- The two fields and their docstrings are dropped from the three bundles.
- The two pass-through lines are dropped from the conversions.
- In the reader, the one call site
  `y3FullThreeRepZ30 := …SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud n.buzzardXDV15Lit … n.egaIV1757SmoothNormal n.raynaudLNM119Normal n.milneProp207At5`
  becomes
  `y3FullThreeRepZ30 := _root_.Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj_final n.buzzardXDV15Lit n.milneProp207At3 n.milneTorsionCount n.buzzardLemma22Full5 n.milneThm125Pts n.milneZeroPreservingHomLN n.milneProp207At5`,
  with the same order and `hE`, `hRay` dropped.
- `sixContactMin_of_open104_cmj_vk_ab` hands over to the original `sixContactMin_of_open101_cmj_vk`.

Names are changed only in code. The docstrings and comments of the copied blocks are verbatim, each block names its source in its `-- copied from` lines, and the originals are unchanged.

**New generation.** `ZInQKernel/OneProof/H/TailZ119.lean` has three declarations:
- `OpenResearchLeaves90`: `OpenResearchLeaves89` without the two fields, 24 fields with docstrings verbatim;
- `openResearchLeaves88_vk_h_ab_of_OpenResearchLeaves90`, which passes the fields through;
- `sixContactMin_of_open112`, the new top.

It imports `AbelianProjective.Assembly` directly. `ZInQKernel/OneProof/Main.lean` changes in three places, plus a docstring paragraph:
- the import `TailZ118` becomes `TailZ119`;
- the binder `(r : HDec.HSyn.OpenResearchLeaves89)` becomes `OpenResearchLeaves90`;
- the call `sixContactMin_of_open111` becomes `sixContactMin_of_open112`.

`frozenTarget` keeps its twelve binders in the same order.

**Generator.** The generator is `scratch/abproj-fold/gen_abproj_fold.py`; autofold.py is not used.
- It reads only six named files: `ZInQKernel/OneProof/H/TailZ118.lean`, `ZInQKernel/Contrib/OneProof/ModuliHolReroute/Chain1.lean`, `ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain7.lean`, `ZInQKernel/OneProof/Main.lean`, `docs/one-proof/kinds.tsv` and `docs/one-proof/claims.tsv`.
- The list was found from import headers (`Main` → `TailZ118` → `ModuliHolReroute/Chain1` → `VonKanelReroute/Chain9` → `Chain8` → `Chain7`) and from the census. There is no glob and no directory listing.
- Every block is located by its exact header line, asserted unique.
- Every drop and substitution asserts its exact count: each field group, each pass-through line, the reader's call site, each Main.lean substitution and each kinds row. claims.tsv has no row for either field, which is also asserted.
- After generation it asserts that no code in the copies names the two fields, `EGAIV17_5_7`, `RaynaudLNM119Normal` or `y3FullThreeRepZ30_of_printed_raynaud`, and that no copied name is left unsuffixed.

The record edits are made by `scratch/abproj-fold/records_abproj_fold.py`, also with asserted substitutions on named files.

## 4. Checks (VERIFIED; outputs in `scratch/abproj-fold/`)

- **Build:** `lake build ZInQKernel.OneProof.Main ZInQKernel.OneProof.Discharges` succeeds.
- **Axioms:** `#print axioms ZInQ.OneProof.frozenTarget` is `[propext, Classical.choice, Quot.sound]`. Its type, as `DumpCompact.lean` prints it, takes `r : HDec.HSyn.OpenResearchLeaves90`.
- **Hash guard** (`scratch/one-proof/DumpCompact.lean`, then `cmp_hashes.py`):
  - before 25613 constants, after 25739; only before 0; only after 126;
  - the new constants are 94 in `ZInQKernel.OneProof.H.AbProjChain` and 32 in `ZInQKernel.OneProof.H.TailZ119`;
  - exactly one constant changed: `ZInQ.OneProof.frozenTarget`;
  - the two dumps (25,613 and 25,739 lines) are kept with the fold's hand-off and not committed; `cmp_hashes-detail.txt`
    lists every new constant.
- **Closure** (`FoldCheck.lean`, 346,659 constants):
  - absent: `SmoothNormal.EGAIV17_5_7`, `SmoothNormal.RaynaudLNM119Normal`, `SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`, `locProjNormal_of_raynaud`, `isNormalNoeth_of_B1`, the four old carrying bundles, and `sorryAx`;
  - present: `y3FullThreeRepZ30_of_printed_abproj_final`, the eight interface proofs, the new bundles and copies, and `OpenResearchLeaves80CMJ_vk` with `sixContactMin_of_open101_cmj_vk`.
- **OpenStatements:** 38 before, 36 after.
- **render_open:** `render_open.py`, then `render_open.py --check` with a site hygiene file. The check reports "ok: 36 open hypotheses, all classified; 4 generated files up to date".
- **`#discharges`** (`scratch/contrib-kit/DischargesTest.lean`, before and after):
  - the summary goes from 38 to 36 open hypotheses;
  - read with the bundle label `OpenResearchLeaves89` as `OpenResearchLeaves90`, the only other differences are the 14 DISCHARGES entries of the two removed fields, and the summary counts (26593 → 26804 theorems checked, 689 → 675 discharge one);
  - those 14 entries are the self-matches of seven older bundles that still carry them: `83CMJ`, `83CMJ_vk`, `84CMJ`, `87_vk`, `87_vk_h`, `88_vk` and `88_vk_h`;
  - the copies in `OneProof/H` add no line.

  As for every bypass or reroute, the two fields cannot show as DISCHARGED, since no theorem has their types. The closure check and the count show them gone. The PR is not add-only, so the automatic discharge check is out of scope; this output and the hash guard are the evidence.
- **Generated files:** no `sorry`, `admit` or `native_decide`. The word "admits" occurs in copied docstrings.
- **Base notes:**
  - the committed `open-statements.json` differed from the base regeneration in one docstring, `vonKanelLemma41Print`, narrowed by #363;
  - the committed `DischargesTest-output.txt` differed only in the theorems-checked count (26597 against 26593 here).

## 5. Size

| file | lines | kind |
| --- | --- | --- |
| `ZInQKernel/OneProof/H/AbProjChain.lean` | 817 | generated copy, 3 bundles and 6 theorems |
| `ZInQKernel/OneProof/H/TailZ119.lean` | 223 | generated: new generation, conversion, top |
| `ZInQKernel/OneProof/Main.lean` | +8 / −3 | generated substitutions and paragraph |
| `docs/one-proof/kinds.tsv` | −2 rows | generated |
| `scratch/abproj-fold/` | scripts and check outputs | replay |

Hand-written Lean: the reader's three-line call site and the new top's two-line body. The route itself (12 files, 3,182 lines) is already on main.

## 6. Vendored libraries the route uses (held material, and TauCeti)

The route uses the vendored W07 (`ZInQKernel.Contrib.CloudW07JacobiansCurves`), W16 (`ZInQKernel.Contrib.CloudB3W16Torsion`, AnthropicFLT vendor) and W02 (`ZInQKernel.Contrib.CloudW02Connectedness`, AnthropicFLT vendor) libraries.
- They are proved Lean code with no hypotheses of `frozenTarget`. They are used by name and statement, and none of them is counted as literature.
- The list below is every constant of these three libraries that a declaration of the `AbelianProjective` modules uses directly: 153 constants (`VendorUse.lean`, an environment census).
- The route also uses five constants of TauCeti (`ZInQKernel.Contrib.TauCeti`), listed after the three. TauCeti is a vendored library of the main tree, credited in `THIRD_PARTY_NOTICES.md`; it is proved Lean code, it is not held material, and it is not counted as literature. The same census covers it, 158 constants in all.
- The copies in `AbProjChain.lean` and `TailZ119.lean` use no vendored constant directly.
- During development, three definition bodies were read for their module structure, as cleared by the integrator:
  - `AlgebraicGeometry.Scheme.Modules.moduleHOfSpec` (W07, `…Cohomology.Finiteness`);
  - `AlgebraicGeometry.Scheme.TwoAffineOpenCover.moduleSectionsOfHom` (W16, `…Def_AlgebraicGeometry_TwoChartCechSectionsOf`);
  - `AlgebraicGeometry.Scheme.TwoAffineOpenCover.algebraOfHom` (W02, `…Def_AlgebraicGeometry_TwoAffineOpenCover`).

  They are used only in `Y3Buzzard.AbProj.C1.algebraMap_top_eq`.

**W07** (64 constants):

- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.Algebra.Category.ModuleCat.Sheaf.Invertible`: `SheafOfModules.IsInvertible`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.Algebra.Category.ModuleCat.Sheaf.LocallyFree`: `SheafOfModules.IsFiniteLocallyFree`, `SheafOfModules.IsFiniteLocallyFree.isFinitePresentation`, `SheafOfModules.IsInvertible.isFiniteLocallyFree`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.Algebra.Category.ModuleCat.Sheaf.Quasicoherent`: `SheafOfModules.IsInvertible.isQuasicoherent`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.Basic`: `AlgebraicGeometry.Scheme.Modules.H`, `AlgebraicGeometry.Scheme.Modules.H.zeroLinearEquiv`, `AlgebraicGeometry.Scheme.Modules.finrankH`, `AlgebraicGeometry.Scheme.Modules.instAddCommGroupH`, `AlgebraicGeometry.Scheme.Modules.moduleH`, `AlgebraicGeometry.Scheme.Modules.moduleHOfField`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.DirectImage.RankLocus`: `AlgebraicGeometry.Scheme.Modules.isOpen_perfectLocusOfRank`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.Fiber`: `AlgebraicGeometry.Scheme.Modules.hFiber`, `AlgebraicGeometry.Scheme.Modules.hFiber_congr`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.FiberBaseChange`: `AlgebraicGeometry.Scheme.Modules.hFiber_pullback_of_isPullback`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.FiberField`: `AlgebraicGeometry.Scheme.Modules.hFiber_eq_finrankH`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.Finiteness`: `AlgebraicGeometry.Scheme.Modules.moduleHOfSpec`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.PerfectLocus`: `AlgebraicGeometry.Scheme.Modules.mem_perfectLocus`, `AlgebraicGeometry.Scheme.Modules.mem_perfectLocusOfRank`, `AlgebraicGeometry.Scheme.Modules.perfectLocus`, `AlgebraicGeometry.Scheme.Modules.perfectLocusOfRank`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Cohomology.SerreVanishing`: `AlgebraicGeometry.Scheme.Modules.exists_subsingleton_H_tensor_pullback_twist_of_isFinite`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Curve.Dimension`: `AlgebraicGeometry.LocallyQuasiFinite.of_etale`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Group.Rigidity`: `AlgebraicGeometry.isCommMonObj_of_isProper_of_smooth_of_geometricallyIrreducible`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.IdealSheaf.AffineComplement`: `AlgebraicGeometry.Scheme.exists_isInvertible_support_eq_compl`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.IdealSheaf.EffectiveCartier`: `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.Endomorphism`: `AlgebraicGeometry.Scheme.Modules.Hom.app_presheaf_map`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.Flat`: `AlgebraicGeometry.Scheme.Modules.IsFlatOver`, `AlgebraicGeometry.Scheme.Modules.isFlatOver_of_isInvertible`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.FreeGenerator`: `AlgebraicGeometry.Scheme.Modules.IsFreeGenerator`, `AlgebraicGeometry.Scheme.Modules.IsFreeGenerator.map`, `AlgebraicGeometry.Scheme.Modules.IsFreeGenerator.smul_left_injective`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.FreeGenerator.Gluing`: `AlgebraicGeometry.Scheme.Modules.nonempty_iso_of_isFreeGenerator`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.FreeGenerator.Local`: `AlgebraicGeometry.Scheme.Modules.isFreeGenerator_of_mem`, `AlgebraicGeometry.Scheme.Modules.presheaf_map_homOfLE_eq_smul`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.FreeGenerator.Pullback`: `AlgebraicGeometry.Scheme.Modules.IsFreeGenerator.pullbackSection`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.GlobalSection`: `AlgebraicGeometry.Scheme.Modules.homOfGlobalSection`, `AlgebraicGeometry.Scheme.Modules.unitHomAddEquiv`, `AlgebraicGeometry.Scheme.Modules.unitHomAddEquiv_symm_apply`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.Invertible`: `AlgebraicGeometry.Scheme.Modules.isInvertible_iff_forall_exists_pullback_unit`, `AlgebraicGeometry.Scheme.Modules.isInvertible_unit`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.PullbackSections`: `AlgebraicGeometry.Scheme.Modules.pullbackSection`, `AlgebraicGeometry.Scheme.Modules.pullbackSection_map`, `AlgebraicGeometry.Scheme.Modules.pullbackSection_smul`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.Sections`: `AlgebraicGeometry.Scheme.Modules.unit`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.Tensor`: `AlgebraicGeometry.Scheme.Modules.monoidalCategory`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.TensorPower`: `AlgebraicGeometry.Scheme.Modules.tensorPow`, `AlgebraicGeometry.Scheme.Modules.tensorPow_succ`, `AlgebraicGeometry.Scheme.Modules.tensorPow_zero`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Morphisms.SmoothSourceDescent`: `AlgebraicGeometry.Smooth.isRegularLocalRing_stalk`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.ProjectiveSpace.Basic`: `AlgebraicGeometry.Proj.projectiveSpaceOverAffine`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.ProjectiveSpectrum.ChartSections`: `AlgebraicGeometry.Proj.awayToSection_awayι_appLE`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.ProjectiveSpectrum.Twist`: `AlgebraicGeometry.Proj.twist`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.ProjectiveSpectrum.Twist.Polynomial`: `AlgebraicGeometry.Proj.exists_mem_basicOpen_homogeneousSubmodule`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.ProjectiveSpectrum.Twist.Tensor`: `AlgebraicGeometry.Proj.nonempty_tensorPow_twist_one_iso`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.ProjectiveSpectrum.Twist.UnitToTwist`: `AlgebraicGeometry.Proj.isFreeGenerator_unitToTwist`, `AlgebraicGeometry.Proj.map_unitToTwist_eq_smul`, `AlgebraicGeometry.Proj.unitToTwist`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Regular`: `AlgebraicGeometry.IsRegular`, `AlgebraicGeometry.IsRegular.mk`, `AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.RingTheory.Ideal.RegularPrincipal`: `Ideal.IsRegularPrincipal`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.RingTheory.RegularLocalRing.Domain`: `IsRegularLocalRing.isDomain`
- `ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.RingTheory.RegularLocalRing.Localization`: `IsRegularRing.localization`

**W16** (66 constants):

- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicCurve_RelCartier`: `AlgebraicGeometry.Scheme.IdealSheafData.IsCartierFLT`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_IdealSheafModule`: `AlgebraicGeometry.Scheme.IdealSheafData.invModule`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_ModulesProjPresentation`: `AlgebraicGeometry.Scheme.Modules.ProjPresentation`, `AlgebraicGeometry.Scheme.Modules.ProjPresentation.app_ratio_smul`, `AlgebraicGeometry.Scheme.Modules.ProjPresentation.frame`, `AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk`, `AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj`, `AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj_π`, `AlgebraicGeometry.Scheme.Modules.ProjPresentation.σ`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidal`: `AlgebraicGeometry.Scheme.Modules.pullbackTensorObjIsoFLT`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_ModulesSectionZeroScheme`: `AlgebraicGeometry.Scheme.IdealSheafData.invModuleSection`, `AlgebraicGeometry.Scheme.Modules.pullbackSectionFLT`, `AlgebraicGeometry.Scheme.Modules.toUnitSection`, `AlgebraicGeometry.Scheme.Modules.zeroSchemeIdeal`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_ModulesSectionsTensor`: `AlgebraicGeometry.Scheme.Modules.IsFrameOn`, `AlgebraicGeometry.Scheme.Modules.IsFrameOn.bijective`, `AlgebraicGeometry.Scheme.Modules.IsFrameOn.map_iso`, `AlgebraicGeometry.Scheme.Modules.map_tensorPowSection`, `AlgebraicGeometry.Scheme.Modules.tensorPowSectionFLT`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_ModulesTensorPowV2`: `AlgebraicGeometry.Scheme.Modules.tensorPowFLT`, `AlgebraicGeometry.Scheme.Modules.tensorPow_succFLT`, `AlgebraicGeometry.Scheme.Modules.tensorPow_zeroFLT`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules`: `AlgebraicGeometry.OModulePresheaf.ofModules`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_ProjTwistDatum`: `AlgebraicGeometry.ProjSpace.pullbackChart`, `AlgebraicGeometry.ProjSpace.pullbackChart._proof_1`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor`: `AlgebraicGeometry.Scheme.Modules.IsInvertible`, `AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_trivialization`, `AlgebraicGeometry.Scheme.Modules.IsInvertible.mk`, `AlgebraicGeometry.Scheme.Modules.IsInvertible.pullback`, `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_SmoothProperCurveBase`: `AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_TwoChartCechSectionsOf`: `AlgebraicGeometry.Scheme.TwoAffineOpenCover.moduleSectionsOfHom`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Definitions.Def_SheafOfModules_Monoidal`: `AlgebraicGeometry.Scheme.Modules.fltMonoidalCategory`, `AlgebraicGeometry.Scheme.Modules.fltSymmetricCategory`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_isClosed_setOf_le_finrank_sections_pullback_residueField`: `P2MW.S_AlgebraicGeometry_Scheme_Modules_isClosed_setOf_le_finrank_sections_pullback_residueField.P2mSemicontH0.H0Equiv`, `P2MW.S_AlgebraicGeometry_Scheme_Modules_isClosed_setOf_le_finrank_sections_pullback_residueField.P2mSemicontH0.coverOfCompact`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_of_irreducibleSpace_of_isAlgClosed`: `AlgebraicGeometry.GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_cechFinite_ofModules_of_locallyTrivial`: `AlgebraicGeometry.OModulePresheaf.cechFinite_ofModules_of_locallyTrivial`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isInvertible_invModule`: `AlgebraicGeometry.Scheme.IdealSheafData.IsCartierFLT.isInvertible_invModule`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_zeroSchemeIdeal_invModuleSection`: `AlgebraicGeometry.Scheme.IdealSheafData.IsCartierFLT.zeroSchemeIdeal_invModuleSection`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorPowSection`: `AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorPowSectionFLT`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal`: `AlgebraicGeometry.Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isFrameOn`: `AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isFrameOn`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_genericPoint_notMem_support_zeroSchemeIdeal`: `AlgebraicGeometry.Scheme.Modules.IsInvertible.genericPoint_notMem_support_zeroSchemeIdeal`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_isFrameOn_app_of_disjoint_support_zeroSchemeIdeal`: `AlgebraicGeometry.Scheme.Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_pullbackSection_eq_zero_iff_mem_support`: `AlgebraicGeometry.Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor`: `AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensorPow`: `AlgebraicGeometry.Scheme.Modules.IsInvertible.tensorPowFLT`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_zeroSchemeIdeal_tensorHom`: `AlgebraicGeometry.Scheme.Modules.IsInvertible.zeroSchemeIdeal_tensorHom`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_baseChange_of_isPullback`: `AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff`: `AlgebraicGeometry.Scheme.Modules.ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_bijective_smul_unit_app_of_bijective_smul`: `AlgebraicGeometry.Scheme.Modules.bijective_smul_unit_app_of_bijective_smul`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_basicOpen_forall_exists_frame_of_frame_pullback`: `AlgebraicGeometry.Scheme.Modules.exists_basicOpen_forall_exists_frame_of_frame_pullback`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq`: `AlgebraicGeometry.Scheme.Modules.exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_frame_of_frame_pullback`: `AlgebraicGeometry.Scheme.Modules.exists_frame_of_frame_pullback`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso`: `AlgebraicGeometry.Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top`: `AlgebraicGeometry.Scheme.Modules.exists_projPresentation_of_iSup_eq_top`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso`: `AlgebraicGeometry.Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_isClosed_setOf_le_finrank_sections_pullback_residueField`: `AlgebraicGeometry.Scheme.Modules.isClosed_setOf_le_finrank_sections_pullback_residueField`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_tensorPow_iso`: `AlgebraicGeometry.Scheme.Modules.nonempty_pullback_tensorPow_iso`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_tensorPowSection_smul`: `AlgebraicGeometry.Scheme.Modules.tensorPowSection_smul`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_zeroSchemeIdeal_comp_eq_of_isIso`: `AlgebraicGeometry.Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen`: `AlgebraicGeometry.Scheme.finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_exists_over_hom_base_closedPoint_eq_of_isClosed_singleton`: `AlgebraicGeometry.exists_over_hom_base_closedPoint_eq_of_isClosed_singleton`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk`: `AlgebraicGeometry.isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk`
- `ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_jacobsonSpace_of_locallyOfFiniteType`: `AlgebraicGeometry.jacobsonSpace_of_locallyOfFiniteType`

**W02** (23 constants):

- `ZInQKernel.Contrib.CloudW02Connectedness.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_OrderedAffineCoverCech`: `AlgebraicGeometry.OModulePresheaf.CechFinite`, `AlgebraicGeometry.OModulePresheaf.H0`, `AlgebraicGeometry.OModulePresheaf.HSucc`, `AlgebraicGeometry.OModulePresheaf.HSucc._proof_1`, `AlgebraicGeometry.OModulePresheaf.addCommGroup`, `AlgebraicGeometry.OModulePresheaf.cechFinite_iff`, `AlgebraicGeometry.OModulePresheaf.cochain`, `AlgebraicGeometry.OModulePresheaf.d`, `AlgebraicGeometry.OModulePresheaf.module`, `AlgebraicGeometry.OModulePresheaf.obj`, `AlgebraicGeometry.Scheme.OrderedAffineCover`, `AlgebraicGeometry.Scheme.OrderedAffineCover.Idx`, `AlgebraicGeometry.Scheme.OrderedAffineCover.inter`
- `ZInQKernel.Contrib.CloudW02Connectedness.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_ProjSpace`: `AlgebraicGeometry.ProjSpace.X_mem_one`, `AlgebraicGeometry.ProjSpace.isProper_π`, `AlgebraicGeometry.ProjSpace.map`, `AlgebraicGeometry.ProjSpace.ratio`, `AlgebraicGeometry.ProjSpace.ratio._proof_1`, `AlgebraicGeometry.ProjSpace.π`, `AlgebraicGeometry.ProjSpace.π._proof_1`
- `ZInQKernel.Contrib.CloudW02Connectedness.Vendor.AnthropicFLT.Definitions.Def_AlgebraicGeometry_TwoAffineOpenCover`: `AlgebraicGeometry.Scheme.TwoAffineOpenCover.algebraOfHom`, `AlgebraicGeometry.Scheme.TwoAffineOpenCover.algebraOfHom._proof_1`, `AlgebraicGeometry.Scheme.TwoAffineOpenCover.specMap`

**TauCeti** (5 constants; a vendored main-tree library, not held material):

- `ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk`: `TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk`
- `ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular`: `TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth`
- `ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.Scheme.RegularLocalRing`: `TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec`, `TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion`
- `ZInQKernel.Contrib.TauCeti.RingTheory.RegularLocalRing.Basic`: `TauCeti.IsRegularLocalRing.isDomain`

## 7. Records

- `docs/one-proof/kinds.tsv`: rows `egaIV1757SmoothNormal` and `raynaudLNM119Normal` removed. `claims.tsv` has no row for either.
- `docs/one-proof/reviews.tsv`: the `egaIV1757SmoothNormal` reading (b11a545b) moved to `reviews-retired.tsv`. render_open requires reviews rows to name open hypotheses, as for `bergerPrintedV` and `panPrintedP` before.
- `docs/one-proof/credits.tsv`: one row, fold `abproj-fold`, for the route (#422). Its commit column holds the
  placeholder `#PR-ABPROJ-FOLD`, which the integrator replaces before pushing: the earlier fold rows name the commit
  that landed the fold (for example `cmheight62-fold`, `gr14-printed`, `item-m-fold`), which is not known before it
  lands.
- `docs/one-proof/fold-queue.tsv`: no queued row named either field, so it is unchanged.
- Regenerated by `render_open.py`: `docs/one-proof/OPEN.md`, `pages-wanted.md`, the worked example of `docs/one-proof/CONTRIBUTING.md` (from the new `DischargesTest-output.txt`) and the count block of `STATUS.md`. `open-statements.json` is regenerated by `OpenStatements.lean`.
- `STATUS.md`: the H-part counts (29 → 27), the statement count (38 → 36), the top theorem, the bundle name and the y3 paragraph.
- `README.md`: the open count (38 → 36), the H-part count (29 → 27) and the progress line.
- Dated headers and historical counts are not changed: STATUS.md's "(2026-11-29)", the build run at b3d625f6 "with its 38 open hypotheses", and README's Status heading.
- `docs/research/README.md`: this note's entry under Audits and reviews (54 → 55; the glue-consumer census entry on
  main took 54).
