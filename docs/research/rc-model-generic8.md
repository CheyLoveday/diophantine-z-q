# The special-fibre moduli action of the integral Atkin–Lehner map (rc-model-generic8)

**Retired frozen fields: none yet.** This run retires no frozen field and discharges no hypothesis of `GoodRowWire.oddStagedOfSamePlace` (`ZInQKernel/Contrib/OneProof/RC/GoodRowWire/Assembly.lean:83`). `point_W` also needs the same-place lane's `point` and the `X.W` comparison for every separable seam (SP2). The hRC GLUE row (`docs/one-proof/OPEN.md`, section hRC) and its odd-side input `PreLeaves.odd_staged` (`ZInQKernel/Contrib/OneProof/RC/Wiring/Leaves.lean:305`) are unchanged.

**No error verdict.** No false manuscript claim, failed computation or misread citation was found. No leaf was added or proposed.

**Main result: the INTERFACE theorem is proved.** `ZInQ.Manuscript.RC.ModelGeneric7.atkinLevel_moduli_special` (`ZInQKernel/Contrib/OneProof/RC/ModelGeneric8/Interface.lean:29`) is placed exactly as the INTERFACE block (namespace, `open` lines and statement byte-identical, checked by script) and proved. It has no `sorry` and no axiom declaration, and `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. The corollary at the consumer's field is `atkinLevel_moduli_special_residueAt` (`RC/ModelGeneric8/ResidueAt.lean:43`). Item 1 (the reviewer's doc fixes (a)–(k) to generic7's hand-off) is commit fd515b585.

**Piece of `SamePlaceData.point_W` supplied:** the action of `Wint` on geometric points of the special fibre in moduli terms. It holds at every algebraically closed `k` of characteristic `ell` with `#k ≤ 𝔠`, and at `ResidueAt (StageKummer.place s i)` by (f) (`mk_residueAt_le`, `RC/ModelGeneric8/Cardinal.lean:113`). With generic7's `Wint_left` (`Wint` is `Spec` of `atkinLevelAlg`), the point_W assembly turns this into the moduli form of `point x ≫ special.map Wint`. This is one input of `point_W`, not the field.

All 12 new modules are under `ZInQKernel/Contrib/OneProof/RC/ModelGeneric8/`: `ChangeSeam`, `Cardinal`, `Readings`, `Residue`, `R4`, `Descent`, `DescentGeneral`, `Classes`, `ResidueAtkin`, `Special`, `Interface` and `ResidueAt`. Each builds with `lake build`, with no `sorry` and no axiom declaration. Every printed theorem's axioms are among `[propext, Classical.choice, Quot.sound]`; `isShortNF_map` uses only `propext`, and `variableChange_map_inv` only `propext` and `Quot.sound` (build tails, each message kept whole: `scratch/rc-model-generic8/builds/*.tail`). Since the hand-off review, every theorem has a print line: the 34 helpers that had none, among them the rfl lemmas `levelPointOfRat_apply`, `wittToA_coe` and `residueEquiv_symm_apply`, are printed at the end of their own modules, and each of the eight touched modules' rebuild block is kept whole in `scratch/rc-model-generic8/builds/*-fixup.tail`. The modules import neither `ZInQKernel.OneProof.Main` nor any file outside what the statements need.

## New definitions and theorems

`ChangeSeam.lean` ((e2), the representative change; any algebraically closed field)
- `vcInvHom_eq_symm`: the vendored `vcInvHom C W P = (Point.addEquivVariableChange W C).symm P`. Proof: the forward maps agree by `cases P <;> rfl`, then the vendored `vcFun_vcInvHom`. `map_vcInvHom` is the subgroup form.
- `cyclicQuotientCurve_smul`: `(C • W).cyclicQuotientCurve (e⁻¹(H)) N = C • W.cyclicQuotientCurve H N` when `2 ∣ N → (2 : L) ≠ 0`. This re-derives the vendored `hc` step from the public `iterate_cqjStep_vcState`; it is not a copy.
- `isSeam_changePoints'` and `isSeam_changePoints_symm'`. **Variants** of `ModelGeneric6.isSeam_changePoints` and `ModelGeneric6.isSeam_changePoints_symm` (`RC/ModelGeneric6/SeamLift.lean:50, :76`). They use `ModelGeneric6.IsSeam`, have no `CharZero`, and add `finrankAlong = 1` (`finrankAlong_eq_one_of_surjective`). Their proofs adapt `SeamLift.lean:55-72` and `:81-87` at base SHA c39148f77947715a666ddbc5547b05d9d2c03c38; each adapted block sits between a provenance line and an end marker. `isSeam_changePoints_of_variant` and `isSeam_changePoints_symm_of_variant` recover the originals in characteristic 0 (`isSeam_iff_modelGeneric4` is `Iff.rfl`).
- `seam_conj`, `ker_conj`, `map_conj`: conjugating a seam by degree-one seams gives a seam of the same degree. `finiteAlong_comp` is the composite form.
- `exists_seam_of_pairClasses_eq` (**the representative change**). Suppose `(E₁, C₁)` and `(E₂, C₂)` have the same class, and `g₁` is a separable seam of degree `Q` from `E₁` to its Vélu composite with kernel `C₁_Q`. Then there is a separable seam `g₂` of degree `Q` from `E₂` with kernel `C₂_Q` and the same Atkin–Lehner class. The witness is `χ' ∘ g₁ ∘ χ⁻¹`, where `χ` and `χ'` are the `changePoints` maps.

`Cardinal.lean` ((d), (f))
- `mk_wittVector`: `#W(k) = 𝔠` for `ℵ₀ ≤ #k ≤ 𝔠`. `mk_fractionRing_wittVector`. `mk_liftField`: `#K' = 𝔠` for `K' := LiftField ell k = AlgebraicClosure (FractionRing (WittVector ell k))` (`Algebra.IsAlgebraic.cardinalMk_le_max`).
- `charZero_wittVector`: the vendored private `WittLift.charZero`, reached with `open private` and not reproved. `charZero_liftField` follows by Mathlib's instances.
- `countable_qbar`: the vendored `kw_countable_algebraicClosure ℚ`. `mk_residueAt_le` (**(f)**): `#(ResidueAt v) ≤ 𝔠` for every `FrobeniusPlace v`.

`Readings.lean` ((d))
- `levelPointOfRat`, `levelPointOfRat_surjective`, `Y0LevelPoints_levelPointOfRat`, `levelPointOfRat_atkin`: over a field of characteristic 0, a level point is a rational point composed with `levelToRat`. Its `Y0LevelPoints` reading is the `rationalPoints` reading (`detectorFibrePoints_eq_rationalPoints`), and `atkinLevelAlg` corresponds to `atkinRatAlg` (`levelToRat_atkinLevel`).
- `Y0LevelPoints_atkinLevel_formulaSeam`: generic7's item 2 on the level reading, for any `LocalIntegers ell`-algebra structure. The structure factors through `ℚ` by `localIntegers_ringHom_ext`.

`Residue.lean` ((e1)(i))
- `wittToLift : W(k) → K'`, `exists_dominating`: a valuation subring `A` of `K'` dominating `W(k)` (`IsLocalRing.exists_factor_valuationRing`). `wittToA : W(k) → A`.
- `mem_range_of_mem`: `A` lies over `W(k)`. An element of `Frac W(k)` whose image lies in `A` comes from `W(k)`, because `W(k)` is a valuation ring and `W(k) → A` reflects units. This replaces the comap/maximality argument the brief sketched; it uses neither `isMax_toLocalSubring` nor `quotientPEquiv`.
- `residueMapA_bijective`: the vendored `residueMap : k → ResidueField A` is bijective. The proof uses `SZRaynaud.Ambient.residue_isAlgebraic_of_isAlgebraic` at `O := A.comap`, `hw := rfl`, then `IsAlgClosed.ringHom_bijective_of_isIntegral`.
- `residueEquiv` (`ψ : ResidueField A ≃+* k`) and `residueEquiv_residue : ψ (residue A (j w)) = constantCoeff w`.

`R4.lean` ((e3), R4; R3 not used)
- `step_reduce`: one prime step `p = n.minFac`. The model over `A` is the curve of the vendored odd reduction theorem (odd `p`) or `W.veluQuotient2` over `A` (`p = 2`, generic7's R2 on curves). The step curves are identified with the Vélu quotients by the first components of the vendored bridges, at a vendored Vélu map `φ₀`. The points agree by generic7's R1′ (`oddVelu_reduceHom`) and R2 (`veluPointMap2_reduceHom`). Good reduction of the model is read off the residue side, whose step curve is elliptic, so the vendored discriminant lemmas are not needed.
- `formulaSeam_reduce` (**R4**): induction along `FormulaSeam`, generic in the target curves. It produces a good-reduction model `V` of the composite whose special fibre is the residue composite, with `G (reduce P) ~ reduce (g P)` (`PtRel`) on prime-to-residue torsion. Each step's model, the last included, comes out of the induction.

`Descent.lean` and `DescentGeneral.lean` ((e1)(ii)–(iv))
- `coverCoord`, `cover_algHom_ext`, `cover_mem_of_coord`: cover points are determined by the five coordinates, and they take values in a subring containing those (`exactOrderShortPresentation_surjective`). `coverPoint W P` is `exactOrderPointOfGenerator`. `coverPair_coverPoint` comes from `shortCoverPair_marked`. `coverPoint_coord` is the private `markedReading_coordinates` of `RC/ModelGeneric2/DetectorPair.lean`, reached with `open private`.
- `Y0LevelPoints_residue`: the descent for a short good-reduction model, by the direct route of (ii) and the injectivity route of (iv). The cover point of `(V_L, P)` has its coordinates in `A`; its restriction is `y` because `Y0LevelPoints` is an `Equiv` and `A → L` is injective; its reduction is compared on the five coordinates.
- `reduceHom_changePoints`: integral variable changes commute with reduction on prime-to-residue torsion. `Y0LevelPoints_residue_of_model` gives the descent for any good-reduction model, through Mathlib's `toShortNF` over `A` (`2` and `3` are units of `A`).

`Classes.lean`, `ResidueAtkin.lean`, `Special.lean`, `Interface.lean`, `ResidueAt.lean` ((g))
- `exists_coverPoint`: every cover point over a field is `coverPoint W ⟨(x, y)⟩`, by the private `short_specialized` and `exactOrderPointOfGenerator_specialized` (`open private`). `quot_mk_eq_of_ptRel` and `mem_map_iff_of_ptRel` compare classes through `PtRel`. `atkinSum_le_torsion`. `map_atkinSum_reduceHom`: reduction maps `E[Q] ⊔ C` onto `Ẽ[Q] ⊔ C̃` (`reduceHom_bijOn_torsion`).
- `Y0LevelPoints_residue_atkin`: the Atkin class on `ResidueField A` at any residue-side R0 seam. It combines item 2 over `K'`, R4, the descent and `map_atkinSum_reduceHom`.
- `pairClassesMap_atkinImage`: the transport of R0 Atkin classes along a ring isomorphism of algebraically closed fields. It uses generic7's T2, `formulaSeam_rel` and `torsionBy_map_ringEquiv`.
- `atkinLevel_moduli_special_aux` (`Special.lean:116`), the proof of the INTERFACE statement:
  1. `x = f ∘ Y0LevelInclusion` (`exists_comp_inclusion`), and `f` lifts to `F` over `W(k)` (`exists_wittLift`).
  2. `A` and `ψ` come from `Residue.lean`. The cover point `F_A` gives a short good-reduction `W_A` over `A` with a point `P` of order `N`.
  3. The base reading is `Y0LevelPoints x = [(W_A^ψ, ⟨ψ(P̄)⟩)]`.
  4. The Atkin class on `ResidueField A` is moved to `k` along `ψ` (`Y0LevelPoints_comp`, `pairClassesMap_atkinImage`), at the `k`-side R0 seam of `W_A^ψ`.
  5. (e2) changes the representative to the given `(E, C)`.

  The INTERFACE seam is built over `k` (`exists_formulaSeam`), never over `ResidueField A`. Residue-side seams only carry points across `ψ`.
- `atkinLevel_moduli_special` (`Interface.lean:29`): the INTERFACE theorem.
- `atkinLevel_moduli_special_residueAt` (`ResidueAt.lean:43`): the corollary at `K = ResidueAt v` for every `FrobeniusPlace v` at `ell`, under `letI := (ModelTarget.resRing ell K).toAlgebra` and classical `DecidableEq`. `(N : K) ≠ 0` and `(2 : K) ≠ 0` come from `htame` and `h₅` (`residueAt_natCast_ne_zero`, `residueAt_two_ne_zero`).

## What remains

| Item | Tier | Exact open statement / reduces to |
|---|---|---|
| this lane's special-fibre action | — | closed: `atkinLevel_moduli_special`, `Interface.lean:29` |
| R3 (generic7's composite reduction) | — | not needed: R4 builds the model of every step curve (`R4.lean:248`) |
| item 2 for every seam (generic7's T3) | medium (deferred, the lead's call) | not needed here; statement in `docs/research/rc-model-generic7.md`, "What remains" |

## Tiers for point_W

To prove `PointW` for the same-place lane's point map and build the final `sp`, the point_W assembly still needs:
- the same-place lane's `point`, point form, φ lemma and `sigmaQ` (`X.W`). Owned by rc-same-place1/SP2; tier not assessed here.
- the `X.W` comparison for every separable seam. Owned by SP2, which proves uniqueness of separable quotients up to isomorphism in characteristic ℓ by its own route, "Artin + degree Q" (ON THE SPOT (c); no leaf). Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009, III.4.11-4.12 (UNVERIFIED), is a textbook route only, never a leaf.
- generic7's `atkinLevelAlg` and `Wint_left`: closed (`RC/ModelGeneric7/Interface.lean:33, :70`).
- this lane's special-fibre action: closed (`atkinLevel_moduli_special`).
- for `sp`, SP2's `SamePlaceData` assembly with `PointW` as a hypothesis.

This lane needs no uniqueness, because the INTERFACE theorem is existential.

## What the point_W assembly needs

| Input | Lean name | file:line |
|---|---|---|
| the special-fibre moduli action (INTERFACE) | `ZInQ.Manuscript.RC.ModelGeneric7.atkinLevel_moduli_special` | `ZInQKernel/Contrib/OneProof/RC/ModelGeneric8/Interface.lean:29` |
| the same at `ResidueAt v` | `ZInQ.Manuscript.RC.ModelGeneric8.atkinLevel_moduli_special_residueAt` | `ZInQKernel/Contrib/OneProof/RC/ModelGeneric8/ResidueAt.lean:43` |
| `#(ResidueAt v) ≤ 𝔠` | `ZInQ.Manuscript.RC.ModelGeneric8.mk_residueAt_le` | `ZInQKernel/Contrib/OneProof/RC/ModelGeneric8/Cardinal.lean:113` |
| the representative change (any alg. closed `k`) | `exists_seam_of_pairClasses_eq` | `ZInQKernel/Contrib/OneProof/RC/ModelGeneric8/ChangeSeam.lean:325` |

## Known issues

- Private declarations reached with `open private`: `WittLift.charZero` (vendored), `markedReading_coordinates` (`RC/ModelGeneric2/DetectorPair.lean`), and `short_specialized` and `exactOrderPointOfGenerator_specialized` (`RC/ModelLevels3/CoverPairs.lean`). A rename there breaks `Cardinal`, `Descent` and `Classes`.
- Vendored internal names used: `residueMap` and `residueMap_constantCoeff` (`WittLift`), `kw_countable_algebraicClosure`, and `iterate_cqjStep_vcState`, `CQJState`, `cyclicQuotientCurve_def` and `cqjIterate_def` (the `hc` re-derivation). Re-vendoring may rename them.
- `Residue.lean` imports `SZThm33/GeomResidueField.lean` for `residue_isAlgebraic_of_isAlgebraic`. Its import closure is larger than the statements need, but loading is quick.
- Instance pitfall, recorded so that later runs avoid it: with generic7's `wittLocalAlgebra` as a local instance, Mathlib derives a second `LocalIntegers ell`-action on `K'` through `AlgebraicClosure`'s `SMul` instance. The brief warned about this. The assembly therefore never makes `wittLocalAlgebra` an instance: `F` is used through `@AlgHom.toRingHom`. Every `LocalIntegers ell`-structure (on `A`, `ResidueField A`, `K'`) is a `letI` and is compared by `localIntegers_ringHom_ext`.
- `step_reduce` obtains `stepCurve = veluQuotient` from the first component of the vendored bridges at a vendored Vélu map `φ₀` (the bridges need a map to the Vélu quotient, not to the step curve).
- Inherited: the Milne locators at tex 1784-1788; Jetchev–Kane (arXiv v1) cites Ribet 1990 Prop. 3.3 and prints none of the three compatibilities; Ribet's Prop. 3.3 and Rem. 3.5 are not sources (Prop. 3.6 is); the vendored `nonempty_functionField_algEquiv_of_variableChange` states only `Nonempty`.

## Manuscript check

- tex 8487-8489 (`W_{p^e}` with eigenvalue `w_{p^e}`; the moduli form of `W_Q` on geometric points of the special fibre): the manuscript gives no moduli form. Formalized here as `atkinLevel_moduli_special`, ON THE SPOT (c). Sketch: lift to `W(k)`, read over `K'` by transport of the complex formula (generic7), reduce the Vélu formulas (R4), and descend the class. Verdict: gap filled (every algebraically closed `k` of characteristic ℓ with `#k ≤ 𝔠`, existential over separable seams).
- tex 8476-8478 (good reduction of the modular curve, `ℓ₀ ∤ N`): relied on through the pinned integral model. The lift to `W(k)` uses the tree's private `detectorCover_smooth` and Mathlib's formal-smoothness lift (generic7). The descent uses the cover's five-coordinate presentation; no citation. Verdict: unverified (relied on through the pinned integral model).
- tex 8479-8492 (the same-place compatibilities, Atkin–Lehner and Frobenius): the manuscript asserts them. This run supplies the special-fibre Atkin–Lehner action in moduli terms, an input of `point_W`. Verdict: unverified (assembly pending: the same-place lane's `point`, SP2's `X.W` comparison, the point_W assembly).

Prints: none. Background only (UNVERIFIED): Vélu, C. R. Acad. Sci. Paris 273 (1971); Silverman, AEC 2nd ed., 2009, VII.3.1 and VII.1.3(d).
