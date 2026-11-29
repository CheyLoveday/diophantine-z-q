# rc-model-generic8 results log

Base: c39148f77947715a666ddbc5547b05d9d2c03c38 (generic7 hand-off). Setup checks: generic7 report, fleet note and
`def atkinLevelAlg` present; diff from aba99b7b2 touches only docs/.fleet/scratch/RC/ModelGeneric7 and the two
ModelGeneric6 docstring files.

## Item 1 (doc fixes) — commit fd515b585
- (a) axioms of the seven named declarations printed whole: scratch/rc-model-generic7/builds/axioms-full.tail;
  all exactly [propext, Classical.choice, Quot.sound].
- (b)-(k) applied; Y0Points.lean docstrings re-wrapped in place (205 lines kept); module rebuilt
  (scratch/rc-model-generic8/builds/Y0Points-item1-rebuild.tail).

## Item 2 modules (RC/ModelGeneric8/)
- ChangeSeam.lean (e2): vcInvHom_eq_symm, map_vcInvHom, cyclicQuotientCurve_smul (hc re-derived from
  iterate_cqjStep_vcState), finrankAlong_eq_one_of_surjective, isSeam_changePoints' and
  isSeam_changePoints_symm' (char-free variants, finrankAlong = 1; adapted from SeamLift.lean:55-72, :81-87),
  the originals recovered in char 0 (isSeam_changePoints_of_variant, _symm_of_variant), finiteAlong_comp,
  seam_conj, ker_conj, map_conj, exists_seam_variableChange, exists_seam_of_pairClasses_eq. Builds.
- Cardinal.lean (d)/(f): mk_wittVector, charZero_wittVector (open private WittLift.charZero),
  mk_fractionRing_wittVector, mk_liftField, charZero_liftField, aleph0_le_mk_of_isAlgClosed, countable_qbar,
  mk_residueAt_le. Builds.
- Readings.lean (d): levelPointOfRat, levelPointOfRat_surjective, Y0LevelPoints_levelPointOfRat,
  levelPointOfRat_atkin, Y0LevelPoints_atkinLevel_formulaSeam (item 2 on Y0LevelPoints). Builds.
- Fix notes: AddEquiv.mapAddSubgroup membership via AddSubgroup.mem_map_equiv; FiniteAlong composite needs the
  RingHom.Finite ascription (unification of `_` timed out); item 2 uses DivisionRing.toRatAlgebra, so the
  char-0 statement must not carry a separate [Algebra ℚ K].
- Residue.lean (e1)(i): wittToLift (W(k) → K'), wittToLift_injective, exists_dominating
  (IsLocalRing.exists_factor_valuationRing), wittToA, mem_range_of_mem (A lies over W(k): W(k) valuation ring,
  W(k) → A reflects units), residueMapA (vendored residueMap), residueMapA_constantCoeff,
  residueMapA_bijective (SZRaynaud.Ambient.residue_isAlgebraic_of_isAlgebraic at O := A.comap, hw := rfl;
  IsAlgClosed.ringHom_bijective_of_isIntegral), residueEquiv ψ, residueEquiv_residue. Builds.
- R4.lean (e3): pointCast_rfl, ptRel_reduceHom, isElliptic_map_subtype/residue, natCast_ne_zero_of_residue,
  step_reduce (one prime step: model over A from the vendored odd reduction theorem / veluQuotient2 over A,
  step curves = Vélu quotients by the bridges' first components with vendored φ₀; points by R1'/R2;
  good reduction read off the residue step curve), formulaSeam_reduce (R4, induction along FormulaSeam,
  PtRel form, generic in the target curves). Builds. R3 not used.
- Descent.lean (e1)(ii)-(iii)(+ the injectivity route of (iv)): coverCoord, cover_surjective,
  cover_algHom_ext, cover_mem_of_coord, coverPoint, coverPair_coverPoint, coverPoint_coord (open private
  markedReading_coordinates of ModelGeneric2/DetectorPair), subtypeAlg, residueAlg, isShortNF_map,
  addOrderOf_reduceHom, codRestrictAlg, restrict_eq_of_reading, Y0LevelPoints_residue (the descent for a short
  good-reduction model V over A with a generator P on V_L). Builds.
  Fix note: a `let` of the codRestricted AlgHom inside the main proof timed out (whnf); moved to a named def.
- DescentGeneral.lean (e1)(iv): variableChange_map_inv, ptRel_changePoints, reduceHom_changePoints (integral
  variable change commutes with reduction on prime-to-residue torsion), addOrderOf_changePoints,
  mapAddSubgroup_zmultiples, Y0LevelPoints_residue_of_model (descent for any good-reduction model via Mathlib's
  toShortNF over A; 2, 3 units of A). Builds.
- Classes.lean: exists_coverPoint (open private short_specialized, exactOrderPointOfGenerator_specialized),
  quot_mk_eq_of_ptRel, mem_map_iff_of_ptRel, atkinSum_le_torsion, map_atkinSum_reduceHom (P5). Builds.
- ResidueAtkin.lean: Y0LevelPoints_residue_atkin — the Atkin class on ResidueField A for any R0 seam G of W_res
  at (N/Q) • reduce P: item 2 over L + R4 + descent + P5. Builds.
- Readings/ResidueAtkin revised: no IsScalarTower hypothesis (LI → ℚ → K holds by localIntegers_ringHom_ext);
  rebuilt. Reason: under `letI := wittLocalAlgebra`, instance search found AlgebraicClosure's SMul on K'
  (a second structure, as the brief warned); the main proof now never makes wittLocalAlgebra an instance.
- Special.lean: atkinSum_map_ringEquiv, pairClassesMap_atkinImage (ψ-transport of R0 Atkin classes),
  atkinLevel_moduli_special_aux (the INTERFACE statement, proved). Builds; axioms propext/choice/Quot.sound.
- Interface.lean: the INTERFACE block's namespace/open lines and atkinLevel_moduli_special, byte-identical to the block (checked by script); proof := atkinLevel_moduli_special_aux. Builds; axioms [propext, Classical.choice, Quot.sound].
- ResidueAt.lean: residueAt_natCast_ne_zero, residueAt_two_ne_zero, atkinLevel_moduli_special_residueAt (corollary at ResidueAt v under resRing). Builds.
- Report: docs/research/rc-model-generic8.md. Result: INTERFACE theorem proved; no leaf; no error verdict.
- 11-28 integrator fixup after the hand-off review (verdict aaa70837, WARNs 1 and 2): 34 '#print axioms' lines appended at the ends of the eight modules that declare the unprinted theorems (no other .lean change); the eight modules rebuilt one at a time under the throttle (each exit 0); each module's own rebuild block kept whole in builds/*-fixup.tail (Lake's replayed logs of other modules dropped): every new print within [propext, Classical.choice, Quot.sound]. Silverman III.4.11-4.12 marked a textbook route only, never a leaf, at report :73, fleet note :17 and generic7 report :113.
