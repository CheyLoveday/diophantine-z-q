# rc-model-generic8 (fleet note)

- **Retired: none yet.** No frozen field retired, no hypothesis of `oddStagedOfSamePlace` discharged (`point_W` also needs the same-place lane's `point` and SP2's `X.W` comparison for every separable seam).
- **No error verdict.** No leaf added or proposed.
- **Main result: the INTERFACE theorem is proved.** `ZInQ.Manuscript.RC.ModelGeneric7.atkinLevel_moduli_special` (`ZInQKernel/Contrib/OneProof/RC/ModelGeneric8/Interface.lean:29`) is placed exactly as the block and proved, with axioms `[propext, Classical.choice, Quot.sound]`. The corollary at `K = ResidueAt v`, under `ModelTarget.resRing`, is `atkinLevel_moduli_special_residueAt` (`RC/ModelGeneric8/ResidueAt.lean:43`).
- **Piece of `point_W` supplied:** the action of `Wint` on geometric points of the special fibre in moduli terms. It holds at every algebraically closed `k` of characteristic ℓ with `#k ≤ 𝔠`, and at `ResidueAt (StageKummer.place s i)` (`mk_residueAt_le`).
- **Route:**
  1. Lift to `W(k)`; take `A ⊂ K' = AlgebraicClosure (Frac W(k))` dominating `W(k)`, with `ψ : ResidueField A ≃+* k`.
  2. Apply generic7's item 2 over `K'` at the R0 seam.
  3. R4 (induction along `FormulaSeam` with R1′/R2; R3 not used).
  4. Descend the level reading (cover point with coordinates in `A`, `toShortNF` over `A`, integral variable changes).
  5. Transport along `ψ` (T2, `formulaSeam_rel`).
  6. Change the representative (characteristic-free `changePoints` seams, variants of generic6's `isSeam_changePoints`/`_symm`; adapted lines `SeamLift.lean:55-72, :81-87`).
- **What compiles:** 12 modules under `ZInQKernel/Contrib/OneProof/RC/ModelGeneric8/`, each `lake build` clean, no `sorry`, no axiom declaration. Item 1 (the reviewer's doc fixes (a)–(k), including the full axiom prints in `scratch/rc-model-generic7/builds/axioms-full.tail`) is commit fd515b585.
- **What remains (for `point_W`, not this lane):**
  - the same-place lane's `point`, point form, φ lemma and `sigmaQ`;
  - SP2's `X.W` comparison for every separable seam. Owned by SP2, which proves uniqueness of separable quotients up to isomorphism in characteristic ℓ by its own route, "Artin + degree Q" (ON THE SPOT (c); no leaf). Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009, III.4.11-4.12 (UNVERIFIED), is a textbook route only, never a leaf.
  - SP2's `SamePlaceData` assembly;
  - the point_W assembly.
- Report: `docs/research/rc-model-generic8.md`.
- Work tip (all modules and the report): d7dbf2831. Final SHA: this commit (the commit that adds this file), on top of it.
