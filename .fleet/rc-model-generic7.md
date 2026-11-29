# rc-model-generic7 (fleet note)

- **Retired: none yet.** No frozen field retired, no hypothesis of `oddStagedOfSamePlace` discharged.
- **No error verdict.** No leaf added or proposed.
- **Main result / scoped stop.** Complete:
  - item 1 (doc fixes);
  - item 2 for formula-carrying (R0) seams over every algebraically closed `K` of characteristic 0 with `#K = 𝔠` (`rationalPoints_atkinRat_formulaSeam`, by transport along `K ≃+* ℂ`, with no function-field transport (T3));
  - item 3 foundations: (a), (b), (c), the naturality of `Y0LevelPoints`, the cyclicity of `C_Q`, R0 (`FormulaSeam`, `exists_formulaSeam`), R1′ (`oddVelu_reduceHom`) and R2 (`veluPointMap2_reduceHom`, `veluQuotient2_map_*`).

  Scoped stop for R3 (the composite reduces; medium). The every-seam form of item 2 is deferred, not a scoped stop (needs T3, tiered medium; generic8 uses only R0 seams); accepting the deferral or scheduling T3 is the lead's call.
- **Pieces supplied.**
  - `point_W`: PointW and atkinLevelAlg, placed exactly as the INTERFACE block, and Wint_left outside it under ModelGeneric5.levelCommRing, in RC/ModelGeneric7/Interface.lean. The special-fibre action is generic8's.
  - `point_frob`: `Y0LevelPoints_algEquiv` / `Y0LevelPoints_comp` (`RC/ModelGeneric7/Y0Points.lean`), an input of point_frob's `Y0LevelPoints` half (SP2).
- **What compiles.** 8 modules under `ZInQKernel/Contrib/OneProof/RC/ModelGeneric7/`, each `lake build` clean, axioms `propext`, `Classical.choice`, `Quot.sound`.
- **What remains.**
  - R3, which may be bypassed by generic8's R4 through `FormulaSeam` with R1′/R2;
  - item 2 for every seam (T3, ON THE SPOT (c); no refereed theorem needed);
  - `atkinLevel_moduli_special` (generic8).

  The report is `docs/research/rc-model-generic7.md`, with "What generic8 needs" and Lean names and file:line.
- **Copies.** `equivalent` of `Y0LevelPoints` (verbatim, `Y0Points.lean`); adapted proofs of `exists_oddStep`, `stepSeam_two` and `exists_quotientSeam_of_steps` (`SeamFormula.lean`), each with a provenance line.
- Final SHA: this commit (the commit that adds this file).
- Work tip (all modules and the report): 9c3589442640d920680cf5c4f1b2ee4baef89c12. This file is committed on top of it.
