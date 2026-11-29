# rcleaves-typecheck-1128: type-checking what the RCLeaves scan left static

Base: main b8f901a1d. RC/ paths are under ZInQKernel/Contrib/OneProof/; all line numbers are at the base. Builds,
check files and outputs are in scratch/rcleaves-typecheck-1128/log.md. Every check ran with
`lake env lean` against oleans built from the base tree, with no source edits. Marks: CHECKED (a scratch
check passed; its statement is given), REFUTED, OPEN (with the obstruction).

**Manuscript errors: none found.** No `.fleet/rcleaves-typecheck-1128-verdict.md` was needed.

`E` below is the collapse condition of RC/Wiring/GenuineSwitchCollapse.lean:126 (the hypothesis of
`regularityInputsGPK_iff_of_unitFibre`, RC/Wiring/GenuineSwitchPKNonVacuity.lean:265): at every height-one
𝔭 ≠ (2) of Λ, `2 ≠ 0` in k(𝔭) and some genuine Galois Selmer datum over k(𝔭) is homotopy equivalent to
`[k --0--> k]`. The tree's docstrings call it true but unformalized (RC/Wiring/Leaves.lean:135–137). It is
refuted only for 2-power-torsion coefficients (RC/CoefModules/Collapse.lean:38–45). It is in neither the manuscript
nor its citations. Checks that assume `E` take it as an explicit hypothesis `hE : HypE`.

## Main result

| item | outcome | fold direction / verdict |
|---|---|---|
| 1a R1 (`prim_regular := PrimRegularityInputsILP`) | consumers CHECKED; ILP ⇒ PRI and HPK ⇒ PRI CHECKED; under `E`: HPK ⇔ PRI and ILP ⇒ HPK CHECKED; HPK ⇒ ILP OPEN, even under `E` | **at least as strong as the current field, relative to `E`; equivalent only if PRI ⇒ ILP (plan R10), which is open.** Without `E` no implication either way is proved. Under the fold rule R1 is not admissible as an equivalent swap at the same count |
| 1b R2 (`eq35 := Eq35InputsGenuineABoundedRP`) | consumer CHECKED; RP ⇒ RL and R ⇒ RL CHECKED; under `E`: R ⇔ RL and RP ⇒ R CHECKED; R ⇒ RP OPEN | **as R1: at least as strong relative to `E`, not shown equivalent** |
| 2a S15 (vacuity trap) | the two tree statements CHECKED as stated; the trap also reaches the current form once tied to 2-power-torsion data (new: `regularityInputsHPKActual_iff`, CHECKED); the wired HPK is not tied and is target-shaped under `E`; ILP with u ≠ 0 needs H¹(L.finiteFibre 𝔭) ≠ 0 at every height-one 𝔭 ≠ (2) (CHECKED) | **whether ILP forces u = 0: OPEN** (missing theory: the Λ-adic coefficient module at 𝔭 and its cohomology) |
| 2b S16 / R6 | range of the x = 0 clause CHECKED (every final family); the tree has the predicate (`SelmerCorankOneOverK ℓ D.kfin`, RC/Skeleton/Steps.lean:155); R6 ⇐ current CHECKED (weaker); the base_zero consumers close under R6 (CHECKED); height_one and clearing close only as `SelmerCorankOneOverK ℓ D.kfin → target` (CHECKED) | **R6 is a gain if `RCSteps.height_one` and `RCSteps.clearing` take the premise `SelmerCorankOneOverK ℓ D.kfin`.** The skeleton has that premise where it uses them (RC/Skeleton/Skeleton.lean:152, before :159 and :170) |
| 3 | pending | |
| 4 | pending | |
| 5 departure 28 | pending | |

## Item 1: the fold direction of R1 and R2

### (a) R1

Forms: HPK = `PrimRegularityInputsHPK D` (RC/Wiring/GenuineSwitchHPK.lean:237), ILP = `PrimRegularityInputsILP D`
(RC/Wiring/InnerLimitAddressPin.lean:612), PRI = `PrimRegularityInputs D` (RC/Wiring/Uniform.lean:432), which is
equivalent to "every u_{prim,x} ∈ Λ[1/2]" (`primRegularityInputs_iff`, :768).

- **Consumers, CHECKED (c01a).** With `hq : PostLeaves W` and `hI : PrimRegularityInputsILP W.toRCData`, both
  sites of `rcSteps_of_leaves` elaborate:
  `heightOneTarget_of_ILP _ hI (commonCoordinateTarget_of_NF hq.common_coordinate) : HeightOneTarget W.toRCData`
  (site Leaves.lean:722) and
  `baseZeroTarget_of_LF P (commonCoordinateInputsLF_of_NF hq.common_coordinate) (primRegularityInputs_of_ILP _ hI)
  (baseZeroLeafInputs_of_text hA hq.base_zero) : BaseZeroTarget W.toRCData` (site :725–727).
- **HPK ⇒ PRI, ILP ⇒ PRI: CHECKED (c01b)** (`primRegularityInputs_of_HPK`, GenuineSwitchHPK.lean:243;
  `primRegularityInputs_of_ILP`, InnerLimitAddressPin.lean:626).
- **PRI ⇒ HPK: CHECKED under `E`** (c01d, `primHPK_of_prim_of_E (hE : HypE) (D) : PrimRegularityInputs D →
  PrimRegularityInputsHPK D`), through `regularityInputsHPK_iff_of_E (hE) (u) : RegularityInputsHPK u ↔ u ∈
  lambdaHalfToFrac.range` (c01c) and `exists_isTExpansion_of_inLamHalf`. **Unconditionally OPEN**: the
  obstruction is `E` itself.
- **ILP ⇒ HPK: CHECKED under `E`** (c01e, `primHPK_of_ILP_of_E (hE : HypE) (D) : PrimRegularityInputsILP D →
  PrimRegularityInputsHPK D`; pointwise `regularityInputsHPK_of_ILP_of_E`). **Unconditionally OPEN.** The
  obstruction: ILP's nonquadratic branch gives `InnerLimitSwitchPinned` (linked switches
  `ILStageStepMovingLinked` with sides homotopy equivalent to the fibres, InnerLimitAddressPin.lean:433). HPK
  asks for `HomologySwitchDataPK` (GenuineSwitchHPK.lean:68): sign involutions `σ`, `h2`, and steps
  `QuasiNonquadStep` whose sides are *equal* to `Φ.fibre c`. The tree has no conversion. The common weakening is
  `RegularityInputsMdl` (RC/Wiring/InnerLimitRegularityModel.lean:221).
- **HPK ⇒ ILP: OPEN, also under `E`.** ILP asks at every height-one 𝔭 ≠ (2) for K, W = E_ℓ ⊗ K, an
  `AddressMovingFamily ℓ h W`, a `MovingRetainedLimit` L, an integral model `Dfin`, and the pin
  `HomotopyEquiv (selCx (Φ.fibre Φ.actual)).toCC (L.finiteFibre P).toCC`. HPK and `E` produce none of these. A
  concrete necessary condition (c02d, CHECKED): ILP at 𝔭 forces
  `1 ≤ finrank (ResAt P) ((L.finiteFibre P).toCC.homology 1)` for its pinned L. The tree reduces ILP at 𝔭 to
  terminal data (`regularityInputsILPAt_of_terminal`, RC/Wiring/InnerLimitAddressPinTerminal.lean:432: a genuine
  realization of L's finite fibre, `Dfin` with nonzero class and coordinate u, and dim H¹ = 1). That module is
  outside this run's build targets, so it is read here, not type-checked. Realizing those data is the plan's R10.

**Conclusion (R1).** Relative to `E`: HPK ⇔ PRI ⇐ ILP. So R1 is **stronger or equivalent**, and equivalent exactly
when PRI ⇒ ILP, which needs R10. Without `E`: ILP ⇒ PRI ⇐ HPK, with no implication between ILP and HPK in either
direction (both OPEN). As a same-count swap, R1 is not admissible under the fold rule unless the owner accepts `E`
and R10 is delivered. It is admissible as an add-only variant.

### (b) R2

Forms: R = `Eq35InputsGenuineABoundedR W` (RC/Wiring/GenuineEq35R.lean:91), RP = `Eq35InputsGenuineABoundedRP W`
(RC/Wiring/GenuineEq35ILP.lean:69), RL = `Eq35InputsGenuineABoundedRL W` (:92). The three differ only in the
regularity conjunct at each ring instance (h, k′): `RegularityInputsHPK`, `RegularityInputsILP ℓ h k'` and
`uprim h k' ∈ Λ[1/2]`. The other conjuncts are verbatim.

- Consumer: `eq35Target_of_inputsARP W hin : Eq35Target W`, CHECKED (c01f).
- R ⇒ RL and RP ⇒ RL: CHECKED (c01f; `.toRL`, GenuineEq35ILP.lean:123, :131).
- RL ⇒ R: CHECKED under `E` (c01f, `eq35R_of_RL_of_E`). So R ⇔ RL under `E`.
- RP ⇒ R: CHECKED under `E` (c01f, `eq35R_of_RP_of_E`); unconditionally OPEN (as ILP ⇒ HPK).
- R ⇒ RP: OPEN (as HPK ⇒ ILP, at every ring instance (h, k′)).

**Conclusion (R2).** It has the same shape as R1: at least as strong relative to `E`, and not shown equivalent.

## Item 2: S15 and S16

### (a) S15, the vacuity trap

- CHECKED as stated (c02a): `CoefModules.regularityInputsActual_iff u : RegularityInputsActual u ↔ u = 0`
  (RC/CoefModules/Collapse.lean:307) and `isEmpty_genuineSwitchDataPK_of_h1_eq_zero`
  (RC/Wiring/GenuineSwitchPK.lean:229).
- **The current field.** The trap reaches it only if the field is tied to the finite data. CHECKED (c02c):
  `regularityInputsHPKActual_iff (u) : RegularityInputsHPKActual u ↔ u = 0`, where `RegularityInputsHPKActual`
  is `RegularityInputsActual` with `HomologySwitchDataPK` in place of `GenuineSwitchData`. The proof uses the new
  lemma `HomologySwitchDataPK.one_le_h1'` (c02b, H¹ of the actual fibre is ≥ 1). As wired, `RegularityInputsHPK`
  quantifies over an existential genuine family Φ with no tie to the finite modules (S14). It is not vacuous:
  under `E` it holds at every u ∈ Λ[1/2] (c01c). It is target-shaped, not trapped.
- **The ILP pin.** `RegularityInputsILPAt` pins the actual fibre to the finite fibre of a retained limit, not to
  finite-level modules. CHECKED (c02e): `RegularityInputsILP.need : RegularityInputsILP ℓ h k u → u ≠ 0 → ∀ P
  [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} → ∃ K … (L : MovingRetainedLimit Fam), 1 ≤ finrank (ResAt P)
  ((L.finiteFibre P).toCC.homology 1)`. So ILP with u ≠ 0 is satisfiable only if those finite fibres have
  nonzero H¹ at every height-one 𝔭 ≠ (2).
- **Does either form force u = 0?** The current form does not, given `E` (c01c). **For ILP: OPEN.** The tree
  has no non-vacuity theorem with u ≠ 0. `primRegularityInputsILP_of_uPrim_zero` (InnerLimitAddressPin.lean:636)
  covers u = 0 only, and the terminal reduction (:432 of the Terminal module) needs a genuine realization of
  L.finiteFibre 𝔭 with dim H¹ = 1. The missing theory is the one Collapse.lean:47–51 names: the 𝔭-fibre of the
  Λ-adic module T₂E ⊗ Λ, its continuous cohomology, and Nekovář's finiteness and duality for it. The tree's
  prints are for finite discrete modules. The smallest faithful statement needed: for the address's moving
  family A and a retained limit L of it, at each height-one 𝔭 ≠ (2), some `G : SelData (ResAt P)` with
  `IsGaloisSelData G` and `HomotopyEquiv (selCx G).toCC (L.finiteFibre P).toCC`, and
  `0 < finrank (ResAt P) ((L.finiteFibre P).toCC.homology 1)` whenever the generic class is nonzero.

### (b) S16, the scope of the base clause

- CHECKED (c02f): the current field gives, at every final family F, `∃ u, IsTExpansion u (D.uPrim F 0) ∧
  RegularityInputsHPK u` (the address x = 0, with no Selmer hypothesis). The text asserts this only at "the
  unknown full-corank-one base" (tex 4922–4923, 5196–5199).
- Where the x = 0 instance is consumed:
  - `heightOneTarget_of_HPK` (Leaves.lean:722) gives `HeightOneTarget` at every x, including 0. It feeds
    (i) `RCSteps.height_one` (RC/Skeleton/Steps.lean:245), used by the skeleton only at Skeleton.lean:170, after
    `hSelK : SelmerCorankOneOverK ℓ D.kfin` is derived at :152; (ii) `clearingTarget_of_G3Q2` (Leaves.lean:724),
    through `ClearingInputs = HeightOneTarget ∧ ClearingModel` (RC/Wiring/Clearing.lean:225–233; `RCSteps.clearing`
    is used at Skeleton.lean:159, also after :152; the x = 0 use inside the clearing proof was not isolated);
    (iii) `baseZeroInputsCST_of_leaf` (RC/BaseZeroAssembly/Assembly.lean:172), at x = 0, after `intro hSel`
    (S10).
  - `primRegularityInputs_of_HPK` (Leaves.lean:727) feeds `baseZeroTarget_of_LF`, whose target
    `BaseZeroTarget` (RC/Wiring/Data.lean:151) has `SelmerCorankOneOverK ℓ D.kfin` as its first premise.
  - Branch 1 (`rc_of_oddEmptyUnit`, Skeleton.lean:68) uses neither `height_one` nor `clearing` (read, not
    checked).
- R6 against the tree's predicate. Full two-primary corank one for E/K is `SelmerCorankOneOverK ℓ D.kfin`
  (Steps.lean:155), the lemma's premise. With `PrimRegularityInputsHPKR6 D` (the x = 0 clause under that premise):
  - weaker: `primHPKR6_of_HPK` CHECKED; `primHPK_of_R6 (h) (hSel)` CHECKED (c02g);
  - base_zero closes, CHECKED (c02h): `BaseZeroTarget W.toRCData` from `hR6` and the other `PostLeaves` fields,
    and `BaseZeroInputsCST D` from `h47`, `hR6` and the leaf inputs;
  - height_one and clearing close only conditionally, CHECKED (c02h): `SelmerCorankOneOverK ℓ D.kfin →
    HeightOneTarget D` and `SelmerCorankOneOverK ℓ D.kfin → ClearingTarget D`. At x ≠ 0, R6 gives
    `InLamHalf (D.uTilde F x)` unconditionally.
  - **What the consumers would need:** `RCSteps.height_one` and `RCSteps.clearing` restated with the premise
    `SelmerCorankOneOverK ℓ D.kfin`, as `RCSteps.base_zero` already is. `fixedFieldPackage_of_steps` would pass
    its own `hSelK` (Skeleton.lean:152). This changes the RCSteps interface, not a frozen chain file. Stopped
    here, as the brief asks.

## Checks

| item | declarations (file:line) | statement checked | outcome | conclusion |
|---|---|---|---|---|
| 1a | `heightOneTarget_of_ILP` InnerLimitAddressPin.lean:630, `primRegularityInputs_of_ILP` :626, `baseZeroTarget_of_LF` CommonCoordinate6.lean:124 | `(hq : PostLeaves W) (hI : PrimRegularityInputsILP W.toRCData) : HeightOneTarget W.toRCData ∧ BaseZeroTarget W.toRCData` | passed (c01) | R1 feeds both sites |
| 1a | `primRegularityInputs_of_HPK` GenuineSwitchHPK.lean:243 | `PrimRegularityInputsHPK D → PrimRegularityInputs D`, and the same from ILP | passed (c01) | both ⇒ PRI |
| 1a | `regularityInputsGPK_iff_of_unitFibre` GenuineSwitchPKNonVacuity.lean:265, `regularity_GPK_to_HPK` GenuineSwitchHPK.lean:222 | `HypE → (RegularityInputsHPK u ↔ u ∈ lambdaHalfToFrac.range)` | passed (c01) | HPK target-shaped under E |
| 1a | `exists_isTExpansion_of_inLamHalf` Uniform.lean:751 | `HypE → PrimRegularityInputs D → PrimRegularityInputsHPK D` | passed (c01) | PRI ⇒ HPK under E |
| 1a | — | `HypE → PrimRegularityInputsILP D → PrimRegularityInputsHPK D` | passed (c01) | ILP ⇒ HPK under E |
| 1b | `Eq35InputsGenuineABoundedR.toRL` GenuineEq35ILP.lean:123, `…RP.toRL` :131, `eq35Target_of_inputsARP` :173 | `R → RL`, `RP → RL`, `HypE → RL → R`, `HypE → RP → R`, `RP → Eq35Target W` | passed (c01) | R2 as R1 |
| 2a | `regularityInputsActual_iff` Collapse.lean:307, `isEmpty_genuineSwitchDataPK_of_h1_eq_zero` GenuineSwitchPK.lean:229 | the two statements verbatim | passed (c02) | confirmed |
| 2a | `fiberDim_eq_h1` SharedStrict.lean:246, `TwoTermStage.one_le_fiberDim_of_ne_zero` UniformSwitch.lean:87 | `HomologySwitchDataPK Φ ι ρ u → 1 ≤ finrank k ((selCx (Φ.fibre Φ.actual)).toCC.homology 1)` | passed (c02) | — |
| 2a | `subsingleton_selCx_galois` Collapse.lean:190, `subsingleton_of_two_pow_smul` :118 | `RegularityInputsHPKActual u ↔ u = 0` | passed (c02) | trap reaches HPK when tied |
| 2a | `InnerLimitSwitchPinned.fiberDim_eq_pinned` InnerLimitAddressPin.lean:460 | `RegularityInputsILP ℓ h k u → u ≠ 0 → ∀ P, height 1, ≠ (2) → ∃ … L, 1 ≤ finrank (H¹ (L.finiteFibre P))` | passed (c02) | necessary condition for ILP |
| 2b | `PrimRegularityInputsHPK` GenuineSwitchHPK.lean:237 | the x = 0 instance at every final family | passed (c02) | S16 range |
| 2b | `baseZeroInputsCST_of_leaf` Assembly.lean:172, `clearingTarget_of_G3Q2` ClearingFull.lean:104 | R6 ⇐ HPK; R6 + hSel ⇒ HPK; R6 ⇒ BaseZeroTarget; R6 ⇒ BaseZeroInputsCST; R6 ⇒ (hSel → HeightOneTarget), (hSel → ClearingTarget); R6 ⇒ InLamHalf at x ≠ 0 | c02: `Unknown identifier BaseZeroAssembly.BaseZeroInputsCST` (the namespace was wrong); c02r (namespace fixed): passed | R6 closes base_zero; height_one, clearing need the premise |

All passing theorems depend on `[propext, Classical.choice, Quot.sound]` only.

## Corrections to the scan and the plan

Scan (docs/research/rcleaves-scan-1128.md at 7e0de2e0):

| claim | verdict here |
|---|---|
| "The regularity clauses of eq35 and prim_regular reduce to u ∈ Λ[1/2] plus hE" (structural finding 2) | UNCHECKED → **CHECKED** (c01c, c01f) |
| D11 / S15: the trap | CHECKED for the finite-data tie; **extended**: the same collapse holds for the current HPK form when tied (c02c). Whether the trap reaches ILP is OPEN |

Plan (appendix-plan-1128.md, second pass), rows in its format:

| # | field | departure | kind |
|---|---|---|---|
| S14 | eq35, prim_regular | CHECKED (typecheck-1128 c01): under `E`, `RegularityInputsHPK u ↔ u ∈ Λ[1/2]`, `PrimRegularityInputsHPK ↔ PrimRegularityInputs`, `Eq35InputsGenuineABoundedR ↔ …RL` | conclusion-shaped (confirmed) |
| S15 | prim_regular | CHECKED: the trap reaches any form tied to 2-power-torsion actual fibres, HPK included (`regularityInputsHPKActual_iff`); the wired HPK is not tied. ILP with u ≠ 0 needs H¹(L.finiteFibre 𝔭) ≠ 0 at every odd height-one 𝔭 (CHECKED); whether ILP forces u = 0 is OPEN | trap; refined |
| S16 | prim_regular | CHECKED: the x = 0 clause ranges over every final family; its consumers are base_zero (has the corank premise), height_one and clearing (used in the skeleton only after `hSelK`, Skeleton.lean:152) | scope; for the owner |

- R1. CHECKED: consumers. Fold direction: ILP ⇒ PRI; under `E`, HPK ⇔ PRI, so ILP ⇒ HPK; HPK ⇒ ILP OPEN (needs R10). **Stronger-or-equal relative to `E`; not an equivalent swap as it stands.**
- R2. Same as R1, through RL (`Eq35InputsGenuineABoundedRL`): R ⇔ RL under `E`; RP ⇒ RL; RL ⇒ RP OPEN.
- R6. CHECKED weaker. base_zero closes; `RCSteps.height_one` and `RCSteps.clearing` need the premise
  `SelmerCorankOneOverK ℓ D.kfin` (cheap; skeleton has it at :152). Not a change to a frozen chain file.

## Manuscript check

| step | tex | verdict |
|---|---|---|
| regularity "also holds at the unknown full-corank-one base" | 4922–4923 | OK (the scope is full corank one; the Lean field asks more, S16) |
| "The same proof applies at the unknown full-corank-one base … rank-one start" | 5196–5199 | OK as a sketch; unverified in Lean beyond the base_zero route |

## Known issues

- `E` is unformalized and in neither the manuscript nor its citations; every "under `E`" result is conditional.
- `regularityInputsILPAt_of_terminal` (InnerLimitAddressPinTerminal.lean:432) is outside this run's build targets;
  it was read, not type-checked.
- The x = 0 use inside the clearing proof (`clearingTarget_of_inputs`, Clearing.lean:225) was not traced; the
  conclusion for R6 rests on the statement of `ClearingTarget`, which has no Selmer premise.
