# rcleaves-typecheck-1128: type-checking what the RCLeaves scan left static

Base: main b8f901a1d. RC/ paths are under ZInQKernel/Contrib/OneProof/; all line numbers are at the base. Builds,
check files and outputs are in scratch/rcleaves-typecheck-1128/log.md. Every check ran with
`lake env lean` against oleans built from the base tree, with no source edits. Marks: CHECKED (a scratch
check passed; its statement is given), REFUTED, OPEN (with the obstruction).

**Manuscript errors: none found.** No `.fleet/rcleaves-typecheck-1128-verdict.md` was needed.

`E` below is the collapse condition of RC/Wiring/GenuineSwitchCollapse.lean:126 (the hypothesis of
`regularityInputsGPK_iff_of_unitFibre`, RC/Wiring/GenuineSwitchPKNonVacuity.lean:265): at every height-one
𝔭 ≠ (2) of Λ, `2 ≠ 0` in k(𝔭) and some genuine Galois Selmer datum over k(𝔭) is homotopy equivalent to
`[k --0--> k]`. The tree's docstrings call it true but unformalized (RC/Wiring/Leaves.lean:135-140). It is
refuted only for 2-power-torsion coefficients (RC/CoefModules/Collapse.lean:38–45). It is in neither the manuscript
nor its citations. Checks that assume `E` take it as an explicit hypothesis `hE : HypE`.

## Main result

| item | outcome | fold direction / verdict |
|---|---|---|
| 1a R1 (`prim_regular := PrimRegularityInputsILP`) | consumers CHECKED; ILP ⇒ PRI and HPK ⇒ PRI CHECKED; under `E`: HPK ⇔ PRI and ILP ⇒ HPK CHECKED; HPK ⇒ ILP OPEN, even under `E` | **at least as strong as the current field, relative to `E`; equivalent only if PRI ⇒ ILP (plan R10), which is open.** Without `E` no implication either way is proved. Under the fold rule R1 is not admissible as an equivalent swap at the same count |
| 1b R2 (`eq35 := Eq35InputsGenuineABoundedRP`) | consumer CHECKED; RP ⇒ RL and R ⇒ RL CHECKED; under `E`: R ⇔ RL and RP ⇒ R CHECKED; R ⇒ RP OPEN | **as R1: at least as strong relative to `E`, not shown equivalent** |
| 2a S15 (vacuity trap) | the two tree statements CHECKED as stated; the trap also reaches the current form once tied to 2-power-torsion data (new: `regularityInputsHPKActual_iff`, CHECKED); the wired HPK is not tied and is target-shaped under `E`; ILP with u ≠ 0 gives, at every height-one 𝔭 ≠ (2), some retained limit L of a moving family over some elliptic curve over some number field with H¹(L.finiteFibre 𝔭) ≠ 0, an existential untied to ILP's own witness (CHECKED); for ILP's own pinned L this is OPEN (not restated over the witness) | **whether ILP forces u = 0: OPEN** (missing theory: the Λ-adic coefficient module at 𝔭 and its cohomology) |
| 2b S16 / R6 | range of the x = 0 clause CHECKED (every final family); the tree has the predicate (`SelmerCorankOneOverK ℓ D.kfin`, RC/Skeleton/Steps.lean:155); R6 ⇐ current CHECKED (weaker); the base_zero consumers close under R6 (CHECKED); height_one and clearing close as `SelmerCorankOneOverK ℓ D.kfin → target`: the premise is sufficient (CHECKED); its necessity is read, not checked | **R6 is a gain if `RCSteps.height_one` and `RCSteps.clearing` take the premise `SelmerCorankOneOverK ℓ D.kfin`.** The skeleton has that premise where it uses them (RC/Skeleton/Skeleton.lean:152, before :159 and :170) |
| 3a G-2 | composition CHECKED; seeds exactly at `HasReference` types CHECKED (symbols zero off `HasReference`, no unit seed there; seeds at every `HasReference` type; `PreparedType ⇒ HasReference`) | route ⇒ `AuxFactorInputs W` CHECKED; **converse OPEN** (obstruction: `BudgetRealization` needs genuine `GaloisConstituentModel`s of a fixed `SourceFamily`'s readings, which an abstract alphabet and table do not provide). The route is stronger or equal |
| 3b E-9 | pinned ⇒ current CHECKED (∃-introduction; also the tree's `rc11Inputs_of_fixedLevel`); at N₀ = 0 `local_sq` ranges over every prime (CHECKED); **every `BinaryFamily 0` is constant** (new, CHECKED); the cube clause at N₀ = 0 is exactly "∀ partitionable corank-zero d ≠ 0: d odd, squarefree, `unitSym d`" (CHECKED); bullet 2 at any N implies bullet 2 at 0, and the cube clause at 0 implies it at any N (CHECKED); the fixed Kato route gives bullet 2 from its hypotheses (CHECKED); the ecurve route's check gives `EvenScalar32 (Ecurve ℓ) N L` for each L with `AppEFromKato N L`, not bullet 2 | **pinned ⇒ current; current ⇒ pinned OPEN.** At 0, bullet 2 is weaker or equal, and the cube clause stronger or equal (CHECKED); pinned ⇒ N₀ = 0 reading is OPEN (it needs cube at N₀ ℓ ⇒ cube at 0), and N₀ = 0 reading ⇒ pinned is OPEN (it needs bullet 2 at 0 ⇒ bullet 2 at N₀ ℓ). Pinning is not weaker at the same count |
| 4 G-3 | with the equality conjunct, `EvenUpperRC11Inputs W` and `∃ C₁, EvenUpper33b W C₁` CHECKED; the reverse inclusion alone suffices (monotonicity CHECKED); the forward-only sketch FAILS to elaborate (error kept), so it is OPEN on RC/ | the scan's fix (equality conjunct) confirmed in Lean. The reverse inclusion `∀ d, W.Partitionable d → partitionCertificate … d` (the reverse of the plan's sketch) also works; that it is the weakest conjunct that works is not checked |
| 5 departure 28 | the brief's term elaborates (CHECKED) | **hprimId's regularity content is redundant.** What remains is the interface identification `D.uPrim Fam 0` = the t-expansion of `uprim` |
| 6 G-1 bridge, companion route | both compositions CHECKED | G-1: genuine ⇒ current, given `CompanionLeaf W` and the branch (converse not attempted; the scan's obstructions O1–O3 stand). Companion: `exists_companion` then `companionLeaf_of` give `CompanionLeaf W` for data with `kfin := k`, the same h_* and `primes(k) ⊆ W.S` |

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
  lambdaHalfToFrac.range` (c01c) and `exists_isTExpansion_of_inLamHalf`. **Unconditionally OPEN**: the obstruction
  is producing HPK's genuine families without `E` (the check gets them from `E`); nothing checked makes `E` necessary.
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
  necessary condition (c02d, CHECKED), untied: ILP at 𝔭 gives some K, W, `Fam : MovingStageFamily W` and
  `L : MovingRetainedLimit Fam` with `1 ≤ finrank (ResAt P) ((L.finiteFibre P).toCC.homology 1)`, where W is an
  elliptic curve not tied to the witness, over any number field K. None of ILP's ties survives (Φ genuine at P, W = (Ecurve ℓ).baseChange K,
  A : AddressMovingFamily, the pin), so the same bound for ILP's own pinned L is OPEN (not restated over the
  witness). The tree derives ILP at 𝔭 from terminal data (`regularityInputsILPAt_of_terminal`,
  RC/Wiring/InnerLimitAddressPinTerminal.lean:432, a sufficient condition: a genuine realization of L's finite
  fibre, `Dfin` with nonzero class and coordinate u, and dim H¹ = 1). That module is outside this run's build
  targets, so it is read here, not type-checked. Realizing those data is the plan's R10.

**Conclusion (R1).** Relative to `E`: HPK ⇔ PRI ⇐ ILP. So R1 is **stronger or equivalent**, and equivalent exactly
when PRI ⇒ ILP, which needs R10. Without `E`: ILP ⇒ PRI ⇐ HPK, with no implication between ILP and HPK in either
direction (both OPEN). R1 becomes admissible once HPK ⇒ ILP is proved. Since HPK ⇒ PRI is unconditional (c01b),
PRI ⇒ ILP (plan R10) suffices, and nothing checked makes `E` necessary for it; `E` is needed only to call the swap
an equivalence. As it stands R1 is not admissible. It is admissible as an add-only variant.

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
  [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} → ∃ (K : Type) (_ : Field K) (_ : NumberField K)
  (W : WeierstrassCurve K) (_ : W.IsElliptic) (Fam : MovingStageFamily W) (L : MovingRetainedLimit Fam),
  1 ≤ finrank (ResAt P) ((L.finiteFibre P).toCC.homology 1)`. The existential is untied: W is an elliptic curve not tied to the witness,
  over any number field, and none of ILP's ties to its own witness survives. So ILP with u ≠ 0 implies only that
  for every height-one 𝔭 ≠ (2), some such finite fibre has nonzero H¹ at 𝔭; that ILP's own pinned finite fibres have
  nonzero H¹ is OPEN (not restated over the witness).
- **Does either form force u = 0?** The current form does not, given `E` (c01c). **For ILP: OPEN.** The tree
  has no non-vacuity theorem with u ≠ 0. `primRegularityInputsILP_of_uPrim_zero` (InnerLimitAddressPin.lean:636)
  covers u = 0 only, and the terminal reduction (InnerLimitAddressPinTerminal.lean:432) needs a genuine realization of
  L.finiteFibre 𝔭 with dim H¹ = 1. The missing theory is the one Collapse.lean:40-45 names: the 𝔭-fibre of the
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
  - height_one and clearing close with the premise; the premise is sufficient, CHECKED (c02h):
    `SelmerCorankOneOverK ℓ D.kfin → HeightOneTarget D` and `SelmerCorankOneOverK ℓ D.kfin → ClearingTarget D`;
    its necessity is read, not checked. At x ≠ 0, R6 gives `InLamHalf (D.uTilde F x)` unconditionally.
  - **What the consumers would need:** `RCSteps.height_one` and `RCSteps.clearing` restated with the premise
    `SelmerCorankOneOverK ℓ D.kfin`, as `RCSteps.base_zero` already is. `fixedFieldPackage_of_steps` would pass
    its own `hSelK` (Skeleton.lean:152). This changes the RCSteps interface, not a frozen chain file. Stopped
    here, as the brief asks.

## Item 3: G-2 and the E-9 pin

### (a) G-2

- **Composition, CHECKED (c03a):** `auxFactorInputs_of_compatible_partition P hS hL hReal hpart : AuxFactorInputs
  W` (RC/AuxInputs/Assembly.lean:161; target RC/Wiring/AuxFactor3.lean:89), with variables `P : SourceFamily W L`,
  `hS : SupportSpec W`, `hL : LstarTarget W.toRCData`, `hReal : ∀ τ h B, (P τ h).BudgetRealization hS B`,
  `hpart : ∀ d, partitionCertificate W hS (symbolFamily P hS) d → W.Partitionable d`. Statuses as in the scan:
  `P` from `sourceFamily_of_prints` (Assembly.lean:81: print-new `WaldspurgerNonvanishing`, `WaldspurgerCor2`,
  `RamseyAlgebraicModel`, Prints `bcdt`, proved `HasseConvergence`, data `hcond`, `EvenLowerBound` from (3.2));
  `hS` proved; `hL` proved; `hReal` open; `hpart` data.
  Citations, UNVERIFIED: `WaldspurgerNonvanishing`: `waldspurgerICM` Theorem 1 and Proposition 1 (tex 7832);
  `waldspurger` Proposition 18, pp. 466-467 (tex 7833). `WaldspurgerCor2`: `waldspurger` Corollary 2, pp. 483-484
  (tex 7960, 7971). `RamseyAlgebraicModel`: `ramsey` Definition 3.1 and Theorem 4.2 (tex 8042).
- **Seeds, CHECKED (c03b, in c03c_G2E9.lean):** `symbolFamily_eq_zero : ¬ HasReference W τ → symbolFamily P hS τ = fun _ => 0`;
  `symbolFamily_eq_source : (h : HasReference W τ) → symbolFamily P hS τ = (P τ h).symbol hS`;
  `no_unitSeed_of_not_hasReference : ¬ HasReference W τ → ¬ ∃ Γ, IsUnitSeed (evenSign W.S) (symbolFamily P hS τ)
  Γ`; at every `HasReference` type a unit seed exists (from `rules_and_seed` and `hReal`); and `PreparedType W
  (evenTypes W.S hS.1) τ → HasReference W τ` (`prepared_hasReference`, Source.lean:31). So the route has seeds at
  exactly the `HasReference` types.
- **Converse (`AuxFactorInputs W` ⇒ the route's inputs): OPEN.** `AuxFactorInputs` is existential in the
  alphabet `L`, type data `T` and table `A`, constrained only by rules, vanishing off filters, seeds at
  prepared types and the forward certificate. The route needs a `SourceFamily W L` over `SqClass (conductor
  W.S)` and, for every reference type and budget B, a `BudgetRealization`: a `GaloisConstituentModel` of the
  source's reading with Fourier and theta data and a coefficient comparison (Assembly.lean:45-55). None of this
  can be produced from `A`. Nor was it refuted: a refutation would need a W with `AuxFactorInputs W` and no
  realizations, which needs a non-existence theorem for the genuine models that the tree does not have.

### (b) E-9

- **pinned ⇒ current, CHECKED (c03c):** `rc11_of_pinned : EvenUpperRC11InputsPinned W → EvenUpperRC11Inputs W`
  (`EvenUpperRC11InputsPinned` is the field with `N₀ := EvenUpperText.N₀ ℓ`, Faithful.lean:43). The tree's own
  pinned form gives the same (`rc11Inputs_of_fixedLevel`, Faithful.lean:254, CHECKED).
- **The N₀ = 0 reading, CHECKED.** `(p : ℕ) ∣ 2 * 0` for every prime (c03d), so `local_sq` asks h_x·h_0 to be a
  square in every ℚ_p. New lemma `binaryFamily_const_of_zero (fam : Even.BinaryFamily 0) (x) : fam.h x = fam.h
  0` (c03e, through c03c's final file): v_p(h_x h_0) is even for every p, so squarefreeness gives v_p(h_x) =
  v_p(h_0) for every p, hence |h_x| = |h_0|, and `sign` gives equality. At N₀ = 0:
  - cube clause, CHECKED (`cube0_iff`): equivalent to `∀ d ≠ 0, W.Partitionable d → Z2Corank (selmerTwoPower
    (Etw ℓ d)) 0 → Odd d ∧ Squarefree d ∧ unitSym d`. Every partitionable corank-zero d must itself be a unit
    of the supplied predicate (and then, by (3.3a), have L_*(d) ≠ 0 and v₂ L_*(d) ≤ 2ω(d) + C₀);
  - bullet 2: `EvenScalar32 (Ecurve ℓ) 0 L` quantifies only over constant families, so it reduces to
    single-parameter statements (an inference, not checked). CHECKED (`evenScalar32_zero_of`):
    `EvenScalar32 (Ecurve ℓ) N L → EvenScalar32 (Ecurve ℓ) 0 L` at every N. The cube clause at 0 implies the cube
    clause at every N (`cubeN_of_cube0`, CHECKED).
  At 0, bullet 2 is weaker or equal, and the cube clause stronger or equal (CHECKED). pinned ⇒ N₀ = 0 reading is
  OPEN (it needs cube at N₀ ℓ ⇒ cube at 0); N₀ = 0 reading ⇒ pinned is OPEN (it needs bullet 2 at 0 ⇒ bullet 2 at
  N₀ ℓ). **current ⇒ pinned: OPEN.** The obstruction: the current field's witness N₀ is arbitrary, and the tree
  has no map of binary families or of (3.2) between levels; the inclusion `BinaryFamily 0 ⊆ BinaryFamily N` is the
  run's scratch definition `binaryFamilyOfZero` (c03g), not in the tree.
- **Alternative routes, CHECKED (c03h).** `(evenScalar32_of_kato_fixed hK hcm hB hℓ C hCW hE).2` with
  `scalar32_iff_even` gives `∀ L, L.Lstar = W.Lstar → EvenScalar32 (Ecurve ℓ) (N₀ ℓ) L` (bullet 2 of the pinned
  form). `evenScalar32_of_kato_ecurve hK hcm hℓ hN hE : EvenScalar32 (Ecurve ℓ) N L` at any N ≠ 0. Hypotheses:
  `KatoZetaLeaf` (PRINT in the tree's lane RC9 vocabulary; not a kinds.tsv row and not in `Prints`; `kato`
  Theorem 13.4(2) and 13.5(2) (tex 1884-1886), and Proposition 8.12 (tex 6895), UNVERIFIED); `CMjInteger` (GLUE;
  no row); `PoleS12.BCDTThmA` (from `Prints.bcdt`; bibitem `bcdt`, Theorem A, UNVERIFIED); `AppEFromKato (N₀ ℓ) C`
  (ELLIOT, open: App E, tex 6846-7787); for the fixed route also `C : CentralNormalization (Ecurve ℓ)` and
  `hCW : C.Lstar = W.Lstar` (C comes from `LstarNormalized`, through the instance that `pre.odd_staged` supplies,
  and `AppEFromKato` must hold at that C), and for both routes hl : 0 < ℓ (`hℓ` in the terms above; from `Adm ℓ`).
  These add rows; they are a route, not a fold gain.

## Item 4: G-3's equality

- **CHECKED (c04a):** with `hP : W.Partitionable = partitionCertificate W hS (symbolFamily P hS)`,
  `rc11Inputs_of_sourceFamily … ` rewritten by `withPartitionCertificate_eq hS _ hP` gives `EvenUpperRC11Inputs
  W`, and `evenUpper33b_of_sourceFamily …` gives `∃ C₁, EvenUpper33b W C₁`.
- **Monotonicity, CHECKED (c04b, in c04_G3.lean):** `rc11_of_reverse (hrev : ∀ d, W.Partitionable d → partitionCertificate W hS
  A d) : EvenUpperRC11Inputs (withPartitionCertificate W hS A) → EvenUpperRC11Inputs W`, and the composition with
  `rc11Inputs_of_sourceFamily` under `hrev` alone.
- **Forward-only (the plan's sketch): fails to elaborate (c04c).** The cube clause's hypothesis needs the
  certificate from `W.Partitionable d`. Error, whole:
  ```
  c04b_G3_forward.lean:17:55: error: Application type mismatch: The argument
    hp
  has type
    W.Partitionable d
  but is expected to have type
    (withPartitionCertificate W hS A).Partitionable d
  in the application
    h3 d hd hp
  ```
  This is a failed attempt, not a refutation. It agrees with the scan's abstract check c04. For the fused leaf
  the cheapest faithful conjunct is the equality (aux_factor uses the forward inclusion, even_upper the
  reverse one).

## Item 5: departure 28 (base_zero's hprimId)

- **CHECKED (c05a):** for `M : BaseZeroCoreText D Fam P` and `hSel : SelmerCorankOneOverK ℓ D.kfin`,
  `coord_regular rhoT rhoT_maximalIdeal M.Dm (hcentral_of_selmer hSel M.central) M.z (rowOf (baseLam M.pd2 M.ψ
  M.cz) M.e2) M.uprim M.hu` elaborates, with type `∃ u₀ : Rings.LambdaT, algebraMap Rings.LambdaT (FractionRing
  Uniform.Lambda) u₀ = M.uprim ∧ Central.IsClassFunctionalCoord (M.Dm.map rhoT) (fun i => rhoT (M.z i)) (fun i
  => rhoT (rowOf … i)) (rhoT u₀)`. Packaged as `BaseZeroCoreText.uprim_regular` (c05b), which does not use
  `hprimId`. `M.toCore hSel` elaborates (c05c).
- **So hprimId's regularity content is redundant.** The regularity of `uprim` at (t), and the residue of its
  integral representative as the central coordinate, follow from `central`, `hu` and the leaf's premise. This is
  the text's local argument (tex 4362–4369) already in the tree.
- **What remains of departure 28:** the identification of the interface series `D.uPrim Fam 0` with the
  t-expansion of `uprim`. Given the regularity, `IsTExpansion uprim U` determines U (`IsTExpansion.unique_right`,
  RC/Wiring/Uniform.lean:122). The text fixes it by "for the same coordinates as above" (tex 4334–4335), and the
  discharger chooses the data (RCLeaves.data, Leaves.lean:604–606). Nothing else in the field is
  conclusion-shaped. The regularity of `D.uPrim F x` at t = 0 is part of the interface's type (`PowerSeries`,
  RC/Skeleton/Steps.lean:115), an already recorded departure, and is not added by hprimId. The vanishing
  u_{prim,0}(0) = 0 is not in hprimId: it comes from `limit` and the Heegner data through `baseZero_core`.
  **Departure 28 should be reworded as "interface identification (definition)", not conclusion-shaped.**

## Item 6: the G-1 bridge and the companion route

- **G-1, CHECKED (c06a):** `addressDensityLeaf_of_genuineEven hcomp hbranch h : AddressDensityLeaf W`
  (RC/EvenReading/DensityLeaf.lean:68) for `hcomp : CompanionLeaf W` (an RCLeaves field, `post.companion`),
  `hbranch : ¬ W.OddEmptyUnit` (the branch, given) and `h : AddressDensityLeafGenuineEven W` (:58; open). The
  source part, CHECKED (c06b): `genuineEvenSource_for_labels` (:30) gives `C`, `hk`, `S` with
  `GenuineEvenSource C hk S` from print-new `WaldspurgerNonvanishing`, `WaldspurgerCor2`, `RamseyAlgebraicModel`
  (bibitems and theorem numbers as in item 3(a), UNVERIFIED), `PoleS12.BCDTThmA` (Prints
  `bcdt`, Theorem A, tex 1092), proved `HasseConvergence`, `CompanionLeaf W`, the branch and
  `LstarNormalized W.toRCData` (proved, `lstarNormalized_of_instance`). Direction: genuine ⇒ current.
- **Companion, CHECKED (c06c):** from `exists_companion` (ZInQKernel/Contrib/CloudB3RC53/Companion/Leaf.lean:79;
  hypotheses `HoffsteinLuo` proved from field `hlPrint` (`hl` p. 436, tex 9996, UNVERIFIED), `BFHTwistSign` proved,
  `BCDTThmA` Prints, `RootNumber (Ecurve ℓ) (-1)` proved from Dokchitser-Dokchitser (`dd` Theorem 1.8, tex 1794,
  UNVERIFIED) and Selmer corank one, the support
  conditions data), `∃ k, (∀ p ∈ S, ¬ (p : ℤ) ∣ k) ∧ ∀ W, W.hstar = hstar → W.kfin = k → LstarTarget W.toRCData →
  (∀ p, p.Prime → (p : ℤ) ∣ W.kfin → p ∈ W.S) → CompanionLeaf W` (through `companionLeaf_of`, :116). Note the
  order of choices this makes explicit: `exists_companion`'s k avoids its base support S, while `CompanionLeaf`
  needs k's primes in `W.S`. So `W.S` must be a support enlarged after k is chosen, as the scan's companion row
  says.

## Checks

| item | declarations (file:line) | statement checked | outcome | conclusion |
|---|---|---|---|---|
| 1a | `heightOneTarget_of_ILP` InnerLimitAddressPin.lean:630, `primRegularityInputs_of_ILP` :626, `baseZeroTarget_of_LF` CommonCoordinate6.lean:124 | `(hq : PostLeaves W) (hI : PrimRegularityInputsILP W.toRCData) : HeightOneTarget W.toRCData ∧ BaseZeroTarget W.toRCData` | passed (c01) | R1 feeds both sites |
| 1a | `primRegularityInputs_of_HPK` GenuineSwitchHPK.lean:243 | `PrimRegularityInputsHPK D → PrimRegularityInputs D`, and the same from ILP | passed (c01) | both ⇒ PRI |
| 1a | `regularityInputsGPK_iff_of_unitFibre` GenuineSwitchPKNonVacuity.lean:265, `regularity_GPK_to_HPK` GenuineSwitchHPK.lean:222 | `HypE → (RegularityInputsHPK u ↔ u ∈ lambdaHalfToFrac.range)` | passed (c01) | HPK target-shaped under E |
| 1a | `exists_isTExpansion_of_inLamHalf` Uniform.lean:751 | `HypE → PrimRegularityInputs D → PrimRegularityInputsHPK D` | passed (c01) | PRI ⇒ HPK under E |
| 1a | — | `HypE → PrimRegularityInputsILP D → PrimRegularityInputsHPK D` | passed (c01) | ILP ⇒ HPK under E |
| 1b | `Eq35InputsGenuineABoundedR.toRL` GenuineEq35ILP.lean:123, `…RP.toRL` :131, `eq35Target_of_inputsARP` :173 | `R → RL`, `RP → RL`, `HypE → RL → R`, `HypE → RP → R`, `RP → Eq35Target W` | passed (c01) | R2 as R1 |
| 2a | `regularityInputsActual_iff` Collapse.lean:307, `isEmpty_genuineSwitchDataPK_of_h1_eq_zero` GenuineSwitchPK.lean:229 | the two statements verbatim | passed (c02r) | confirmed |
| 2a | `fiberDim_eq_h1` SharedStrict.lean:246, `TwoTermStage.one_le_fiberDim_of_ne_zero` UniformSwitch.lean:87 | `HomologySwitchDataPK Φ ι ρ u → 1 ≤ finrank k ((selCx (Φ.fibre Φ.actual)).toCC.homology 1)` | passed (c02r) | - |
| 2a | `subsingleton_selCx_galois` Collapse.lean:190, `subsingleton_of_two_pow_smul` :118 | `RegularityInputsHPKActual u ↔ u = 0` | passed (c02r) | trap reaches HPK when tied |
| 2a | `InnerLimitSwitchPinned.fiberDim_eq_pinned` InnerLimitAddressPin.lean:460 | `RegularityInputsILP ℓ h k u → u ≠ 0 → ∀ P, height 1, ≠ (2) → ∃ … L, 1 ≤ finrank (H¹ (L.finiteFibre P))` | passed (c02r) | necessary condition for ILP |
| 2b | `PrimRegularityInputsHPK` GenuineSwitchHPK.lean:237 | the x = 0 instance at every final family | passed (c02r) | S16 range |
| 2b | `baseZeroInputsCST_of_leaf` BaseZeroAssembly/Assembly.lean:172, `clearingTarget_of_G3Q2` ClearingFull.lean:104 | R6 ⇐ HPK; R6 + hSel ⇒ HPK; R6 ⇒ BaseZeroTarget; R6 ⇒ BaseZeroInputsCST; R6 ⇒ (hSel → HeightOneTarget), (hSel → ClearingTarget); R6 ⇒ InLamHalf at x ≠ 0 | c02: `Unknown identifier BaseZeroAssembly.BaseZeroInputsCST` (the namespace was wrong); c02r (namespace fixed): passed | R6 closes base_zero; height_one and clearing close with the premise (its necessity is read, not checked) |
| 3a | `auxFactorInputs_of_compatible_partition` AuxInputs/Assembly.lean:161 | `(P hS hL hReal hpart) : AuxFactorInputs W` | passed (c03c_G2E9.lean) | composition holds |
| 3a | `symbolFamily` Assembly.lean:91, `prepared_hasReference` Source.lean:31, `rules_and_seed` Assembly.lean:60 | `¬ HasReference W τ → symbolFamily P hS τ = fun _ => 0`; `HasReference W τ → symbolFamily P hS τ = (P τ h).symbol hS`; no unit seed off `HasReference`; a seed at every `HasReference` type; `PreparedType … τ → HasReference W τ` | passed (c03c_G2E9.lean) | seeds exactly at `HasReference` |
| 3b | `rc11Inputs_of_fixedLevel` Faithful.lean:254 | `EvenUpperRC11InputsPinned W → EvenUpperRC11Inputs W`; `FixedLevelInputs W → EvenUpperRC11Inputs W` | passed (c03c_G2E9.lean) | pinned ⇒ current |
| 3b | `BinaryFamily` EvenSource.lean:147 (`local_sq` :155) | `(p : ℕ) ∣ 2 * 0`; `∀ fam : BinaryFamily 0, ∀ x, fam.h x = fam.h 0`; `cube0_iff`; `EvenScalar32 (Ecurve ℓ) N L → EvenScalar32 (Ecurve ℓ) 0 L`; cube at 0 ⇒ cube at N | c03_G2E9.lean (rerun): `omega could not prove the goal` (`push_cast` had turned the casts into `padicValRat`), sorry in two declarations; c03b_G2E9.lean: `linarith failed` (same cause); c03c_G2E9.lean: passed (errors whole in the log) | N₀ = 0 reading settled |
| 3b | `evenScalar32_of_kato_fixed` AppE32Fixed/Fixed.lean:28, `evenScalar32_of_kato_ecurve` GlueSweep/EvenKato.lean:31, `scalar32_iff_even` Faithful.lean:206 | bullet 2 at `N₀ ℓ` for every L with `L.Lstar = W.Lstar`; `EvenScalar32 (Ecurve ℓ) N L` at N ≠ 0 | passed (c03c_G2E9.lean) | the fixed route gives bullet 2; the ecurve route gives `EvenScalar32 (Ecurve ℓ) N L` for each L with `AppEFromKato N L`, not bullet 2 |
| 4 | `rc11Inputs_of_sourceFamily` Application.lean:253, `evenUpper33b_of_sourceFamily` :263, `withPartitionCertificate_eq` AuxInputs/Assembly.lean:142 | with `hP` (equality): `EvenUpperRC11Inputs W`, `∃ C₁, EvenUpper33b W C₁`; with `hrev` alone: `EvenUpperRC11Inputs W` | passed (c04) | equality or reverse inclusion suffices |
| 4 | same | forward inclusion only ⇒ `EvenUpperRC11Inputs W` | c04b_G3_forward.lean: `Application type mismatch … hp has type W.Partitionable d but is expected to have type (withPartitionCertificate W hS A).Partitionable d` | sketch does not elaborate |
| 5 | `coord_regular` Coordinate47.lean:114, `hcentral_of_selmer` BaseZeroLimit/Central.lean:177, `rhoT`/`rhoT_maximalIdeal` Rings/LambdaT.lean:65, :81, `rowOf`/`baseLam` BaseZeroLam/Lam.lean:121, :65 | the brief's term, type `∃ u₀ : LambdaT, algebraMap _ _ u₀ = M.uprim ∧ IsClassFunctionalCoord (central)` | passed (c05) | hprimId's regularity redundant |
| 6 | `addressDensityLeaf_of_genuineEven` DensityLeaf.lean:68, `genuineEvenSource_for_labels` :30, `exists_companion` Companion/Leaf.lean:79, `companionLeaf_of` :116 | the bridge; the source from the prints; `∃ k, … ∀ W, W.hstar = hstar → W.kfin = k → LstarTarget → primes(k) ⊆ W.S → CompanionLeaf W` | passed (c06) | routes type-check |

The theorems whose axioms the log prints in their final runs (`primHPK_of_ILP_of_E`, `eq35R_of_RP_of_E`,
`regularityInputsHPKActual_iff`, `RegularityInputsILP.need`, `BaseZeroCoreText.uprim_regular`,
`binaryFamily_const_of_zero`, `cube0_iff`) depend on `[propext, Classical.choice, Quot.sound]` only; no axioms are
printed for the other checks.

## Corrections to the scan and the plan

Scan (docs/research/rcleaves-scan-1128.md at 7e0de2e0):

| claim | verdict here |
|---|---|
| "The regularity clauses of eq35 and prim_regular reduce to u ∈ Λ[1/2] plus hE" (structural finding 2) | UNCHECKED → **CHECKED** (c01c, c01f) |
| D11 / S15: the trap | CHECKED for the finite-data tie; **extended**: the same collapse holds for the current HPK form when tied (c02c). Whether the trap reaches ILP is OPEN |
| D8 (scope: the x = 0 base clause asked at every final family) | UNCHECKED → **CHECKED** (c02f: the x = 0 clause ranges over every final family) |
| G-2 (route, seeds exactly at `HasReference` types; converse not derivable) | composition and seed placement UNCHECKED → **CHECKED**; converse stays not derived (**OPEN**, obstruction `BudgetRealization`) |
| E-9 pinned ⇒ current; at N₀ = 0 families are constant, bullet 2 concerns constant families, the cube clause becomes "every partitionable corank-zero d satisfies `unitSym d`" | UNCHECKED → **CHECKED** (constancy proved, `binaryFamily_const_of_zero`); the cube clause also forces d odd and squarefree; at 0, bullet 2 is weaker or equal, and the cube clause stronger or equal (CHECKED: bullet 2 at N ⇒ at 0; cube at 0 ⇒ at N); "neither form implies the other" stays UNCHECKED |
| E-9: each alternative route gives bullet 2, modulo `AppEFromKato` | fixed route: UNCHECKED → **CHECKED**; ecurve route: stays UNCHECKED (its check gives `EvenScalar32 (Ecurve ℓ) N L` for each L with `AppEFromKato N L`, not bullet 2) |
| G-3 "refuted as sketched; V with the equality conjunct" | The equality conjunct, or the reverse inclusion alone, gives `EvenUpperRC11Inputs W`: CHECKED (c04_G3.lean). The forward inclusion alone fails to elaborate (c04b_G3_forward.lean), so that implication is OPEN on the RC/ declarations; the scan's refutation holds for its abstract restatement. |
| departure 28 (hprimId conclusion-shaped) | **REFUTED**: the scan's premise that the other fields cannot derive the regularity (D-BZ5), by c05b; departure 28 shrinks to the interface identification `D.uPrim Fam 0` = t-expansion of `uprim`; reword as definition. |
| G-1 bridge (genuine ⇒ current) and the companion route (`exists_companion` + `companionLeaf_of`) | UNCHECKED → **CHECKED** (c06) |

Plan (appendix-plan-1128.md, second pass), rows in its format:

| # | field | departure | kind |
|---|---|---|---|
| S10 | base_zero | CHECKED (typecheck-1128 c02h): the consumer `baseZeroInputsCST_of_leaf` closes under R6 (`BaseZeroInputsCST D` from `h47`, R6 and the leaf inputs), since it needs `HeightOneTarget` only under `SelmerCorankOneOverK ℓ D.kfin`; base_zero still depends on prim_regular | coupling (read from baseZeroInputsCST_of_leaf's signature); closes under R6 (CHECKED, c02h) |
| S14 | eq35, prim_regular | CHECKED (typecheck-1128 c01): under `E`, `RegularityInputsHPK u ↔ u ∈ Λ[1/2]`, `PrimRegularityInputsHPK ↔ PrimRegularityInputs`, `Eq35InputsGenuineABoundedR ↔ …RL` | conclusion-shaped; holds under `E` (CHECKED, c01) |
| S15 | prim_regular | CHECKED: tied to 2-power-torsion actual fibres, the two forms checked collapse to u = 0: `GenuineSwitchData` (`regularityInputsActual_iff`, c02a) and `HomologySwitchDataPK` (`regularityInputsHPKActual_iff`, c02c); the wired HPK is not tied. ILP with u ≠ 0 gives, at every odd height-one 𝔭, some retained limit L over some elliptic curve and number field with H¹(L.finiteFibre 𝔭) ≠ 0, untied to ILP's own witness (CHECKED); for ILP's own pinned L this is OPEN; whether ILP forces u = 0 is OPEN | trap; refined |
| S16 | prim_regular | CHECKED: the x = 0 clause ranges over every final family; its consumers are base_zero (has the corank premise), height_one and clearing (used in the skeleton only after `hSelK`, Skeleton.lean:152) | scope; for the owner |
| S24 | base_zero / hprimId (scan departure 28) | typecheck-1128 c05: `hprimId`'s regularity at (t) is derivable from `central`, `hu` and `SelmerCorankOneOverK` (`coord_regular` ∘ `hcentral_of_selmer`, CHECKED); it adds only the interface identification `D.uPrim Fam 0` = t-expansion of `uprim` | definition (interface identification) |

- R1. CHECKED: consumers. Fold direction: ILP ⇒ PRI; under `E`, HPK ⇔ PRI, so ILP ⇒ HPK; HPK ⇒ ILP OPEN (needs R10). **Stronger-or-equal relative to `E`; not an equivalent swap as it stands.**
- R2. Same as R1, through RL (`Eq35InputsGenuineABoundedRL`): R ⇔ RL under `E`; RP ⇒ RL; RL ⇒ RP OPEN.
- G-2. CHECKED: route ⇒ `AuxFactorInputs W`, seeds exactly at `HasReference` types. Converse OPEN (`BudgetRealization`).
- G-3. CHECKED with `W.Partitionable = partitionCertificate W hS (symbolFamily P hS)`, or the reverse inclusion alone; the forward-only sketch does not elaborate.
- E-9. CHECKED pinned ⇒ current; current ⇒ pinned OPEN; at N₀ = 0 the current field has constant families (CHECKED), so it is not a faithful reading; pinning is not weaker (owner's call).
- R6. CHECKED weaker. base_zero closes; `RCSteps.height_one` and `RCSteps.clearing` close with the premise
  `SelmerCorankOneOverK ℓ D.kfin`: the premise is sufficient (CHECKED); its necessity is read, not checked (cheap;
  skeleton has it at :152). Not a change to a frozen chain file.

## Manuscript check

| step | tex | verdict |
|---|---|---|
| regularity "also holds at the unknown full-corank-one base" | 4922–4923 | OK (the scope is full corank one; the Lean field asks more, S16) |
| "The same proof applies at the unknown full-corank-one base … rank-one start" | 5196–5199 | OK as a sketch; unverified in Lean beyond the base_zero route |
| "u_{prim,0}(0) = ũ₀(0) = 0 for the same coordinates as above. The primitive coordinate is regular at (t) by the local argument below" | 4334–4336 | OK (regularity: the local argument is `coord_regular`, CHECKED on the leaf's fields; "same coordinates": an interface identification) |
| "This proves regularity at (t) and u_{prim,0}(0) = 0 directly" | 4368-4369 | OK for the regularity's local argument at tex 4362-4369 (CHECKED, c05, which starts from the given two-term `Dm`); the Smith/semicontinuity step at tex 4353-4361 is not covered; the vanishing rests on (4.5) and the height formula, not rechecked here |

## Known issues

- `E` is unformalized and in neither the manuscript nor its citations; every "under `E`" result is conditional.
- `regularityInputsILPAt_of_terminal` (InnerLimitAddressPinTerminal.lean:432) is outside this run's build targets;
  it was read, not type-checked.
- The x = 0 use inside the clearing proof (`clearingTarget_of_inputs`, Clearing.lean:225) was not traced; the
  conclusion for R6 rests on the statement of `ClearingTarget`, which has no Selmer premise.
- Rule breach: the first run of check c03 started while build target 10 was still running, so two of this run's
  Lean processes overlapped for about a second (the check failed at the import; log, "Rule breach"). Every other
  build and check ran alone.
- The run kept neither the item order nor one commit per item: items 1-2 share one commit, items 3-5 another, and
  c05 (item 5) was already logged in the items 1-2 commit, while that commit's report showed item 5 as pending. No
  result depends on it.
- `binaryFamily_const_of_zero` and `cube0_iff` are scratch theorems over the tree's definitions; they are not in
  the tree.
