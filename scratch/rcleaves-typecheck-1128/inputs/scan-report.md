# rcleaves-scan-1128: the RCLeaves step fields against the manuscript (read-only scan)

Base: main 4cf2d1088910d977abc50cd341cc07b794ec1336. Manuscript: `diophantine_zq.tex` (11259 lines) at that commit.
Inputs (md5-checked, committed under scratch/rcleaves-scan-1128/inputs/): the roadmap desk's
appendix-plan-1128.md, the reviewer's keys.md and rc-steps.tsv. The results log is
scratch/rcleaves-scan-1128/log.md. Lean paths starting with `RC/` are under `ZInQKernel/Contrib/OneProof/`.
Direction (the owner, verbatim): "Let's make sure we are also following Elliot's original manuscript
there are still several assumptions that need to be decomposed following his appendix".

## Manuscript error (reported first)

**tex 2360–2366 and 10131–10132: the claim "seeds for every total type" is false as written.** At a negative
total type whose filter has root number −1 (half of these types: v₃(N(E_ℓ)) = 1 because the reduction at 3 is
multiplicative, so the type's class at 3 flips χ_d(−N)), every central value in the filter vanishes, so the type
has no source and no unit seed. The proof uses only the type that actually occurs (2384–2385, 10139). That type
has L_*(hk') ≠ 0, so the step is repaired by restricting to types whose filter contains a nonzero central value.
The Lean already makes this restriction (`PreparedType`, `HasReference`). Details: section "Departure 6" below and
.fleet/rcleaves-scan-1128-verdict.md.

## Main result

**Build blocker.** No `RC/` module has an olean in this worktree (the closure of `RC/Wiring/Leaves.lean` lacks
637 of 2505 oleans), and the brief forbids `lake build`. An attempt to borrow another lane's oleans through an
appended `LEAN_PATH` fails, because Lean resolves the package root in the first search-path entry (log, check c01).
So **no implication against an `RC/` declaration was type-checked**. Every route below was read in the source at
the stated line and is marked UNCHECKED. The one check that ran (c04) is an abstract restatement of the G-3
composition.

**Per step field, item 1 (the plan's appendix routes; every implication UNCHECKED):**

| field | confirmed (V) | refuted | UNCHECKED-only |
|---|---|---|---|
| address (G-1, G-4) | bridge `addressDensityLeaf_of_genuineEven` (genuine ⇒ current); `kSplitSeed_of_packets` as a projection with ∃ O B | G-1 as an equivalent swap (converse blocked: the reading is pinned, m₁ must avoid k, three prints outside `Prints`); G-4's "old source at d_k is G.2's EvenSource" (needs \|k\| to be a unit of that source) | all Lean compositions |
| aux_factor (G-2) | `auxFactorInputs_of_compatible_partition` route (stronger; seeds exactly at `HasReference` types) | "removes departure 6" (it does not; departure 6 is a manuscript correction) | — |
| even_upper (G-3, E-9) | G-3 with an equality conjunct on `Partitionable`; `evenScalar32_of_kato_fixed`/`_ecurve` give bullet 2 modulo `AppEFromKato` and two prints outside `Prints`; pinning N₀ is stronger (owner's call) | G-3 as sketched (the forward certificate inclusion does not pass to W; abstract check c04 PASSED) | — |
| stage_support (F-2) | discharge by data construction (`stageSupport_withPreparedStagesSeparated`); `withParamIndices` commutes with it (disjoint fields) | — | — |
| companion (f) | full route in the tree (`exists_companion` + `companionLeaf_of`); support conjunct is data | — | caveat: the text's k is an even unit, `exists_companion`'s k is not (new departure 23) |

**Per step field, item 2 (the second pass; 45 clauses):**

| field (keys) | clauses | Q1 complete | Q1 conditional or partial | Q2 (all partial) | decomposed (Q3) | no complete route |
|---|---|---|---|---|---|---|
| calibration (§8.5) | 11 | 4 (C2, C5 in Branch 2; C4, C8 by free witnesses) | 3 | 2 | 7 | 7 (C7 `hmilne`, the Milne I.7.3 core, has no producer) |
| eq35 (§7.4, 8.5, 9.1, 9.4) | 6 | 0 | 1 | 4 | 6 | 6 |
| prim_regular (§7.6, 8.5, 9.4) | 8 | 0 | 8 (one route: `hE` + Λ[1/2]) | 2 | 8 | 8 |
| base_zero (§8.1, 8.4, 8.5) | 8 | 1 | 5 | 2 | 6 | 7 |
| common_coordinate (§8.5) | 6 | 3 | 3 (`commonCoordinateInputsNF_of_genuineS`) | 2 | 3 | 3 |
| clearing_model (§8.3, 8.4, 9.5, 9.6) | 6 (+ (5.9), proved) | 0 | 2 | 4 | 5 | 6 |
| **total** | **45** | **8** | **22** | **16** | **35** | **37** |

Every clause without a complete route is decomposed except calibration C11 (a wrapper) and clearing CL1 (a
definition). In the counts' sense, unresolved (no complete route, no decomposition) is **0**. The decompositions
end in ELLIOT steps, prints as the manuscript cites them (UNVERIFIED), GLUE readings and a few ON THE SPOT steps.

**Structural findings of the second pass.**
1. **calibration is (4.6) itself up to existential matrices.** Every clause but `hmilne` has free witnesses, and
   at a trivial family the model is built from `hmilne` alone (`nonempty_calibrationModelH_of_milne`,
   RC/Wiring/CalibrationLeaf3Witness.lean:222). The Edixhoven print is never exercised as stated (departure 26).
2. **The regularity clauses of eq35 and prim_regular reduce to `u ∈ Λ[1/2]` plus `hE`.** `hE`: a genuine
   one-stage residue fibre at each height-one 𝔭 ≠ (2). It is open, and is in neither the manuscript nor its
   citations. It is refuted only for 2-power-torsion coefficients (RC/CoefModules/Collapse.lean:38–45). `u ∈ Λ[1/2]`
   is Elliot's own conclusion (tex 5190–5194).
3. **base_zero's `hprimId` builds in the regularity of u_{prim,0} at t = 0** (`IsTExpansion`), which is part of
   the lemma's own conclusion (tex 4362–4368).
4. **The reviewer's rc-steps.tsv resolves `CalibrationInputsP` to the CalPoint namesake** (RC/Wiring/CalPointBlockZ.lean:398),
   a stronger upstream leaf. The field reduces through `Wiring.CalibrationInputsP`
   (RC/Wiring/CalibrationPrints.lean:405). 78 rows are affected.

## Plan routes, checked (item 1)

Notation: "⇒" is an implication between the leaf forms, given the other RCLeaves fields and `Prints`. All
implications are UNCHECKED (build blocker) unless marked otherwise. Statuses of hypotheses: **proved** (a theorem
at main, from `Prints` and RCLeaves fields), **Prints** (a field of `Prints`,
ZInQKernel/Contrib/CloudB3RC53/Prints.lean:74: bcdt, kolyvagin, dd, cst), **field** (another RCLeaves field),
**print-new** (a print stated in the tree but neither in `Prints`, nor an RCLeaves field, nor a row of
docs/one-proof/kinds.tsv), **data** (a constraint on `RCLeaves.data`, met by how the discharge builds the data),
**open**.

| item | declarations (file:line, all exist at the stated line unless noted) | hypotheses and status | type-check | fold direction (evidence) | new mark |
|---|---|---|---|---|---|
| G-1 `post.address` → `¬ OddEmptyUnit → AddressDensityLeafGenuineEven W` | `AddressDensityLeafGenuineEven` RC/EvenReading/DensityLeaf.lean:58; `addressDensityLeaf_of_genuineEven` :68; `genuineEvenSource_for_labels` :30; current field `AddressDensityLeaf` RC/AddressGenuine/DensityLeaf.lean:97 | bridge: `CompanionLeaf W` (field), branch (given); `freshPrime_of_support` (RC/EvenReading/Leaf.lean:18), `evenFilter_of_genuineEven` (:15), `evenReading_of_genuineEven` (Leaf.lean:93) proved | UNCHECKED | **genuine ⇒ current** (the bridge, given `companion`). **current ⇒ genuine: not derivable**. Obstructions (O1)–(O3) below. The rewire is at least as strong, and no equivalence is in reach, so the fold rule forbids it as a swap | U → **V for the bridge; refuted as an equivalent swap** |
| G-2 `pre.aux_factor` via `auxFactorInputs_of_compatible_partition` | RC/AuxInputs/Assembly.lean:161; `auxFactorInputs_of_realizations` :149; `symbolFamily_seed` :120; `prepared_hasReference` RC/AuxInputs/Source.lean:31; current `AuxFactorInputs` RC/Wiring/AuxFactor3.lean:89 | `P : SourceFamily W L` (open; `sourceFamily_of_prints` :81 builds one from print-new `WaldspurgerNonvanishing`, `WaldspurgerCor2`, `RamseyAlgebraicModel`, Prints `bcdt`, proved `HasseConvergence`, data `hcond`, and `h9 : EvenLowerBound`, proved from (3.2) by `evenLowerBound_of_evenScalar32`, RC/Even/EvenSource.lean:593); `hS : SupportSpec` proved (`preFields_of_dataSpec`); `hL : LstarTarget` proved (`lstarTarget_of_normalization`, Source.lean:23); `hReal : ∀ τ h B, BudgetRealization` **open** (recorded stop); `hpart` data | UNCHECKED | **new ⇒ current** (the theorem). **current ⇒ new: not derivable**: `AuxFactorInputs` has an arbitrary alphabet and arbitrary symbols `A`, while `BudgetRealization` asks for genuine `GaloisConstituentModel`s of `P.reading`. So the new form is stronger and adds three print-new rows. **Seeds:** the route gives seeds exactly at the τ with `HasReference W τ` (`rules_and_seed`, Assembly.lean:60, via `symbolFamily`, :91, which is 0 off `HasReference`), and `PreparedType ⇒ HasReference`. No seed at types with no nonzero reference, so the route does **not** give seeds at every total type, and departure 6 stays (it is the right restriction, see "Departure 6") | U → **V (route exists); departure 6 not removed** |
| G-3 `EvenSideLeaves` over one source family | `rc11Inputs_of_sourceFamily` RC/EvenUpperCubes/Application.lean:253; `units33a_of_sourceFamily` :180; `evenUpper33b_of_sourceFamily` :263; `withPartitionCertificate_eq` RC/AuxInputs/Assembly.lean:142; `sourceRules_of_realizations` Application.lean:143; current `EvenUpperRC11Inputs` RC/Wiring/EvenUpper3.lean:45 | `hS`, `hCW : C.Lstar = W.Lstar` (from the sketch), `hRules : SourceRules` (from `BudgetRealization` by `sourceRules_of_realizations`), `hℓ`, `ModularNewform` proved (`RCLeaves.modularNewform`, Leaves.lean:631), `HasseConvergence` proved, `EvenScalar32 (N₀ ℓ) C` from the sketch's `AppEOutputs (N₀ ℓ) C` by `evenScalar32_of_appE` (needs N₀ ℓ ≠ 0: `level_pos_of_bcdt`, Prints) | abstract shape CHECKED (log c04); `RC/` composition UNCHECKED | **The sketch's composition is refuted as written.** Both `rc11Inputs_of_sourceFamily` and `evenUpper33b_of_sourceFamily` conclude for `withPartitionCertificate W hS (symbolFamily P hS)`, not for `W`. `EvenUpperRC11Inputs` reads `W.Partitionable` only in the hypothesis of its cube clause (EvenUpper3.lean:50), so passing to `W` needs `W.Partitionable d → partitionCertificate … d`. That is the reverse of the sketch's conjunct `(∀ d, partitionCertificate … d → W.Partitionable d)`, which only `aux_factor` uses (c04: the forward inclusion alone does not suffice; equality, or the reverse inclusion, does). **Fix:** replace the conjunct by `W.Partitionable = partitionCertificate W hS (symbolFamily P hS)` (a data conjunct: the discharge defines `Partitionable` so), then use `withPartitionCertificate_eq`. **Direction:** fixed sketch ⇒ `aux_factor ∧ even_upper`. Converse not derivable (genuine source family, `BudgetRealization`, `AppEOutputs`). It replaces two rows by one stronger row, so it is outside the same-count case of the fold rule: the owner's call | U → **refuted as sketched; V with the equality conjunct** |
| E-9 pin `N₀ := N₀ ℓ` in `even_upper` | `N₀` ZInQKernel/Contrib/RC53Assist/EvenUpper/Faithful.lean:43 (= `CST.newformLevel (Ecurve ℓ)`, ZInQKernel/Contrib/CloudB3RC53/Prints/CST.lean:152); `EvenUpperRC11Inputs` EvenUpper3.lean:45–52 | none new | UNCHECKED (∃-introduction) | **pinned ⇒ current** (∃-intro with N₀ := N₀ ℓ). **current ⇒ pinned: not derivable.** At N₀ = 0, `local_sq` (EvenSource.lean:155) asks h_x h_0 to be a square in every ℚ_p, so families are constant. Then bullet 2 is a constraint on constant families only, and the cube clause becomes "every partitionable corank-zero d satisfies `unitSym d`". Neither form implies the other in general. Pinning is a strictly-not-weaker change at the same count: **forbidden by the fold rule as a swap**. It is the faithful form (tex 1836–1837, 1864–1869) | U → **V (stronger; owner's call)** |
| E-9 alt: consume `evenScalar32_of_kato_fixed` | RC/AppE32Fixed/Fixed.lean:28; `appEOutputs_of_kato_fixed` :16 | print-new `KatoZetaLeaf`; GLUE `CMjInteger` (print-new); Prints `bcdt`; `hE : AppEFromKato (N₀ ℓ) C` **open** (departure 1: one ELLIOT bundle, RC/Even/KatoBridge.lean:39) | UNCHECKED | gives `EvenScalar32 (N₀ ℓ) C ∧ Scalar32 W` (`scalar32_iff_even` makes it hold for every `L` with `L.Lstar = W.Lstar`, so bullet 2 at N₀ ℓ follows). **(Kato, CMj, AppEFromKato) ⇒ bullet 2**. Converse open (`EvenScalar32 ⇒ AppEOutputs` not in the tree). Adds two print-new rows | U → **V (route); not a fold gain** |
| E-9: `evenScalar32_of_kato_ecurve` vs bullet 2 | RC/GlueSweep/EvenKato.lean:31; blueprint section-7/proposition-7-2-even-scalar.md lists it (front matter `lean:`, proof formalized) | as the row above, at any `N ≠ 0` | UNCHECKED | its conclusion `EvenScalar32 (Ecurve ℓ) N L` is bullet 2's body verbatim (EvenUpper3.lean:48–49) at N₀ := N, given `AppEFromKato N L`. It discharges bullet 2 only modulo the open ELLIOT bundle `AppEFromKato` and two print-new rows. It is the same route as `evenScalar32_of_kato_fixed` with N free | keys.md lead → **V (shape matches); conditional on `AppEFromKato`** |
| G-4 `KSplitPacketInputs` in place of `KSplitSeed` | `kSplitSeed_of_packets` RC/KsplitHpacket/Packet.lean:147; `MatchedPacket` :94; `hpacket_of_packets` :112; `KSplitPacketInputs` not in the tree (as the plan says) | hodd, hz, hhalf, hηO (a subring `O ⊆ ℂ` with odd denominators, not containing 1/2, containing the phases and η), hlow (old unit), hint ((O.11) integrality), packets (`MatchedPacket` at each split p): all **open** (ELLIOT; plan G-5) | UNCHECKED | the sketch `KSplitPacketInputs D G → KSplitSeed W D (RevGen S G.r)` typechecks **only with `O` and `B` bound inside** (∃ O B, …), since `kSplitSeed_of_packets` is parametric in both. It is then a projection. **It concludes `KSplitSeed` at `RevGen S G.r` only**, so it can replace a conjunct of the G-1 genuine form, not of the current `AddressDensityLeaf`. There `Rev` is existential, but `KSplitSeed` is not stated over a `GenuineEvenSource`. Direction (inside G-1): packets ⇒ seed; converse not derivable | U → **V (with ∃ O B); usable only after G-1** |
| G-4: the old source at d_k | `hlow` Packet.lean:152; `EvenSource.lower` RC/AuxInputs/Source.lean:63 | — | UNCHECKED | `hlow` says ω(n) ≤ v₂ r_G(n) on the transported filter, i.e. the reference index 1 (that is, k itself) attains the minimum of v₂a − ω for the source of k's type, restricted to the indices n\|k\|. G.2's `EvenSource` of k's type τ_k (negative filter, reference D₀) gives only `δ ≤ v₂ r(D) − ω(D)` with δ attained at some D, not necessarily at \|k\|. So `hlow` follows from G.2's source **iff \|k\| is a minimizer** for τ_k. The text gets this from "k … in the unit filter" of the even symbol (a unit means equality to the minimum, tex 10085–10086). The tree has no theorem linking `GenuineEvenSource` (twist by k, index n) to `EvenSource W L τ_k` (index D = n\|k\|) | U → **refuted as stated** ("should be G.2's EvenSource" needs the extra hypothesis that \|k\| is a unit of that source) |
| F-2 `stage_support` | `StageSupport` RC/Wiring/StageData.lean:94; `stageSupport_withPreparedStagesSeparated` :301; `withPreparedStagesSeparated` :296 | `hS` (primes) data; `hunit : Sunit ⊆ Sexcl`, `hbase : S0 ℓ ⊆ Sunit`, `hh : primes(h_*) ⊆ Sunit` data (take Sunit := S0 ℓ ∪ primes(h_*) = the text's S', 8254–8256); `hdisj : Disjoint Sunit primes(k)`: in Branch 2 from `CompanionLeaf` (unit square at primes of 2N, coprime to h_*) **plus** S0 ℓ ⊆ primes(2N) (GLUE: 3 ∣ N by multiplicative reduction, ℓ's primes by additive reduction, tex 1763–1765; no Lean lemma found, open); in Branch 1 the data's k is free (choose it prime to Sunit) | UNCHECKED (c01 failed) | not a rewire: `stage_support` is a data constraint, and the theorem shows that data built by `withPreparedStagesSeparated` meet it by `rfl`. **A discharge, not a fold** | V |
| F-2: `withParamIndices a` vs `withPreparedStagesSeparated` | `withParamIndices` RC/SelectorTotal/Assembly.lean:62 (a second copy RC/CMScope/Selector.lean:62); `withStages` RC/Stages/Sequence.lean:18 | — | UNCHECKED | `withParamIndices a` rewrites only `jgen`, `jrc` (reading `W₀.hstar`). `withPreparedStagesSeparated` rewrites `S`, `hstar`, `prepared` and the stage fields. The fields are disjoint, so the two record updates commute when the separated support is installed first: take `W₀ := withPreparedStagesSeparated W Sunit Sexcl h_* q` and `a : ParamInputs W₀`. `ParamInputs` asks `SupportSpec W₀`, `PreparedSpec W₀` (`StageSupport.preparedSpec`, StageData.lean:112) and `hpreparedLoc`: prepared ⇒ square at primes of 2N, true because `positivePrepared Sunit` tests squares at Sunit ⊇ S0 ℓ ⊇ primes(2N) (`hlevel0`). The stage sequence q is built from the genus instance of `withParamIndices a`, so q cannot be an input of W₀: install S, h_* and `prepared` first, then `withStages` after `withParamIndices` (commuting by the same field disjointness) | U → **V by field reading (UNCHECKED)** |
| (f) `companion` | `CompanionLeaf` RC/Wiring/CompanionLeaf.lean:25; `exists_companion` ZInQKernel/Contrib/CloudB3RC53/Companion/Leaf.lean:79; `companionLeaf_of` :116 | `exists_companion`: `HoffsteinLuo` proved (`RCLeaves.hl`, Leaves.lean:639, from field `hlPrint`), `BFHTwistSign` proved (`RCLeaves.twistSign`, :650), Prints `bcdt`, `RootNumber (Ecurve ℓ) (−1)` proved (Dokchitser–Dokchitser `dd`, from Selmer corank one), S conditions data; `companionLeaf_of`: `LstarTarget` proved, `hS : primes(k) ⊆ W.S` **data** | UNCHECKED | **The tree gives a full route** (the plan does not name it): every conjunct but the support one comes from `exists_companion`, and the support conjunct is a data choice. So `companion` is discharged once `RCLeaves.data` takes `kfin` from `exists_companion` (with S ⊇ S0 ℓ ∪ primes(N) ∪ primes(D_w)) and `W.S ⊇ primes(k)`. The text's further conditions (k avoids the old odd support and the old label fields, 2596–2597, 2605–2608, 10276–10286) are not conjuncts of `CompanionLeaf`. They enter only through `FreshPrime` (address). Their G.4 lines (10282, 10292–10293, 10519–10521) are the support conjunct and the order-of-choices departure the docstring records. **Caveat (new departure 23):** the text's k is "a unit" of a separate even symbol on negative discriminants square at 2N (tex 2596–2599, 10260, 10276), and G.4 uses "the old unit condition at d_k" (10312–10314) for v₂a_new(D) ≥ ω(D). `CompanionLeaf` has no unit conjunct, and `exists_companion`'s k comes from Hoffstein–Luo nonvanishing (`genusPartner`), not from a unit of that symbol. The address leaf (`KSplitSeed`, or `hlow` in G-4) needs this condition at the same k. A discharge that takes k from `exists_companion` may therefore leave `address` unprovable for that data. The faithful route picks k as a unit of the even source of its type, which also gives L_*(k) ≠ 0 | new → **V (route in the tree; see caveat)** |

**G-1, exactly.** Disappear from the leaf: `FreshPrime W D`, `EvenFilter W D Rev`, `EvenReading W D Rev` and the
free reading `Rev` (it becomes `RevGen S G.r`). Added: `Sold`, `S : Finset ℕ`, `C : CentralNormalization (Ecurve ℓ)`,
`hk : W.kfin < 0`, `G : GenuineEvenSource C hk S`, and the conjuncts `∀ p, p.Prime → p ∣ D.m₁ → p ∈ Sold`,
`∀ p ∈ Sold, ¬ (p:ℤ) ∣ W.kfin`, `Sold ⊆ S`, `primes(k) ⊆ S`, `primes(m₂) ⊆ S`, `C.Lstar = W.Lstar`. Kept, but at
`RevGen S G.r` in place of `Rev`: `EvenDensityModels`, `KSplitSeed`. Kept as is: `OddDensityModels`, `OddFilter`,
`PreparedFilter`.

Obstructions to the converse `AddressDensityLeaf W → AddressDensityLeafGenuineEven W`:
- (O1) **The reading is pinned.** `GaloisDensityModel.reading` (RC/AddressGenuine/Chebotarev.lean:370) fixes
  `R (insert q U) = read U (t (frob q) (F U))`, so `EvenDensityModels W D Rev` determines `Rev` on every nonempty
  budgeted set of good primes. Transport to `RevGen S G.r` needs `Rev = RevGen S G.r` there. No conjunct of
  `AddressDensityLeaf` relates the two: `EvenReading` is only an upper bound for `Rev`'s units, while `RevGen`
  gives equality (`lstar_eq_of_revGen`, RC/EvenReading/Leaf.lean:71). The same holds for `KSplitSeed`, whose
  hypothesis reads `Rev` on the K-split sets.
- (O2) **The odd modulus must avoid k entirely.** The genuine form asks every prime of `D.m₁` to lie in `Sold`
  and `Sold` to avoid `k`. `FreshPrime` gives one prime of k outside `m₁`, and `CompanionLeaf` only puts k's
  primes into `W.S`. So `m₁` coprime to k is not available (a different `D` cannot help: `LabelData.bad₁` pins
  the primes of 6ℓ into `m₁`, and the odd density models are tied to `D`).
- (O3) **G needs prints outside the target.** `GenuineEvenSource` is constructed only by
  `genuineEvenSource_of_prints` (RC/EvenReading/Source.lean:70), from `WaldspurgerNonvanishing`,
  `WaldspurgerCor2` and `RamseyAlgebraicModel` (print-new), with BCDT and Hasse. `LstarNormalized` for
  `C.Lstar = W.Lstar` is proved (`lstarNormalized_of_instance`, RC/Wiring/GenusOdd34.lean:116).
Conclusion: G-1 is the faithful route (the text reads the seed and the even models on the very source of (E.11),
tex 10288–10322), but under the fold rule it is a stronger hypothesis at the same count. It can enter only as an
add-only variant, or by the owner's acceptance.

## Departure 6, for the owner (item 3)

**Question.** The text: "Prepare these sources and nonempty seeds for every total type at the fixed support"
(tex 10131–10132), and "Prepare an even symbol for every possible total type at the finite fixed support [...]
so this seed is nonempty" (tex 2360–2366). The Lean asks for seeds only at prepared types (`AuxFactorInputs`,
RC/Wiring/AuxFactor3.lean:95; `PreparedType` :64). Its docstring (:82–87) says the text's version fails at negative
types of root number −1.

**Answer: the docstring is right. The sentence is false as written, and true under a reading the text supports.**
From the manuscript's own definitions:
1. *Total type.* A type records a prime's values under the fixed quadratic characters and its unit squareclasses at
   S, including its class mod 8 (Definition `ex:sec7-typed-graph`, tex 2016–2021). A fixed filter prescribes the
   total type and "the signed parameter convention of the source", h = σD (tex 2042–2045). The fixed support
   contains 2, 3 and the bad primes (tex 1974–1975). So a negative total type is a signed unit filter in the sense
   of Proposition `ex:sec7-nonvanishing`.
2. *The root-number sign coordinate.* The text gives w(E^{(d)}) = w(E) χ_d(−N) for (d, N) = 1 (tex 8586–8588).
   The parity is constant on a signed unit filter, and the text itself distinguishes even filters from odd filters,
   "In an odd filter there is a simple-zero parameter" (tex 1976–1979). For E_ℓ (tex 1763–1765), c₄ = 208ℓ² and
   Δ = 2304ℓ⁶, so the reduction at 3 is multiplicative and v₃(N) = 1. Flipping the unit class of d at 3 flips
   χ_d(−N) and does not move the class mod 8. So among the negative types with D ≡ 7 (mod 8) (the rough
   companion's, tex 10096–10098), half have root number −1.
3. *Even symbol and unit seeds.* At such a type every central value vanishes, so (E.11) (tex 8141–8143) leaves no
   reference with L_*(σD₀) ≠ 0 (the reference that Proposition `ex:app-even-phase` and tex 10083–10084 require). A
   symbol read from zero coefficients is identically zero (Definition `ex:sec7-symbol`, tex 2068–2079), and a unit
   seed is a graph with symbol one (tex 2177–2178). So there is no source and no seed. "The negative-discriminant
   parity at two makes the total label nonzero, so this seed is nonempty" (tex 2365–2366) proves nonemptiness of a
   seed that need not exist.
4. *The supported reading.* The proof uses a seed only at "the actual resulting total type" (tex 2384–2385) or "the
   total type that actually occurs" (tex 10139). That type is the type of hk' with L_*(hk') ≠ 0 (tex 2349–2352,
   10064–10066), so its filter contains a nonzero value. The set of types whose filter contains a nonzero central
   value is finite and independent of h, so preparing sources and seeds for exactly those types, before h, is
   enough. This uses the text's own "a nonzero reference coefficient" (tex 10083).

**Lean.** Both Lean forms implement the supported reading. `PreparedType` (types of negative squarefree d ≡ 1 mod
8 prime to S with analytic rank zero) is contained in `HasReference` (RC/AuxInputs/Source.lean:20; containment
`prepared_hasReference`, :31). The source-family route of G-2 produces seeds at every `HasReference` type. So
departure 6 is not a narrowing of a true statement: it is the correction of a false one. The ERRORS-AT-ONCE note is
.fleet/rcleaves-scan-1128-verdict.md. **For the owner:** accept the Lean's restriction as the faithful reading
(suggested manuscript fix: "for every total type at the fixed support whose filter contains a parameter with nonzero
central value"). The fold rule is not engaged, since no field changes.

## Second pass (item 2)

The six step fields keyed to Sections 7–9, in the plan's table format. The order follows rc-steps.tsv's keys
(§8.5: calibration; §9.4: eq35, prim_regular; then base_zero, common_coordinate, clearing_model). The tables were
drafted by three model readers working from the same brief, each scoped to one group of fields. The lead reader
spot-checked their file:line citations with grep (all spot-checked lines matched; log, "Item 2 spot-checks").
**Every Lean claim in this section is UNCHECKED by Lean** (build blocker). "ON THE SPOT" marks a step that is in
neither the manuscript nor its citations (provenance (c)). PRINT citations are as the manuscript prints them,
UNVERIFIED (no prints were opened). Each reader found no manuscript error in its range. Their minor remarks are
under "Manuscript check".

### Second pass: `PostLeaves.calibration` ((4.6), Prop `ex:arith-central-calibration`)

No Lean was run. Every Lean claim below is UNCHECKED by Lean. Lean line numbers were checked with `grep -n` at the worktree HEAD. Paths are relative to the repo root.

**No manuscript error found** in tex 3894-4141. Everything I re-derived by hand checks out (list under "Manuscript check"). The two citations (Milne, Edixhoven) are UNVERIFIED: I did not have the prints.

**Main finding (structural, not an error).** Apart from `hmilne`, every clause of `CalibrationModelH` uses free witnesses (orders, component numbers, pullbacks, periods, moving prime, matrices). At a trivial family, `CalibrationModelH` is built from `hmilne` alone: `nonempty_calibrationModelH_of_milne`, `ZInQKernel/Contrib/OneProof/RC/Wiring/CalibrationLeaf3Witness.lean:222` (V). So clauses C1, C4, C6 and C8 have no content of their own; they matter only through the coupling equations `hmilne`, `hK`, `hP`/`hDW`. Sketch (ON THE SPOT, U): the regulator ratio is proved rational (`regulator_inputs_sumDiff`, `ZInQKernel/Contrib/OneProof/RC/Height/Discharge.lean:67`), and the odd parts of `shaA`/`shaB` and the values `tA`, `tB` are free. Given that, `hmilne + hK + hP + hDW` at an address are jointly satisfiable iff `v₂ u_prim(0) = 2j_rc − 4ω − s(h) − s(hk) − Σt_p + ε` with ε in a window fixed by `vL` and `G₀`. In other words, the field is (4.6) itself up to existential matrices. The docstring at Leaves.lean:421-425 says "conclusion-shaped in part"; this sketch says it is conclusion-shaped in full, modulo realizability of `hP` for the given `D.uPrim`.

**Scan-input note.** rc-steps resolves `CalibrationInputsP` to `ZInQKernel/Contrib/OneProof/RC/Wiring/CalPointBlockZ.lean:398` (namespace `RC.CalPoint`). The field's own reduction instead goes through the namesake `Wiring.CalibrationInputsP` (`ZInQKernel/Contrib/OneProof/RC/Wiring/CalibrationPrints.lean:405`): `calibrationInputsP_of_H`, CalibrationLeaf3.lean:352. The CalPoint leaf is a *stronger upstream* leaf: `CalibrationInputsP.toZ` (CalPointBlockZ.lean:404) composed with `CalibrationInputsZ.toH` (`ZInQKernel/Contrib/OneProof/RC/Wiring/KmIdentPinned.lean:546`) gives `CalibrationInputsH` (V). Its 75 rows are the `CalibrationModelH` rows minus `hK`, plus `kummer : KummerPointInputs`. The brief's "CalPointBlockZ.lean:379" is the line of field `hact`; the def is at 398.

#### Table

H = `ZInQKernel/Contrib/OneProof/RC/Wiring/CalibrationLeaf3.lean`, P = `.../Wiring/CalPointBlockZ.lean`. The rc-steps rows covered are the named fields in both H and P.

| step (tex) | citation as printed | Lean at main | Q1 | Q2 | Q3 | mark | tier | what a discharge would remove |
|---|---|---|---|---|---|---|---|---|
| C1 two-primary Ш/torsion orders, `s_ℬ=s(h)+s(hk)`, torsion bound (4038-4046, 4113-4116, 4020-4021) | Lemma `lem:forward-rank` (tex 1086) | H:105-119, 184-187; P:211-225, 290-293. Rows: shaA shaB tA tB shaA_ne shaB_ne tA_ne tB_ne hsB hgB | No theorem concludes this for the genuine Ш(𝒜), Ш(ℬ). Taken alone the clause is satisfiable by choice (ON THE SPOT: `shaB:=2^(s(h)+s(hk))`, `tB:=1`, any `G₀≥0`; cf. `shaBCal`, Leaf3Witness.lean:62). UNCHECKED | Prop 8.9 (`calibrationTarget_of_H`, H:366) consumes it; it does not discharge it | Q3-1 | V | cheap (alone) | nothing alone; the genuine orders only matter through C7 |
| C2 companion primes odd and `p∥k` (4117-4118) | — | H:135-137; P:241-243. Rows: hodd hram | Field `companion : CompanionLeaf W` (Leaves.lean:392; def `ZInQKernel/Contrib/OneProof/RC/Wiring/CompanionLeaf.lean:25`) gives `Squarefree k`, `k%4=1` under `¬OddEmptyUnit`. The step to `p≠2`, `¬p²∣k` is ON THE SPOT (2 lines). UNCHECKED | — | Q3-2 | V | cheap | the field (branch 2). Branch 1 stays open (departure D8) |
| C3 `E₀=E^{(h)}` has good reduction at `p∣k` (4116-4117) | — | H:140; P:246. Row: goodModel | Partial: `goodModelE0` (`ZInQKernel/Contrib/CloudB3RC53/Calibration/Edixhoven.lean:84`) with `.toIso` (`.../Calibration/EdixhovenModel.lean:74`), proved, hypothesis `¬ p ∣ 6·h·ℓ` (open; see Q3-3). UNCHECKED | — | Q3-3 | V | medium | the field; leaves a level/coprimality GLUE |
| C4 component numbers, Edixhoven at `p∣k`, Weil restriction connected, cancellation elsewhere (4113-4138, 4031-4036) | `\cite[Theorem~5.3 and Remark~5.4.1, pp.~299--300]{edixhoven}` (bibitem tex 11135) | H:121-133, 142; P:227-239, 248. Rows: Scomp cA cB hTS hcpos hcancel hA1 hEdix | Since `cA`, `cB`, `Scomp` are free, all eight fields follow from C2+C3 by definition (ON THE SPOT: `Scomp:=primeFactors k`, `cA:=1`, `cB p:=#Ẽ₀(𝔽_p)[2]` for the model of C3; `hEdix` by `card_twoTorsion_red_eq_of_iso`, EdixhovenModel.lean:185, proved). `componentFields_of_edixhovenIso` (H:52, proved) then gives `c_p=2^{t_p}`, `t_p≤2`. UNCHECKED | Prop 8.9 consumes it | Q3-4 (genuine form) | V | cheap (as stated) / big (genuine) | as stated: nothing beyond C2/C3. Genuine: needs Néron component groups (not in Mathlib) |
| C5 `K=ℚ(√k)` with `√k`, `σ` (3989, 4041) | — | H:144-150; P:250-256. Rows: K quad | `SqrtField.quadData` / `exists_quadData_of_not_isSquare` (`ZInQKernel/Contrib/OneProof/RC/Height/NonVacuity.lean:103`, `:121`), proved, hypothesis `¬IsSquare (k:ℚ)`, from `k<0` (field `companion`, branch 2). UNCHECKED | — | — | V | cheap | the field (branch 2) |
| C6 pullbacks `ab=4`, real kernel/cokernel ≤4, period relation (4091-4104) | — | H:152-172; P:258-278. Rows: aPull bPull hab gam kap hgam hkap OmA hOmA rhoOm hcv | No genuine theorem (no Néron differentials or periods of 𝒜 in the tree). Satisfiable by choice (`a=b=2`, `γ=κ=1`, `Ω_A=1`, `ρ=2`; Leaf3Witness uses `ρ=2`). Consequences proved: `pullback_values` (`ZInQKernel/Contrib/OneProof/RC/Central/Calibration.lean:250`), `padicValRat_period_ratio` (:272). UNCHECKED | — | Q3-6 | V | cheap (alone) / big (genuine) | nothing alone; the genuine form needs Néron models and periods |
| C7 Cassels–Milne isogeny invariance at canonical regulators (4022-4027, 4082-4112) | `\cite[proof of I.7.3, (7.3.1)]{milne}` (bibitem tex 11116) | H:175-182; P:281-288. Row: hmilne | **None**: nothing in the tree concludes `MilneIsogenyInvariance` (def Central/Calibration.lean:81). This is the one hypothesis of `nonempty_calibrationModelH_of_milne` (Leaf3Witness.lean:222). Proved around it: `regulator_inputs_sumDiff` (Discharge.lean:67), `milne_valuation_form` (Central/Calibration.lean:90), `milne_valuation_form_of_adjunction` (:216). Open | Prop 8.9 consumes it | Q3-7 | V | big | the PRINT core of the field; the genuine form needs BSD invariants of abelian surfaces over ℚ (not in Mathlib) |
| C8 moving prime `r≡1 (2^B)`, `B>c_E`, `v₂(a_r−2χ)≤c_E` (4066-4076) | Prop `ex:...moving` (= blueprint 8.5) | H:189-205; P:295-311. Rows: rmov amov chimov Bexp cE hchi hrmov hnd hcB | Satisfiable by choice (`r=1, a=3, χ=1, c_E=0, B=1`; Leaf3Witness docstring lines 10-12). `movingFields_of_nondiv` (`ZInQKernel/Contrib/CloudB3RC53/Calibration/MovingFields.lean:28`) and `moving_odd_and_norm_ne_zero` (`.../Wiring/CalibrationLeaf2.lean:235`) are proved consumers. UNCHECKED | `moving_character_genuine` (`ZInQKernel/Contrib/CloudB3E1RingClass/MovingGenuine.lean:47`, blueprint 8.5) gives a genuine prime `r` with `2^B∣r−1` and `¬2^{c_E+1}∣2±a_r`, which covers hchi/hrmov/hnd/hcB with `a=a_r`. Its hypotheses: `SerreThm3` (print-new, `.../PrintsArith/Serre.lean:61`), `CMjInteger` (GLUE, :174), `FrobeniusTrace` (proved, `frobeniusTrace_proved`, `.../Wiring/CommonCoordinate9.lean:32`), `GenuineMovingInputs` (open, `.../CloudB3E1RingClass/GenuineMovingData.lean:195`) | — | V | cheap | the field, by the trivial witness; the genuine route is unnecessary for the field as stated |
| C9 Kummer model and central Kummer valuation `2(j+v₂Lm)+2g_𝒜−s_𝒜` (4005-4021, 4050-4064; Lemma 8.8 at 3895-3910) | Lemma `ex:arith-central-specialization` | H:207-245; P:313-348. Rows: nK κ DK X DW zK wK zP wP uK hz hw hP hKc hadj hK (H) / kummer (P) | `KummerCoordinateBlockZ.leafHK` (KmIdentPinned.lean:184) concludes `hK`, proved. Hypotheses: a `KummerCoordinateBlockZ` (KmIdentPinned.lean:103: genuine data `G`, `hfinite`, shape `H`, `h2`, `IsTotallyComplex K`, `finite2`, `rank_one`, `link` GLUE, `hva0`/`hvb0`, `arith : DiskArith`, `ZInQKernel/Contrib/RC53Assist/Calibration/KummerIntegral.lean:502` — all open) and `CalibrationBookProps` (print-new, `.../Wiring/CalibrationLeafLit.lean:110`, 9 Milne/Nekovář statements). `KummerPointInputs.toBlockZ` (P:150) derives `hva0`/`hvb0` from point data; `actualKummerPointInputs` (`ZInQKernel/Contrib/CloudB3E1RingClass/CalPointActual.lean:303`) supplies the point data at the actual address from GLUE (`hcomp`, Kolyvagin/GZK, `L`, `cK`). The whole-field route is `CalibrationInputsZ.toH` (KmIdentPinned.lean:546) / `CalibrationInputsLit.toH` (CalibrationLeafLit.lean:657). UNCHECKED | Lemma 8.8 (`centralClassFunctional_v2_a0`/`_b0`, `ZInQKernel/Contrib/OneProof/RC/Wiring/CalPointKmIdent.lean:113`/`:121`; proved given `IntegralCentralKummerDuality` and `RetainedPointData`) concludes the two free-line valuations. Lemma 8.2 (`conjActualSelmerDuality_of_prints`, `.../KummerMaps/ActualConj.lean:129`) and Prop 8.6 support the duality but do not conclude `hK` | Q3-9 | V | big | the bare equation `hK`. It is replaced by the genuine Kummer block and the book prints |
| C10 local quotient blocks: moving places `v₂N`, active places `E[2]`, triangle (4029-4032, 4066-4080) | — | H:247-277; P:350-380. Rows: Fr hFtr hFdet PW QW eW zmov zmov' Bact hDW hPW hQW hzmov hzmov' hact | No theorem ties the blocks to Galois cochains. The matrices are existential, constructed at a trivial family in Leaf3Witness. Consumer: `hvprim_of_model_and_local_blocks` (`ZInQKernel/Contrib/CloudB3RC53/Calibration/CentralBlocks.lean:103`), proved. Genuine local restatement: `PresentsLocalQuotient` / `card_locH2_eq` (`ZInQKernel/Contrib/RC53Assist/Calibration/GenuineLocalBlocks.lean:613`/`:681`), proved, but not wired to the field. UNCHECKED | Lemma 8.4 (`compKummerAnnihilator_adicCompletion`, `.../KummerMaps/CompKummer.lean:395`, from print-new `MilneLocalTateDualityKummerCharZero`) is the local Kummer image only, not the block | Q3-10 | V | medium (as stated, given uPrim realizability) / big (genuine) | existential blocks; with `hP` they amount to the valuation of `D.uPrim(0)` |
| C11 wrapper/scope: constants `vL≥0`, `G₀`, address quantifiers (3989-4001; error 4002-4003) | — | Leaves.lean:427; H:346; CalibrationPrints.lean:405; P:398; KmIdentPinned.lean:533; header rows of H:102 and P:207 | Proved reductions: `calibrationTarget_of_H` (H:366), `calibrationInputsP_of_H` (H:352), `CalibrationInputsZ.toH`, `CalibrationInputsLit.toH`, `CalibrationInputsR.toH` (`.../Wiring/KmIdentLeaf.lean:259`). UNCHECKED | Prop 8.9 = `calibrationTarget_of_H` + `calibration_46` (Central/Calibration.lean:360) | — | V | — | — |

#### Q3 decompositions

- **Q3-1 (C1).** (a) GLUE/definition, tex 4038-4046: `Ш(𝒜) ≅ Ш(E^{(h)}/K)` and `𝒜(ℚ) = E^{(h)}(K)`, so `s_𝒜 = length Ш(E^{(h)}/K)[2^∞]`. (b) definition: `Ш(ℬ) = Ш(E^{(h)}) × Ш(E^{(hk)})`, so `s_ℬ = s(h)+s(hk)`. (c) ELLIOT via `lem:forward-rank` (tex 1086-1110; Prints.kolyvagin, `ZInQKernel/Contrib/CloudB3RC53/Prints.lean:74`): Ш finite at both twists. (d) ON THE SPOT, tex 4113-4116 says "bounded by the fixed local types at two": `v₂|ℬ(ℚ)_tors| ≤ G₀`; Mazur's bound also gives `G₀ = 8`. In Lean the genuine version would be `shaB = Nat.card (primaryComponent (sha E^h × sha E^hk) 2)`; it is not needed while `shaB` is free.
- **Q3-2 (C2).** ON THE SPOT: `CompanionLeaf W → ¬W.OddEmptyUnit → ∀ p ∈ W.kfin.natAbs.primeFactors, p ≠ 2 ∧ ¬ (p:ℤ)^2 ∣ W.kfin`, from `k%4=1` and `Squarefree k`.
- **Q3-3 (C3).** (a) ON THE SPOT: `p∣k → p∈S` (companion) and `q∈F.Q → q∉S` (`Family.Admissible`, `ZInQKernel/Contrib/OneProof/RC/Skeleton/Setup.lean:151`) give `p∤h_x`. (b) ON THE SPOT: `UnitSquareAt p k` for `p ∈ levelPrimes ℓ` (companion; `UnitSquareAt` at `.../Skeleton/Steps.lean:80` contains `¬p∣k`) gives `p ∤ 2·newformLevel(E_ℓ)`. (c) GLUE (conductor/level dictionary; Silverman AEC VII.5, not cited at these lines): `p ∤ newformLevel(E_ℓ) → ∃ GoodModelIso (Ecurve ℓ) p`, and the twist by `h_x` (`p∤h_x`, `p` odd) keeps it good. Alternative route: `goodModelE0` needs `p∤6ℓ`, i.e. `3 ∣ N` and primes of `ℓ` dividing `N`, which is also GLUE on the level.
- **Q3-4 (C4, genuine form).** (a) PRINT `edixhoven`, "Theorem 5.3 and Remark 5.4.1, pp. 299-300", UNVERIFIED: for `p` odd, `K_p/ℚ_p` tame ramified quadratic and `E₀` good at `p`, `Φ(E₀^{(k)}) ≅ Ẽ₀[2]` as finite étale `𝔽_p`-group schemes (tex 4119-4125). (b) ELLIOT, tex 4128-4130: the Néron model of `Res_{K/ℚ}E₀` at a ramified `p` has connected special fibre, so `c_p(𝒜)=1`. This is ON THE SPOT via BLR 7.6/6 (Néron model of a Weil restriction), which is not cited. (c) ELLIOT, tex 4131-4132: `c_p(𝒜)=c_p(ℬ)` at split primes and `=1` at good primes. This needs every bad prime of `E^{(h)}` to split in `K`: primes of `h` split by hypothesis, and primes of `2N` split by `UnitSquareAt` (companion). (d) proved: `t_p = dim Ẽ[2](𝔽_p) ≤ 2` (`card_twoTorsion_eq_two_pow`, `.../Calibration/Bookkeeping.lean:120`).
- **Q3-6 (C6, genuine form).** (a) ELLIOT, tex 4093-4095: `φ^*ω_ℬ = aω_𝒜`, `ψ^*ω_𝒜 = bω_ℬ`, `ab=4`, because `(ψφ)^* = [2]^*` is `2^{dim}=4` on top forms. (b) ELLIOT, tex 4096-4100: `|a|Ω_𝒜 = (#ker φ_ℝ/#coker φ_ℝ)Ω_ℬ` (change of variables). (c) ON THE SPOT: `#ker φ_ℝ ≤ #ker φ = 4`, and `#coker φ_ℝ ≤ #ℬ(ℝ)/2ℬ(ℝ) ≤ 4` because `φψ=[2]`.
- **Q3-7 (C7).** (a) PRINT `milne`, "proof of I.7.3, (7.3.1)", UNVERIFIED: for isogenous abelian varieties `A`, `B` over ℚ with `Ш(A)` finite, `|Ш_A|·Reg_A·Ω_A·C_A/(|A_tors|·|A^∨_tors|)` equals the same expression for `B`. Lean shape: `MilneIsogenyInvariance` at genuine invariants of `𝒜`, `ℬ`. (b) GLUE, implicit at tex 4105: 𝒜 and ℬ are principally polarized, so `|A^∨_tors| = |A_tors|` (the Lean field uses `tA tA tB tB`). (c) ELLIOT, tex 4082-4090: `IJ=2` and `Reg_ℬ/Reg_𝒜 = 2/I²`; proved: `regulator_inputs_sumDiff`. (d) GLUE: `Reg_𝒜 = ĥ_K(g_𝒜)` and `Reg_ℬ = heightB(g_ℬ)` with the period/height normalizations matching Milne's. The tree's `canonicalHeight` normalization relative to `K` was not checked (U). (e) finite Ш: Q3-1(c).
- **Q3-9 (C9).** (a) ELLIOT, tex 4005-4012: `H¹(C_K)_tors = E^{(h)}(K)[2^∞]` and `0→H¹⊗ℚ₂/ℤ₂→Sel→H²(C_K)_tors→0`. In Lean this is `DiskArith G tA shaA`, open. (b) ELLIOT, tex 4012-4016: self-duality makes `H³_tors ≅ H¹_tors` with a unimodular free pairing (in-tree via `CalibrationBookProps` + `IntegralCentralKummerDuality`). (c) ELLIOT, tex 4052-4056: a torsion disk of length `e` in degree `i` contributes `(−1)^{i+1}e` (`torsion_contribution`, Central/Calibration.lean:336, proved). (d) ELLIOT = Lemma 8.8, tex 3895-3910 and 4057-4062: both free-line coefficients have valuation `j_rc + v₂(Lm)` (proved given point data). (e) GLUE `link`: the central Kummer comparison `i` of tex 3940-3975.
- **Q3-10 (C10).** (a) ELLIOT, tex 4066-4071: at each place above `r`, the central full/Kummer quotient is concentrated in degree two with length `v₂ N`, `N = r+1−χ_h(r)a_r = det(1−χFr)`. (b) ELLIOT, tex 4072-4075: `r≡1 (2^B)` and `B>c_E≥v₂m` give `v₂N=v₂m` (proved: `v2_det_quotient`, `.../Calibration/Lengths.lean:98`). (c) ELLIOT, tex 4029-4032 and 4076-4079: at each active split place the quotient is `E[2]` in degree two, length 2, so each active prime contributes `−4`. The H²-length step is ON THE SPOT via local Tate duality (Milne I.2.3), not cited at these lines. (d) ELLIOT, Def `ex:arith-coordinate` (tex 3878) with tex 4029-4032: the primitive complex is a triangle `C_K → C_prim → ⊕_v Q_v`, so `v₂u_prim(0) = v₂u_K(0) − Σ length Q_v` (proved: `hvprim_of_triangular_model`, Bookkeeping.lean:97, given the model).

#### Departures

- D1 rc-steps resolution: CalPoint vs Wiring `CalibrationInputsP` (see the note at the top). CalPointBlockZ.lean:398 vs CalibrationPrints.lean:405.
- D2 The orders are free naturals, not `|Ш|`/`|tors|`: H:105-119 vs tex 4038-4046. Only `hsB` (H:184) ties `v₂ shaB` to `shaLength`, which is junk 0 for infinite Ш (`.../Skeleton/Setup.lean:90`).
- D3 Free `cA`, `cB`, `Scomp` make `hEdix`/`hA1`/`hcancel` satisfiable by definition: H:121-142 vs tex 4116-4138. The Edixhoven print is not exercised as stated.
- D4 Pullbacks, kernel/cokernel orders and periods are free numbers: H:152-172 vs tex 4091-4104.
- D5 `hmilne` uses the dual torsion equal to the torsion and `C = ∏_{p∈Scomp}` over a free `Scomp`: H:179-182 vs tex 4105-4112.
- D6 The moving prime need not be prime, `amov` is not `a_r`, `chimov` is not `χ_h(r)`, and `c_E` is per model: H:189-205 and docstring H:100-101 vs tex 4066-4076 (one `c_E` from the Tate image, Prop 8.5).
- D7 The Kummer model and local blocks are existential matrices over `ℚ₂[[t]]`, not cochains; `hK` is a bare equation: H:207-277 vs tex 4005-4080.
- D8 Scope: the field is required for every `W`, including the branch `OddEmptyUnit`, where `CompanionLeaf` gives nothing, so C2, C3 and C5 have no source there: Leaves.lean:424-426 vs tex 2588-2593.
- D9 (4.6) is asked only at final-family addresses: CalibrationTarget at `ZInQKernel/Contrib/OneProof/RC/Wiring/Data.lean:120` vs tex 3989-3993 (every `h` with the ring-class hypotheses).
- D10 `K` is any quadratic field with a `QuadData` (equivalent to `ℚ(√k)`): H:144-150 vs tex 3989.

#### Manuscript check

- tex 3989-4003 (statement): OK.
- tex 4005-4021 (Kummer complex torsion, finite Ш from analytic hypotheses): OK (the Kolyvagin route); unverified detail.
- tex 4022-4027, 4082-4090 (`IJ=2`, `Reg_ℬ/Reg_𝒜=2/I²`): OK. Hand derivation: `⟨φa,φa⟩ = ⟨a,ψφa⟩ = 2Reg_𝒜 = I²Reg_ℬ`.
- tex 4024-4027 (Milne citation): unverified.
- tex 4029-4036 (active places −4; `t_p ≤ 2`): OK.
- tex 4050-4064 (disk contributions, valuation `2j+2v₂(Lm)+2g_𝒜−s_𝒜`): OK.
- tex 4066-4080 (`N=r+1−χa=(r−1)−χm`, `v₂N=v₂m`): OK (re-derived).
- tex 4091-4104 (`ab=4`, period relation, orders ≤ 4): OK (re-derived; gap filled for "≤ 4" by `φψ=[2]`).
- tex 4105-4112 (2-adic isogeny identity; sign): OK (re-derived from Milne's invariant).
- tex 4116-4127 (Edixhoven: `Φ(E₀^{(k)}) ≅ Ẽ₀[2]`): unverified citation. The statement agrees with Tate's algorithm, type I₀*.
- tex 4128-4130 (Weil restriction connected): gap filled (BLR 7.6/6, not cited).
- tex 4131-4132 (other component factors cancel): OK given the earlier companion conditions (bad primes of `E` split via `UnitSquareAt`).
- tex 4133-4141 (`v₂(C_ℬ/C_𝒜)=Σt_p`, sign in (4.6)): OK.

#### Counts

- Clauses: 11 (C1-C11).
- With a Q1 route: 4 complete or effectively complete (C2 and C5 in branch 2 only; C4 and C8 by definition/choice), plus 3 partial (C3, C9 via the Z/Lit leaves, C1 by choice only).
- With a Q2 route: 2 partial (C8 via `moving_character_genuine`, unnecessary; C9 via Lemma 8.8 valuations); 0 complete.
- Decomposed (Q3): 7 (C1, C3, C4, C6, C7, C9, C10).
- Unresolved: 1 (C7 `hmilne`, no in-tree producer; the PRINT core). C11 is a wrapper.

### Second pass: `PreLeaves.eq35` and `PostLeaves.prim_regular`

Base: main 4cf2d1088. Read-only. No Lean run: no `RC/` olean exists, so every Lean claim below is
**UNCHECKED** by Lean. All file:line references were checked with `grep -n`. Paths are relative to the
repo root, and `RC/` stands for `ZInQKernel/Contrib/OneProof/RC/`.

#### Errors found

None. I found no false claim in tex 4909–5202 or 3987–4141 and no miscited reference in those lines
(the two citations there are marked UNVERIFIED below because I did not read the sources).
Structural findings (not manuscript errors):
- **F1 (conclusion shape).** Fix `u`, and assume `hE`: at every height-one 𝔭 ≠ (2), some genuine Galois
  Selmer datum over k(𝔭) is homotopy equivalent to `[k --0--> k]`. Then `RegularityInputsHPK u`
  is equivalent to `u ∈ Λ[1/2]`. Forward: `RegularityInputsHPK.mem_lambdaHalf` (RC/Wiring/GenuineSwitchHPK.lean:208).
  Backward: `regularityInputsGPK_iff_of_unitFibre` (RC/Wiring/GenuineSwitchPKNonVacuity.lean:265) then
  `regularity_GPK_to_HPK` (GenuineSwitchHPK.lean:222). So for both fields the regularity part is
  Elliot's conclusion `u ∈ Λ[1/2]` plus `hE`. The tree has no proof of `hE`. `collapse_refuted_actual`
  (RC/CoefModules/Collapse.lean:238) rules out 2-power-torsion coefficient modules for it. (Precisely: it refutes `hE` only for coefficient modules killed by a power of 2; for characteristic-zero coefficients, e.g. the fibre of T₂E ⊗ Λ at 𝔭, `hE` is neither proved nor refuted in the tree, RC/CoefModules/Collapse.lean:38–45.)
- **F2.** In `Eq35InputsGenuineABoundedR`, `uprim` is existential (RC/Wiring/GenuineEq35R.lean:92). Nothing
  ties it to the actual primitive coordinate of the ring instance (h,k′) (tex 4913, 3877–3892).
  `W.jrc` is interface data, an `RCData` field (RC/Skeleton/Steps.lean:94), and is not tied to the index
  valuation of P^rc_{h,k′} (tex 2411–2416).

#### Field 1: `pre.eq35 : Eq35InputsGenuineABoundedR W` (RC/Wiring/GenuineEq35R.lean:91)

The field has four conjuncts over one existential `uprim`, `C₀` (lines 92–107). I split them into 6 clauses.

| clause / step (tex) | citation as printed | Lean at main | Q1 | Q2 | Q3 | mark | tier | what a discharge would remove |
|---|---|---|---|---|---|---|---|---|
| E1 regularity of `uprim` at companion pairs (4976–5197) | none in the clause (5070 `\cite[6.3.3--6.3.4]{nekovar}` inside the switch step) | GenuineEq35R.lean:93–94 `RegularityInputsHPK (uprim h k')`; def GenuineSwitchHPK.lean:200; struct `HomologySwitchDataPK` :68 | conditional (F1): needs `hE` (open, ON THE SPOT) and `uprim h k' ∈ Λ[1/2]` (open; ELLIOT, tex 5190–5194). Pieces: `regularityInputsGPK_iff_of_unitFibre` GenuineSwitchPKNonVacuity.lean:265, `regularity_GPK_to_HPK` GenuineSwitchHPK.lean:222, `isUnit_two_resAt` RC/LambdaCoef/HeightOne.lean:212 (proved: 2 ≠ 0 half of `hE`). UNCHECKED | partial: prop 9.6 `switchDimsOfSES_proof` CloudB3RC53/SwitchInputs/ExactSequences.lean:282 (dimension count (5.5a), hyps = SES/exactness of the step, open); `eval_tau_h_sq` RC/Uniform/QuadraticCase.lean:1088 ((5.5b), hyps cocycle/sign, open); (5.4) `exactChebotarevRealizationGenuine_of_localization` RC/Uniform/ChebotarevRealization.lean:298 (hyp `NewPrimeLocalization` :251, ELLIOT open) | = P3–P8 at (h,k′) | V | big | the regularity conjunct; with F1, either `hE` + Λ[1/2] or the whole switching construction |
| E2 (4.6) at companion pairs (3987–4141) | `\cite[proof of I.7.3, (7.3.1)]{milne}` (4027); `\cite[Theorem~5.3 and Remark~5.4.1, pp.~299--300]{edixhoven}` (4119) | GenuineEq35R.lean:95–100 | none: `CalibrationTarget` (RC/Wiring/Data.lean:120) and `CalibrationInputsH` (RC/Wiring/CalibrationLeaf3.lean:346) are stated at (F.h x, kfin), not at every rough companion k′ | partial: section-8 prop 8-9 `calibration_46` RC/Central/Calibration.lean:360 (integer bookkeeping; hyps `hprim`, `hvN`, `hMilne`, `hsB`, `hvC`, `hReg`, `hΩ`, `hgB`, `hvL` all open at (h,k′)); `calibration_46_sumDiff` RC/GlueSweep/CentralCalibration.lean:162 (`hReg` from free generators) | C1–C7 | V | big | the (4.6) conjunct, i.e. Prop `ex:arith-central-calibration` at every (h,k′), not only at kfin |
| E3 retained models of size ≤ (5.1) cap (4936–4940, 4453–4460, 4954–4956) | none at 4936–4956; Lemma 9.2 itself cites Milne (prints `MilneADT_*`) | GenuineEq35R.lean:101–103; `RetainedOuterModels` RC53Assist/OuterRealization/RetainedClass.lean:450; `RetainedInstanceModel` :114; `eq51Cap` RC/Wiring/GenuineEq35A.lean:55 | none (the tree has only form conversions: `eq35OuterPart_iff` RetainedClass.lean:797, `eq35InputsGenuineA_iff_bounded` RC/Wiring/GenuineEq35Pad.lean:897) | partial: lemma 9-2 `ex_limits_residual_bound_final_lim` RC/GlueSweep/LimResidualBound.lean:183 and (5.1) `ex_limits_residual_bound_5_1_lim` :67 conclude a rank ≤ 56ω(2N)+8A+56j+70 for a supplied model. Hyps: print-new `MilneADT_I_4_10_totallyComplex` CloudB3RC53/RankCounts/GlobalPrints.lean:107, `MilneADT_I_5_1_totallyComplex` :127, `MilneADT_I_2_8` RC/Limits/LocalPrints.lean:72, `MilneADT_I_2_3_trivial` :94; open: `genus`, `kummer`, `hcond`, `hG`, `hL`, `SupportChangeInput` | O1, O2 | V | big | the existence of the per-A model family with its class, functional and complement, and the size cap |
| E4 each matrix a two-term model of genuine Galois Selmer data over 𝒪 (4927–4940) | none | GenuineEq35R.lean:104; `IsGenuineTwoTermModel` RetainedClass.lean:749 (= `IsGenuineInstanceModel` RC/Wiring/GenuineEq35Leaf.lean:89, `isGenuineInstanceModel_iff` RetainedClass.lean:755) | none (only necessary conditions: `RetainedInstanceModel.h1_nontrivial`, `zeroSelData_not_model`, RetainedClass.lean:769, :780) | none | O3 | V | big | the GLUE identification of each model with a genuine continuous-cochain Selmer complex over 𝒪, up to homotopy over 𝒪 |
| E5 coordinate clause v_𝒪(coord of model at []) = v_𝒪(ι uprim) (3877–3892, 4948–4950) | none | GenuineEq35R.lean:105 | none | none | O4 | V | medium | ties the existential `uprim` to the model coordinate. Mostly definitional once O1 is the actual model (Def `ex:arith-coordinate`) |
| E6 switch input `RetainedOuterSwitchData` for every sequence (4940–4964) | none in 4940–4964; Lemma `ex:limits-derivative-switch` cites `[Sections 6.3.3--6.3.4]{nekovar}` (4896) | GenuineEq35R.lean:106–107; RetainedClass.lean:624; step `RetainedSwitchStep` :564 (existential `SelmerNonquadStep` CloudB3RC53/SwitchInputs/Plug.lean:407) | none | partial: (5.4) as in E1; (5.2) `ex_limits_outer_evaluation_5_2` RC/Limits/Lemmas.lean:239 (proved, finite-stage cochain identity); (5.3) `outerDVR_genuine` RC/Rings/LimitsBridge.lean:41 (proved, 𝒪_∞ is a DVR) | O5, O6 | V | big | the outer switching input: a detecting prime, the outer dimension drop s → s−2, and unit-related coordinates on an outer-large set |

Rows covered (rc-steps.tsv, eq35, 26 rows):
- E1: `PreLeaves.eq35`, `:def`, `>Eq35InputsGenuineABoundedH`, `>…H:def`, `>…H>RegularityInputsHPK`, `>…HPK:def`, `>Eq35InputsGenuineABounded>RegularityInputsGPK`, `:def`, `#1`, `#2`.
- E2: `PreLeaves.eq35`, `:def`, `>…H`, `>…H:def` (tex 3987–4047).
- E3: `>Eq35InputsGenuineABounded`, `:def`, `>…>GenuineOuterModels`, `.nOf`, `.model`, `>RetainedOuterModels`, `.nOf`, `.model`.
- E4: `>…>IsGenuineInstanceModel`, `:def`, `>IsGenuineTwoTermModel`, `:def`.
- E5: `PreLeaves.eq35:def` (3877–3892).
- E6: `>…>GenuineOuterSwitchData`, `.step`, `>RetainedOuterSwitchData`, `.step`.

#### Field 2: `post.prim_regular : PrimRegularityInputsHPK W.toRCData` (RC/Wiring/GenuineSwitchHPK.lean:237)

| clause / step (tex) | citation as printed | Lean at main | Q1 | Q2 | Q3 | mark | tier | what a discharge would remove |
|---|---|---|---|---|---|---|---|---|
| P1 a `u ∈ Frac Λ` whose t-expansion is `D.uPrim F x` (3877–3892, 4142–4328) | none | GenuineSwitchHPK.lean:239–240 `IsTExpansion u (D.uPrim F x)`; `IsTExpansion` RC/Wiring/Uniform.lean:111 | conditional: `exists_isTExpansion_of_inLamHalf` Uniform.lean:751 from `InLamHalf (D.uPrim F x)` (open, ELLIOT 5190–5194). `D.uPrim` is interface data (RC/Skeleton/Steps.lean:115) | none | Q-P1 | V | medium | the link of the interface's power series to a genuine coordinate in Frac Λ |
| P2 the base / u = 0 clause at every final family (5196–5199; scope 4922–4923, 4350–4351) | none | the `u = 0 ∨ …` of `RegularityInputsHPK` (GenuineSwitchHPK.lean:201) at every `F`, `x` | as P1 + F1 (conditional) | none | Q-P2 | V | medium | the base clause without the full-corank-one hypothesis (DEPARTURE D8) |
| P3 a configuration family genuine at 𝔭 (4976–4984, 5055–5072) | none | GenuineSwitchHPK.lean:202–203; `IsGenuineFamilyAt` RC/Wiring/GenuineSwitchLeaf.lean:105; `IsGaloisSelData` :78 | partial: `isGenuineFamilyAt_fibreFamily` RC/LambdaCoef/Bridge.lean:160 (proved for one configuration with class 0, from a supplied continuous character α and conditions Δ; open: tie to the moving characters, file note Bridge.lean:36–40). Conditional: the F1 route supplies it with the collapse family (`regularityInputsG_of_unitFibre` RC/Wiring/GenuineSwitchCollapse.lean:126) | none | Q-P3 | V | big | the actual primitive scalar Selmer complex over Λ_𝔭 and its derivative switches as genuine Galois data |
| P4 the stage models (homotopy equivalences) and the start data `hz0`, `hw0`, `hu0` (4983–4992, 5159–5189) | none | GenuineSwitchHPK.lean:70–79 | conditional (F1 route) | none (terminal integrality is already proved inside the consumer: `pairedFunctionalHeightOne_proof` ZInQKernel/Contrib/CloudB3RC53/PairedFunctional/HeightOneProposition.lean:113, art. 8-6) | Q-P4 | V | big | finite free models of the fibres with the actual class and functional |
| P5 sign involutions σ (quadratic 𝔭) (5009–5054) | none | GenuineSwitchHPK.lean:81–83 | conditional (F1 route: σ = id) | none | Q-P5 | V | medium | the involution from τ on cohomology |
| P6 the actual class at every reached configuration is nonzero (4992, 5137–5144) | none | GenuineSwitchHPK.lean:85 | conditional (F1 route) | none | Q-P6 | V | medium | nonvanishing of each derivative class P_{I∪{ℓ}} |
| P7 mixed / nonquadratic switch (4997–5003, 5055–5122) | `\cite[6.3.3--6.3.4]{nekovar}` (5070) | GenuineSwitchHPK.lean:88–96 (`QuasiMixedStep`, `QuasiNonquadStep`) | conditional (F1 route, vacuous at fibre dim 1) | partial: `switchDimsOfSES_proof` ExactSequences.lean:282; `eval_tau_h_sq` QuadraticCase.lean:1088; (5.4) ChebotarevRealization.lean:298 (hyp `NewPrimeLocalization` open) | Q-P7 | V | big | the detecting prime, the s → s−2 drop, coordinate valuation preservation |
| P8 single-sign switch (5123–5136) | none | GenuineSwitchHPK.lean:97–102 | conditional (F1 route) | partial: as P7 | Q-P8 | V | big | the (s−1,0) → (s−1,1) step |

Rows covered (prim_regular, 10 rows):
- P1: `PostLeaves.prim_regular`, `:def`, `>PrimRegularityInputs#1`.
- P2: `>PrimRegularityInputs*1`, `>…>RegularityInputs`, `:def`, `PostLeaves.prim_regular` (scope).
- P3–P8: `>PrimRegularityInputs`, `:def`, `*2`, `#2`, `>…>RegularityInputs`, `:def`.

The full Q1 route for the field (UNCHECKED, assembled from proved pieces; no single theorem states it):
`hE ∧ (∀ Co Ce F, D.FinalFamilyAt Co Ce F → ∀ x, InLamHalf (D.uPrim F x)) → PrimRegularityInputsHPK D`.
Steps: `exists_isTExpansion_of_inLamHalf` (Uniform.lean:751), `regularityInputsGPK_iff_of_unitFibre`.mpr
(GenuineSwitchPKNonVacuity.lean:265), `regularity_GPK_to_HPK` (GenuineSwitchHPK.lean:222). Status: `hE` is open
(ON THE SPOT, "true, not formalized" per Leaves.lean:477–479). The InLamHalf hypothesis is open; it is the text's
conclusion at tex 5190–5194. The converse holds as well: `primRegularityInputs_of_HPK` GenuineSwitchHPK.lean:243
and `primRegularityInputs_iff` Uniform.lean:768.

#### Q3 decompositions

Kinds: ELLIOT (a step of the manuscript), PRINT (UNVERIFIED), GLUE, definition, ON THE SPOT.

**Common definition D0.** For a ring instance (h,k′) (respectively an address x), let C_Λ be the actual
primitive Selmer complex over Λ with retained class z and paired functional λ (Prop `ex:arith-paired-functional`,
tex 3705ff). Then u_prim := the class-functional coordinate of [z]⊗[λ] (Def `ex:arith-coordinate`, tex 3877–3892).
Kind: definition. Not formalized in the tree. `RC/Limits` (graded finite free models) and `RC/LambdaCoef`
(conditional fixed-character modules) are partial.

**E2 ⇐ C1–C7** (Prop `ex:arith-central-calibration` at (h,k′); the same decomposition as the calibration
field, at a different instance set):
- C1 (ELLIOT, 4008–4016): universal coefficients for C_K: H¹(C_K)_tors = E^{(h)}(K)[2^∞], and the
  sequence 0 → H¹⊗ℚ₂/ℤ₂ → Sel_{2^∞} → H²_tors → 0. Rational dimensions = full Selmer corank.
- C2 (PRINT, via Lemma `lem:forward-rank`, 1086–1100): `\cite[Theorem A]{bcdt}`, `\cite[Theorem 1, pp.~4--5]{kolyvagin}`.
  Gives rank one and finite Ш at known simple zeros. Status Prints (`bcdt`, `kolyvagin`; CloudB3RC53/Prints.lean:74). UNVERIFIED.
- C3 (ELLIOT, 4021–4025, 4082–4089): the sum/difference isogenies satisfy IJ = 2 and Reg_B/Reg_A = 2/I².
  The Lean counterpart `padicValRat_regulator_sumDiff` is used by `calibration_46_sumDiff`.
- C4 (PRINT, 4027): `\cite[proof of I.7.3, (7.3.1)]{milne}`, the isogeny invariance of the BSD quotient
  (the s_A − s_B identity at 4103–4108). print-new `MilneIsogenyInvariance` RC/Central/Calibration.lean:81. UNVERIFIED.
- C5 (PRINT, 4119): `\cite[Theorem~5.3 and Remark~5.4.1, pp.~299--300]{edixhoven}`, Φ(E₀^{(k)}) ≃ Ẽ₀[2].
  Gives t_p = dim E[2]^{Fr_p}. print-new `EdixhovenTwistComponents` RC/PrintsArith/Local.lean:74. UNVERIFIED.
- C6 (ELLIOT, 4064–4078, 4089–4100): the moving-prime lengths cancel v₂(m_i); each active split place gives −2;
  the period ratio is bounded (|vΩ| ≤ 4).
- C7 (GLUE + definition): the determinant formula `hprim` for the coordinate of D0 at (h,k′) (4057–4063), and
  `W.jrc h k' = j_rc(h,k')` (the index valuation, 2411–2416). Then `calibration_46` (Calibration.lean:360) concludes.

**E3 ⇐ O1 ∧ O2:**
- O1 (ELLIOT + definition, 4927–4940): for each (h,k′) with ω(k′) ≤ A and each derivative list l, a minimal
  completed model `M : Matrix (Fin (n+1)) (Fin (n+1)) 𝒪` with integral z ≠ 0, Mz = 0, λM = 0, and a complement
  with nonzero denominator. The rank-one start z ≠ 0 is ELLIOT at 4927–4935 (from (4.5) and C2). Sketch:
  `∀ A, ∃ Pl (T : RetainedOuterModels OO (Frac OO) (CompanionPair W A) Pl), ∀ i l, T.model i l = actual model of i after l`.
- O2 (ELLIOT on Lemma `ex:limits-residual-bound`, 4453–4460, 4954–4956): `T.nOf l ≤ N(E,A,|l|)`. Remaining inputs
  are those of Lemma 9.2 (see the Q2 cell).

**E4 ⇐ O3** (GLUE, 4927–4940): each actual model is homotopy equivalent over 𝒪 to a `galoisSelData` complex
(continuous cochains, Nekovář's Selmer complex (4.3), tex 3455–3463). Statement: `IsGenuineTwoTermModel (T.model i l).M`.

**E5 ⇐ O4** (definition, 3877–3892): `(T.model i []).coord = ι_𝒪(u_prim(i))` once O1 holds and D0 is the
coordinate. This is equality, which is stronger than the clause's equal valuations.

**E6 ⇐ O5 ∧ O6:**
- O5 (ELLIOT on Lemma `ex:limits-kernel-detection` + (5.4), 4748–4827, 4940–4943): if the outer kernel
  dimension s > 1, a new inert derivative prime gives rank-two localization including v_j.
- O6 (ELLIOT on Lemma `ex:limits-derivative-switch`, 4834–4905, 4943–4950): the relaxed localization image
  equals the finite plane, by exact duality (`[Sections 6.3.3--6.3.4]{nekovar}`, PRINT UNVERIFIED). Then s′ = s−2,
  and the coordinate valuation is preserved, as `RetainedSwitchStep` (RetainedClass.lean:564) requires.

**P1 ⇐ D0 ∧ Q-P1** (GLUE, 3877–3892 + (4.7) interface 4142–4328): `IsTExpansion (u_prim,x as in D0) (D.uPrim F x)`.

**Q-P2** (ELLIOT, 5196–5199): at an address whose generic class is zero, u = 0. Otherwise the rank-one start
comes from the central dimension bound, which the text proves only at full Selmer corank one
(Lemma `ex:arith-base-zero`, 4330ff). So for x = 0 the text proves the clause only under that hypothesis.

**Q-P3..P8** (the paragraph 4976–5195 at each height-one 𝔭 ≠ (2), R = Λ_𝔭, k = Frac(Λ/𝔭)):
- Q-P3 (GLUE, 4976–4984): the fibres C⊗k of the actual complex and of every derivative switch are `galoisSelData`
  with `t = X`. Partial: `isGenuineFamilyAt_fibreFamily` (Bridge.lean:160).
- Q-P4 (ELLIOT, 4983–4992): cancel the disks to get C ≃ [R^s --d--> R^s] with d⊗k = 0 and generic kernel of
  dimension one. A primitive v ∈ ker d exists (proved: `exists_primitiveKernelVector`
  CloudB3RC53/UniformSwitch/PrimitiveKernel.lean:130), and z is a nonzero multiple of v.
- Q-P5 (ELLIOT, 5009–5054): at quadratic 𝔭 (t(t+2) = 0, so 𝔭 ∈ {(t),(t+2)}), the involution c ↦ Jc(τ⁻¹·τ)
  gives V = V₊ ⊕ V₋. It uses absolute irreducibility from (H1)–(H2) (outside scope, unverified).
- Q-P6 (ELLIOT, 5137–5144): the new class is P_{I∪{ℓ}} (Prop `ex:arith-finite-heegner`), with singular coordinate
  J f(P_I) ≠ 0 generically.
- Q-P7 (ELLIOT, 4997–5003, 5055–5122): the sequences (5.5a) give U = U^⊥, using
  `\cite[6.3.3--6.3.4]{nekovar}` (PRINT UNVERIFIED). Detection of opposite signs uses (5.5b) and the polar-form
  argument, and (5.4) with Chebotarev realizes the prime. Result: dim V′ = s−2.
- Q-P8 (ELLIOT, 5123–5136): with one sign, the signs go (s−1,0) → (s−1,1). The next switch is mixed.

#### Departures (Lean vs text)

- D1 `uprim` existential, not the actual coordinate: GenuineEq35R.lean:92 (note :33–37) vs tex 4913, 3877–3892.
- D2 `W.jrc` free interface data: RC/Skeleton/Steps.lean:94 vs tex 2411–2416 (enters E2 at GenuineEq35R.lean:99).
- D3 size bound on the index `nOf`, weaker than the text's total rank 2(nOf+1) ≤ cap: GenuineEq35R.lean:103,
  Leaves.lean:325–329 vs tex 4453–4460.
- D4 outer models existential, not tied to the instance; class only nonzero: Leaves.lean:317–321, 344–357,
  RetainedClass.lean:114–129 vs tex 4936–4953.
- D5 `RetainedSwitchStep.sel` is an existential `SelmerNonquadStep` with finite-dimensional cochain modules,
  not tied to the genuine complexes: RetainedClass.lean:564–571, Plug.lean:407–414 vs tex 4940–4950.
- D6 regularity families and homotopy equivalences existential (`IsGenuineFamilyAt` only asks for some genuine
  data with t = X): GenuineSwitchLeaf.lean:105–107, GenuineSwitchHPK.lean:72 vs tex 4976–4996.
- D7 conclusion shape (F1): GenuineSwitchPKNonVacuity.lean:265, GenuineSwitchHPK.lean:208, 222; Leaves.lean:476–479.
- D8 scope at x = 0: Leaves.lean:484–487, GenuineSwitchHPK.lean:237–240 (every final family, also in Branch 1)
  vs tex 4922–4923, 5196–5199, 4350–4351. For the chosen k it holds (tex 2598–2599, 2616–2626).
- D9 (4.6) in Lean is conditional on `uprim ∈ Λ[1/2]` (`∀ uh, lambdaHalfToFrac uh = uprim → …`,
  GenuineEq35R.lean:96–97). In the text u_prim(0) is defined directly (3987–4001). E1 supplies Λ[1/2] only through F1.
- D10 (4.6) in Lean takes an existential `t` with `t p ≤ 2` (GenuineEq35R.lean:98). The text gives
  t_p = dim E[2]^{Fr_p} = 2 (3998–3999, 4135–4141). Lean is weaker.
- D11 do not take the configuration families over the finite-level modules M_i: `regularityInputsActual_iff`
  Collapse.lean:307 (`↔ u = 0`); `isEmpty_genuineSwitchDataPK_of_h1_eq_zero` GenuineSwitchPK.lean:229;
  Leaves.lean:488–495 vs tex 2723–2727.
- D12 `RC/LambdaCoef` fixes one continuous character; the text's moving characters vary with precision:
  Bridge.lean:36–40 vs tex 2737–2741, 4269–4277.

#### Manuscript check (steps read closely)

| tex | step | verdict |
|---|---|---|
| 4909–4925 | statement: (5.5) and Λ[1/2]; base scope | OK |
| 4927–4935 | rank-one start from (4.5) and semicontinuity | OK (uses C2 forward rank) |
| 4936–4945 | primitive v_j; s > 1 gives an s−2 drop | OK (relies on Lemmas 9.x, not re-read) |
| 4946–4957 | actual class a nonzero multiple; drops finitely many; (5.1) per number of drops | OK (drops ≤ n/2 with n bounded) |
| 4958–4972 | terminal Cramer u = ±αβ/Δ, v ≥ −a−b; a from tex 3866 | OK. The constant a is defined at 3866, not in this proof |
| 4976–4996 | Λ_𝔭 DVR, char k = 0, saturation of ker d, v̄ ≠ 0 | OK (char 0 and DVR are proved: `charZero_residueField_of_height_one` RC/Rings/HeightOne.lean:103) |
| 4997–5003 | nonquadratic rank-two detection gives an s−2 drop | OK |
| 5004–5008 | quadratic ⇒ t(t+2) = 0 ⇒ 𝔭 ∈ {(t),(t+2)} | OK |
| 5009–5030 | W₊ ⊕ W₋ nonisomorphic, V = V₊ ⊕ V₋ | unverified (needs (H1)–(H2), outside scope) |
| 5031–5054 | J on F, −J on S; e₂(x,Jy) symmetric; H± hyperbolic, isotropic axes | OK (rechecked: e₂(Jx,Jy) = −e₂(x,y) ⇒ symmetry; self-pairing 2abε·e₂(e₊,J e₋) ≠ 0) |
| 5055–5079 | U = U^⊥ via `[6.3.3--6.3.4]{nekovar}`; (5.5a) | OK as argument; citation UNVERIFIED (bibitem 11125–11126 lists Thm 6.3.4) |
| 5081–5112 | opposite-sign detection: Goursat span, (5.5b), polar-form argument, (5.4) | OK (char ≠ 2 and k infinite are used and hold) |
| 5114–5121 | mixed case: U = F, dim V′ = s−2, v̄ localizes nonzero | OK |
| 5123–5136 | single-sign case: (s−1,0) → (s−1,1) | OK (rechecked the sign of S(e₊) ⊂ H₋) |
| 5137–5153 | new class is the actual derivative; valuation preserved | OK (relies on Lemma `ex:limits-derivative-switch`) |
| 5155–5189 | terminal: d = 0, orthogonal comparison, integral functional, coordinate in R | OK |
| 5190–5194 | intersection formula Λ[1/2] = ∩ Λ_𝔭 (𝔭 ≠ (2)) | OK (proved in Lean: `mem_lambdaHalf_of_regularity` RC/Uniform/UniformLowerBound.lean:86) |
| 5196–5199 | unknown base: class zero ⇒ u = 0, else rank-one start | OK within the corank-one scope (D8) |
| 5199–5201 | (5.5) + (4.6) + Σt_p ≤ 2A ⇒ (3.5) | gap filled: from v_𝒪 ≥ −C and Λ[1/2] to v₂(u(0)) ≥ −C needs v_𝒪 to be the Gauss valuation on Λ[1/2]. Supplied by `valuationOfO_genuine` (RC/Rings/OValuation.lean:241) inside `exLimitsUniformLowerBound` (UniformLowerBound.lean:255) |
| 3987–4047, 4050–4141 | (4.6) bookkeeping | OK as arithmetic (`calibration_46` mirrors it). Milne and Edixhoven citations UNVERIFIED |

#### Counts

| field | clauses | with a Q1 route | with a Q2 route | decomposed (Q3) | unresolved (no unconditional route) |
|---|---|---|---|---|---|
| eq35 | 6 (E1–E6) | 1 (E1, conditional on `hE` + Λ[1/2]) | 4 partial (E1, E2, E3, E6), 0 complete | 6 | 6 |
| prim_regular | 8 (P1–P8) | 8, all through one conditional route (`hE` + InLamHalf); P3 also partial via `isGenuineFamilyAt_fibreFamily` | 2 partial (P7, P8), 0 complete | 8 | 8 |

### Second pass: `common_coordinate`, `clearing_model`, `base_zero` (RCLeaves, Leaves.lean:577)

Base: the worktree at main 4cf2d1088. Everything below is static reading. **No Lean check was run (no `RC/` oleans): every Lean claim is UNCHECKED.** Paths are relative to `ZInQKernel/Contrib/` unless they start with `ZInQKernel/` or `blueprint/`. "V" means I read the declaration at the stated line, and every file:line was found with `grep -n`.

Status words for hypotheses: proved (a theorem at main), Prints (a field of `Prints`, CloudB3RC53/Prints.lean:74), field (another RCLeaves field), print-new (a print stated in the tree but not in Prints/RCLeaves), open.

#### Errors found

None. I found no false claim in the steps I read closely, and no citation that I could show does not say what the text uses. The cited prints were not opened (all UNVERIFIED). Two minor citation remarks, which I do not count as errors:
- tex 3483 and 4616 cite "\cite[Proposition 7.8.8(ii)]{nekovar}", but the bibitem (tex 11125-11126) lists "Theorems 6.3.4 and 7.8.8". "Proposition" and "Theorem" disagree. I did not check which is right against the print.
- tex 4345 says "The conductor-one height formula makes the specified point torsion" with no citation at that line. The same formula is cited at tex 2428 as \cite[Theorem 1.1]{cst} (bibitem tex 11181: Cai–Shu–Tian, Explicit Gross–Zagier and Waldspurger formulae, ANT 8 (2014)). Lean uses `Prints.cst` for it.

Checked by hand or numerically with exact rationals (5 random instances each):
- q²l_q = e_q² + (q−1)(q−1−(z+z⁻¹)e_q) (tex 4209-4211);
- q²l_q = (q−1)² + a² − a(q+1)s + qs² and v_q = (q−1)/(2q²e²)·(−(q+1)e² + (q−1) − s e) (tex 4310-4313);
- δ_q = det(zFr−q)det(z⁻¹Fr−q) = q⁴l_q (tex 4179-4182);
- det(Φ−r) = r(r+1−a) (tex 5319-5322);
- DC = CA in (4.4) when g² = 1 and Φg = gΦ (tex 3473-3477);
- ũ_x = η_xκ_xα_x(2^{−a}β_x)T_x = 2^{−a}η_xQ_x/Δ_x³ with Q = κZWP, Z = Δα, W = Δβ, P = ΔT (tex 5571-5604);
- f_xũ_x = d_x (tex 5619-5621);
- the generic-pattern dichotomy at the base (tex 4353-4360).

---

#### 1. `post.common_coordinate : CommonCoordinateInputsNF` (OneProof/RC/Wiring/CommonCoordinate9.lean:39)

rc-steps rows: r1 = `PostLeaves.common_coordinate` (OneProof/RC/Wiring/Leaves.lean:466), r2 = `:def` (CommonCoordinate9.lean:39). Every clause below covers both r1 and r2.

The definition is `∃ hE C, ∀ Co Ce F, FinalFamilyAt → ∀ x, Nonempty (CommonCoordinateTrianglesLF C D F x)`. The structure is at OneProof/RC/Wiring/CommonCoordinate6.lean:51 with fields `hgood`, `u`, `hprim`, `eps`, `hstep`, `htilde`.

Exact content (V, PROVED). Assume ℓ > 0 and S₀ ⊆ D.S. The second holds because it is the field `support_base`, OneProof/RC/Wiring/StageData.lean:96. Under these, the leaf is equivalent to: (4.7) ∧ (ũ_x = u_prim,x where `unusedAt = ∅`) ∧ (u_prim,x is the t-expansion of an element of F). This combines three theorems:
- `commonCoordinateInputsLF_iff_NF` (CommonCoordinate9.lean:51);
- `commonCoordinateInputsLF_iff_of_support` (OneProof/RC/Wiring/CommonCoordinate6Exact.lean:87);
- `commonCoordinateInputsL_iff_exact` (CommonCoordinate6Exact.lean:28).

(4.7) alone does not imply the leaf: `commonCoordinateInputsLF_not_of_target` (OneProof/RC/Wiring/CommonCoordinate6Bridge.lean:29).

| step (tex) | citation as printed | Lean at main | Q1 | Q2 | Q3 | mark | tier | what a discharge would remove |
|---|---|---|---|---|---|---|---|---|
| CC1: E_ℓ elliptic and a coefficient datum (4142; 2599) | none | `hE`, `C : TateCoef` (CommonCoordinate9.lean:39-41) | yes: `isElliptic_Ecurve` (OneProof/RC/Wiring/CommonCoordinate6NonVacuity.lean:90; needs ℓ > 0) and `TateCoef.rat` (OneProof/RC/Wiring/CommonCoordinate6Frobenius.lean:150), both proved. This is how the `iff_of_support` proof builds the leaf. | none | not needed | V | cheap | Nothing of substance. `C` is existential, and only tr/det enter. |
| CC2: graph primes good (4143; 2678-2680) | none | `hgood` (CommonCoordinate6.lean:57) | yes: `goodAt_of_support` (CommonCoordinate6Exact.lean:68). Its hypotheses are ℓ > 0 and S₀ ⊆ D.S, which is `support_base` (proved per the docstring). | none | not needed | V | cheap | Nothing; it is automatic. |
| CC3: tr ρ_T(Fr_q) = a_q, det = q (4202-4207) | none at 4202-4207 (docstring: Silverman AEC V.2.3.1, III.8.6, VII.3.1(b), VII.4.1) | not an input of NF | yes: `frobeniusTrace_proved` (CommonCoordinate9.lean:32), from `frobeniusTrace_of_dictionary` (OneProof/RC/Wiring/CommonCoordinate7Frobenius.lean:178) and `localGlobalFrobenius_proof` (OneProof/RC/Wiring/CommonCoordinate8.lean:63); proved. Also `trace_det_frobMat` (CommonCoordinate6.lean:88). | none | already done | V | done | none |
| CC4: u_∅ ∈ F with t-expansion u_prim,x, i.e. u_prim regular at t = 0 at every address (4153-4154; 3877-3892; 4334-4336) | none | `u`, `hprim` (CommonCoordinate6.lean:60-63). `IsTExpansion` (OneProof/RC/Wiring/Uniform.lean:111) forces no pole at t = 0. | no unconditional theorem. Conditional: the `genuineS` route (CC5 row) supplies it with everything else. Regularity is also the content of field `prim_regular` (docstring: equivalent to `∀ F x, InLamHalf (uPrim F x)` given genuine fibres). | none | Q3-CC4 | V | medium | The regularity of u_prim at every address as an input of this leaf. It duplicates part of `prim_regular`. |
| CC5: (4.7) at each relaxation step, with ε_q ∈ Λ^× (4157-4194) | \cite[Sections 6.4.1--6.4.3]{nekovar} (4165) | `eps`, `hstep : NaturalStep (frobMat C p) …` (CommonCoordinate6.lean:65-75). `NaturalStep` is at CloudB3RC53/CommonCoordinate/NaturalStep.lean:77. | Partial: `step47_of_naturalStep` (OneProof/RC/Wiring/CommonCoordinate5.lean:216; proved) turns NaturalStep into (4.7), but NaturalStep stays an input. Conditional, whole leaf: `commonCoordinateInputsNF_of_genuineS` (OneProof/RC/Wiring/CommonCoordinate19Leaf.lean:113). Its hypotheses are listed after this table. Older routes with the same shape: `commonCoordinateInputsNF_of_genuine` (OneProof/RC/Wiring/CommonCoordinate17Leaf.lean:164) and `…_of_genuineK` (OneProof/RC/Wiring/CommonCoordinate18Leaf.lean:161). | blueprint/…/section-8/equation-4-7-unused-prime-comparison.md, lean `step47_of_naturalStep`: concludes (4.7) at a step from `NaturalStep` with tr = a_p and det = p; NaturalStep remains. | Q3-CC5 (a)-(f) | V | big | The existential step model. It is not tied to the actual Selmer complexes (Leaves.lean:462-463). |
| CC6: corrected coordinate ũ = ηu_rel, η ∈ 𝒪[G], ũ_x = ε_xu_prim,x (4146-4152, 4196-4231, 4290-4327) | none | `htilde : IsTExpansion (etaF * u (unusedAt)) (uTilde)` (CommonCoordinate6.lean:76-77) | The algebra is proved: `resG_eU_mul` (OneProof/RC/Wiring/CommonCoordinate6Residue.lean:57: ē_q = t²/(1+t)), `eval_etaU` (OneProof/RC/Wiring/CommonCoordinate5Universal.lean:258), `etaF_not_regular_single` (OneProof/RC/Wiring/CommonCoordinate5Bridge.lean:194), `corrected_eq` (CommonCoordinate5.lean:269). The identification of the interface's `uTilde` with ηu_rel is open (conditional through `genuineS`). | blueprint/…/section-8/lemma-8-10-common-coordinate.md, lean `commonCoordinateTarget_of_NF` (CommonCoordinate9.lean:59), `CommonCoordinateTarget` (OneProof/RC/Wiring/Data.lean:131), `CommonCoordinateTrianglesL.corrected_eq` (= CommonCoordinate5.lean:269): these consume the leaf and conclude ũ = εu_prim. The model remains. | Q3-CC6 | V | medium | The pinning of `RCData.uTilde` as η times the actual relaxed coordinate. |

Hypotheses of the conditional Q1 route `commonCoordinateInputsNF_of_genuineS` (CC5 row), all UNCHECKED:
- `MilneADT_I_2_8` (OneProof/RC/Limits/LocalPrints.lean:72): print-new. The manuscript cites \cite[I.2.3 and I.2.8]{milne} at tex 4547, not in Lemma 4142.
- `IwasawaGenerators` (OneProof/RC/Local/TameLocalPlace.lean:77): print-new, GLUE. It is uncited in the manuscript (its docstring says so).
- `genuineCochainsInjective_proved` (RC53Assist/NoetherianInjective/GenuineInjective.lean:32): proved.
- per family, a `GenuineFamilyMovingCharacter` (OneProof/RC/Wiring/InnerLimitFamilyPinGenuine.lean:77). `exists_genuineFamilyMovingCharacter` (CloudB3E1RingClass/CurveData.lean:157) proves one, given:
  - `RCSteps` fields companion etc.: field;
  - `SerreThm3` (OneProof/RC/PrintsArith/Serre.lean:61) and `CMjInteger` (Serre.lean:174): print-new;
  - `FrobeniusTrace`: proved.
- `StagedPresentation` (OneProof/RC/Wiring/CommonCoordinate19Staged.lean:104): open.
- `E2ChainInputsS` (OneProof/RC/Wiring/CommonCoordinate19E2.lean:220): data plus `CCLThm2_15AppliedWithUnits` (OneProof/RC/PrintsArith/Heegner.lean:202), print-new = \cite{ccl} Thm 2.15, tex 2918.
- `GenuineStageSTUS` (OneProof/RC/Wiring/CommonCoordinate19Pin.lean:345): open.

##### Q3 decompositions (common_coordinate)

**Q3-CC4.**
- (definition, tex 3877-3892) u_prim,x := the coordinate of [z]⊗[λ_z] in the retained integral determinant basis of the actual primitive complex C_P(x) over F. It is 0 if C_P(x) is generically acyclic. So u_∅ ∈ F by definition.
- (ELLIOT, tex 4976-5197, Proposition on height-one regularity; base case tex 4350-4368) `∀ F x, InLamHalf (uPrim F x)`. This is the field `prim_regular`'s target. Sketch: `IsTExpansion (u_∅) (D.uPrim F x)` follows from these two.
- (GLUE) The interface's `D.uPrim F x` is the t-expansion of that F-element (the RCData identification).

**Q3-CC5** (one unused prime q at x; one Prop each):
- (a) PRINT \cite[Sections 6.4.1--6.4.3]{nekovar} (UNVERIFIED): naturality of the cup pairing under the change of local conditions, β_R(v, iw) = β_P(jv, w) (tex 4165-4167). Lean has the proved algebraic form `SelmerFunctionals.restrict` (CloudB3RC53/CommonCoordinate/NaturalStep.lean:66) once the retained pairing data exist.
- (b) ELLIOT (tex 4168): actual norm identity z_R = e_q·i(z_P) with retained boundary. It comes from (4.1), which is PRINT \cite{ccl} Theorem 2.15 (tex 2918-2925; UNVERIFIED).
- (c) ELLIOT (tex 4169-4171): the paired strict lift j z_S = e_q^c z_{P⊥}, and e_q^c = e_q because conjugation sends z ↦ z⁻¹.
- (d) ELLIOT (tex 4172-4174), from (a)-(c): λ_R ∘ i = e_q λ_P.
- (e) algebra (tex 4178-4182; checked): δ_q = q⁴l_q.
- (f) ELLIOT plus PRINT \cite[Proposition 7.8.8(ii)]{nekovar} (support change, tex 3483; UNVERIFIED): the support triangle C_P → C_R → Q_q gives l_q u_rel = e_q² ε_q u_prim, with ε_q a Λ-unit. ε_q comes from the mapping-cone sign, unit-disk determinants of the retained free models, and q⁻⁴ (tex 4183-4194).
- Sketch: `NaturalStep (frobMat C q) q q⁻¹ a_q z z⁻¹ (u T) (u (insert q T)) ε LamUnitF LamUnitF` for the actual retained models at every T ⊆ U_x. The one-prime-at-a-time form is a DEPARTURE of form, below.

**Q3-CC6.**
- (definition, tex 4224) ũ := η·u_rel, with u_rel the coordinate relaxed at all of U_x.
- (GLUE) `D.uTilde F x` is the t-expansion of `etaF·u(U_x)`.
- Regularity of ηu_rel follows from (4.7) and CC4 (`corrected_eq`; proved).

##### Departures (common_coordinate)

- D-CC1. The coefficient datum is existential, one for all families (Leaves.lean:463-464; CommonCoordinate6.lean:34-37). The text fixes K = ℚ(√k) and its S (tex 2599, 2720, 4232-4236).
- D-CC2. Scope: the field is also requested in Branch 1 (Leaves.lean:464-465). The text works in the remaining branch only (tex 5209-5211, Section rc).
- D-CC3. Relaxation one prime at a time (CommonCoordinate6.lean:26, 66-67). The text does one support triangle per unused prime, then takes the product (tex 4183-4194, 4222-4227). This is a departure of form.
- D-CC4. Scope of `hprim`: u_prim regular at t = 0 is required at every address (CommonCoordinate6.lean:58-63). The lemma claims nothing about regularity ("At any character where the primitive coordinate is regular", tex 4153-4154). Regularity is proved elsewhere (tex 4976-5197). At the base it is proved only under full Selmer corank one (tex 4331-4336).
- D-CC5. The step models and coordinates `u` are existential, not tied to the actual complexes, class or functional (Leaves.lean:462-463; CommonCoordinate6.lean:58-59).
- D-CC6. Not a departure: "ε_x = 1 where nothing is unused" is implied by the text. At an all-active character every factor 1+v_q(1+g_q) is 1 (tex 4214-4217), so η_x = 1, and u_rel = u_prim with no relaxation.

---

#### 2. `post.clearing_model : ClearingInputsG3Q2` (OneProof/RC/Wiring/ClearingFull.lean:80)

rc-steps rows:
- r1 = `PostLeaves.clearing_model` (Leaves.lean:534)
- r2 = `:def` (ClearingFull.lean:80)
- r3, r4 = `>ClearingInputsG3` and `:def` (CloudB3RC53/ClearingComplex/FullConditionE1a.lean:197)
- r5, r6 = `>…>ClearingInputsCx` and `:def` (OneProof/RC/Wiring/ClearingComplex3.lean:39)

The consumer is `clearingTarget_of_G3Q2` (ClearingFull.lean:104; proved), through:
- `clearingInputsG3_of_G3Q2` (ClearingFull.lean:95), which forgets `below`, `lies`, `two`, `hqq`;
- `clearingInputsCx_of_G3` (FullConditionE1a.lean:209);
- `coordLink_of_orig3` (FullConditionE1a.lean:162).

It also needs `HeightOneTarget` (Data.lean:136), which comes from the fields `prim_regular` and `common_coordinate`. The leaf is non-vacuous only for ũ = 0: `clearingInputsG3Q2_of_zero` (OneProof/RC/Wiring/ClearingFullNonVacuity.lean:79).

| step (tex) | citation as printed | Lean at main | Q1 | Q2 | Q3 | mark | tier | what a discharge would remove |
|---|---|---|---|---|---|---|---|---|
| CL1: fixed final K and constants d_K, h_K, c_E, t_K before the family (5209-5211, 5254-5262, 5641-5643). Rows r1-r6. | none | `∃ K … dK hK cE tK` (ClearingFull.lean:81-82) | Trivial as data; nothing pins K = ℚ(√k). | none | definition; see D-CL1 | V | cheap | The freedom of K, if it were pinned. |
| CL2: cancellation core `FullCore` (5389-5430, 5455-5486): lifted family model over Λ[G], new summands in degrees 1-2, B₀ = diag(A_q), det A_q = t^{d_q}v_q + 2w_q with d_q ≤ 4, T₀ = Y₀ = 0, central Smith form. Rows r1-r4. | \cite[Proposition 7.8.8(ii)]{nekovar} for the triangle (3483) | `Identification3.toFullCore` fields (CloudB3RC53/ClearingComplex/FullConditionIdentification.lean:91-128); `isUnit_B_full` (FullConditionIdentification.lean:68; proved) | No theorem for the actual model. Abstract inhabitants only: `fullCore_nonempty_empty` (CloudB3RC53/ClearingComplex/FullConditionNonVacuity.lean:119) and `fullCore_nonempty_unit` (:123). | blueprint/…/section-9/equation-5-8-inverse-blocks.md: `PoleData.inv_neumann` (OneProof/RC/Determinant/Pole.lean:201) and `newLocal_family_pole_genuine` (OneProof/RC/Determinant/Genuine.lean:65) give the (5.8) pole bound from the det form. They consume the core and do not conclude it. | Q3-CL2 | V | big | The existential matrix model, which is not tied to the retained finite free family model. |
| CL3: budget (5.7) `BudgetInputsAt` (5254-5388): total rank ≤ 2d_K+12, the (5.7d) sequence, torsion lengths t_K, h_K, length J ≤ 2c_E, free ranks 1. Rows r1-r4. | \cite[5.1.1--5.1.6 and 6.3.4]{nekovar} (5276) | `budget` field (FullConditionIdentification.lean:118); `BudgetInputsAt` (CloudB3RC53/ClearingComplex/NewLocalModel.lean:266) | No genuine instance. | blueprint/…/section-9/equation-5-7-fixed-field-budget.md: `fixed_field_budget` (OneProof/RC/Determinant/BudgetLength.lean:492) and `budget_rank` (CloudB3RC53/RankCounts/SmithBudgetRank.lean:118) derive (5.7) from (5.7a)-(5.7d) and the length facts. Those inputs remain; `valuation_f0` (OneProof/RC/Determinant/Clearing.lean:316) uses the budget. | Q3-CL3 | V | big | Abstract H1C … H3C. They are not tied to C_K (D-CL5). |
| CL4: Galois comparisons and two-place data (3470-3499, 5234-5238, 5247, 5455-5463): `Mf`, `Δf` full at new places, `ψf`; `R₀`, `M₀`, Nekovář's finite setting; `ψ0`, `ψold`, `square`; tame models; `below`, `lies`, `two`, `hqq`. Rows r1-r2 (two-place), r3-r4. | \cite[Proposition 7.8.8(ii)]{nekovar} (3483) | FullConditionIdentification.lean:220 onward; ClearingFull.lean:46-56 | Partial: `quotMap_quasiIso` (FullConditionIdentification.lean:376; proved) and `Identification3Q2.card_newPlaces` (ClearingFull.lean:57; proved). | blueprint/…/section-9/equation-5-6-support-triangle.md: `galoisFullSES`, `galoisFullSES_shortExact` (CloudB3RC53/ClearingComplex/FullConditionSelmer.lean:243, 255). Proved: the genuine SES C(ur) → C(full) → ⊕ singular. | Q3-CL4 | V | big | Nothing in the deduction. These fields are outside `clearingTarget_of_G3Q2`'s closure (Leaves.lean:523-528). Their weight is only faithfulness. |
| CL5: actual cycle z, closed functional λ, correction η over 𝒪[G] (5506-5517; 3704-3880; 4211-4222). Rows r1-r4. | none at 5506-5517 | `z`, `lam`, `hz`, `hlam`, `η` (ClearingFull.lean:86-91) | Data only. Related, not tied: `correctedIsEta_of_triangles` (CloudB3RC53/CoordLink/Bridge47.lean:105). | blueprint/…/section-8/proposition-8-6-paired-functional.md: `pairedFunctionalSelmer_proof` (CloudB3RC53/PairedFunctional/SelmerCone.lean:244) and `pairedFunctionalHeightOne_proof` (CloudB3RC53/PairedFunctional/HeightOneProposition.lean:113) build an integral closed functional from the cone hypothesis (ELLIOT local computation). The cone hypothesis remains. | Q3-CL5 | V | medium | The provenance of z, λ, η (D-CL4). |
| CL6: `OrigCoordLink3`: where Δ_x ≠ 0, ũ_x = η_x·KM-coordinate of [z]⊗[λ] of the pre-cancellation complex (5601-5617; 3877-3892; 4224). Rows r1-r6 (r5-r6 in the form `CoordLink`/E1a). | none | `OrigCoordLink3` (FullConditionE1a.lean:145) | Only conditional or degenerate theorems: `origCoordLink3_zero` (ClearingFullNonVacuity.lean:46; needs ũ = 0); `origCoordLink_of_relIsKMG_urelK` (OneProof/RC/Wiring/ClearingComplex4Bridge.lean:42), which is for the older `OrigCoordLink` and still needs `RelIsKMG`. | blueprint/…/section-9/proposition-9-8-common-denominator.md: `clearingTarget_of_G3Q2`, `ClearingTarget` (Data.lean:141), `valuation_f0`, `f_pole` (Clearing.lean:316, 351) consume it. | Q3-CL6 | V | big | The coordinate identification. For the same actual objects it is a definition (Leaves.lean:529-531), but the interface does not supply the provenance. |
| CL7: (5.9) from the above (5487-5645). Information only. | none | not an input | proved: `clearingTarget_of_G3Q2` | proposition-9-8 (above); blueprint/…/section-9/equation-5-10-choice.md (`choice510_exists`, OneProof/RC/Boolean/MissingAddress.lean:102) and blueprint/…/section-9/proposition-9-9-coefficient-transfer.md (`coefficient_transfer`, OneProof/RC/Boolean/CoefficientTransfer.lean:137) are downstream consumers | n/a | V | done | none |

##### Q3 decompositions (clearing_model)

**Q3-CL2.**
- (a) ELLIOT, tex 5394-5402. At augmentation the representation is unramified at Q. The support-change triangle (5.6) gives a finite free model D of C_0 with graded module C_old ⊕ ⊕_q Q_q and an upper triangular differential. Cited PRINT: Nekovář Prop. 7.8.8(ii) (tex 3483; UNVERIFIED).
- (b) ELLIOT, tex 5404-5407. Unit-disk cancellation in C_0 lifts to C over R = Λ[G], because I_G ⊆ Jacobson radical.
- (c) GLUE, tex 5409-5411. A homotopy equivalence between minimal bounded free complexes over a local ring is degreewise invertible (Nakayama).
- (d) ELLIOT, tex 5412-5420. Conjugating by lifted matrices makes the augmentation exactly d_D. Hence B₀ = diag(A_q) and T₀ = 0 (tex 5421-5423).
- (e) ELLIOT, tex 5455-5465. A_q mod 2 = diag(t, t, −t/(1+t), −t/(1+t)), so det Ā_q = t⁴/(1+t)², which gives det A_q = t⁴v_q + 2w_q (d_q = 4).
- (f) ELLIOT, tex 5522-5528. The central Smith form, by Smith decomposition of D_c over ℤ₂ with constant ℤ₂ basis changes.
- Sketch: `∃ C : FullPreComplex (Λ[G]), C.map aug ≅ actual model of (C_b)_0 ∧ hB0 ∧ hT0 ∧ hY0 ∧ central_full`.

**Q3-CL3** (each a separate Prop about the genuine C_K over the fixed K):
- (a) PRINT \cite[5.1.1--5.1.6 and 6.3.4]{nekovar} (UNVERIFIED) plus ELLIOT. (5.7a): dim_{F₂} H^i(C_K ⊗^L F₂) = (2, d_K, d_K, 2) (tex 5271-5281).
- (b) ELLIOT. H⁰(C_K) = 0 and H¹(C_K)_tors = E(K)[2^∞] (tex 5283-5292).
- (c) ELLIOT, by integral self-duality (Nekovář as in (a)). (5.7b): H³(C_K) ≅ Ext¹(H¹(C_K), ℤ₂), with length t_K (tex 5293-5298).
- (d) ELLIOT plus field/Prints. The free ranks in degrees 1 and 2 are 1. This uses universal coefficients and full Selmer corank one for E/K (tex 5263-5267, 5299-5310). Corank one uses the sum-and-difference isogeny (GLUE) and the forward corank-zero theorem: `Prints.kolyvagin` with `KummerCorankZero` (OneProof/RC/Skeleton/Steps.lean:163; GLUE).
- (e) ELLIOT. Singular complexes at the moving places: det(Φ_r − r) = r(r+1−a_r), with v₂ ≤ c_E (tex 5312-5330).
- (f) ELLIOT. (5.7c): C_K → D_c → Q_r survives the inner limit (tex 5331-5350).
- (g) ELLIOT. (5.7d) exactness and h₁ ≤ h_K + 2c_E + 2t_K (tex 5351-5372).
- (h) ELLIOT. Rank ≤ 2d_K+12 and m ≤ d_K+5 (tex 5357-5388).
- The existing proved theorems `fixed_field_budget` and `budget_rank` combine (a)-(h).

**Q3-CL4.**
- (a) GLUE. The family model ⊗ 𝒪[G] is quasi-isomorphic to the genuine family Selmer complex with conditions full at the new places (`ψf`).
- (b) GLUE. Its augmentation mod ρ is quasi-isomorphic to the genuine full-condition complex (`ψ0`), and its old part to the unramified support complex (`ψold`), compatibly with C(ur) → C(full) (`square`).
- (c) GLUE. Tame models are quasi-isomorphic to the genuine local complexes at the new places (`tame`; (4.4), tex 3470-3481).
- (d) definition, tex 5247 and 5456-5457. Two conjugate places over each split q, with residue cardinality q.
- PRINT behind (b): Nekovář Prop. 7.8.8(ii) (UNVERIFIED). The tree has a statement `NekovarProp788ii` (referenced at FullConditionIdentification.lean:69-71). Per the docstring it is not in the deduction's closure.

**Q3-CL5.**
- (a) definition. z = the actual retained class transported to D. λ = 2^aλ_z, with λ_z = PD(−, j⁻¹c(z)) (tex 3742-3749, 3845-3849, 5513-5515).
- (b) ELLIOT (tex 3838-3855). j is an integral homotopy equivalence over S = 𝒪[G], because the active and moving local complexes have integral contractions. This is the hypothesis of `PairedFunctionalSelmer`.
- (c) definition plus proved algebra (CC6). η = ∏_q (1+v_q(1+g_q)) (tex 4214-4218).

**Q3-CL6.**
- (a) definition, tex 3877-3892. The coordinate of [z]⊗[λ_z] in the retained basis of the pre-cancellation complex.
- (b) ELLIOT, tex 5508-5512. The cancellation factor κ = det(B)⁻¹ (in Lean, proved: `coordLink_of_orig3`).
- (c) ELLIOT. CC6 (ũ = ηu_rel) and (4.7).
- (d) GLUE, the scalar dictionary (RC53Assist/CoordProvenance/Scope.md). The relaxed scalar of the support-triangle construction equals the coordinate of (a), in one common coefficient realization and the same retained basis.
- The text asserts (d) implicitly at tex 5601-5604 ("This is the same z, functional, basis and multiplier η as in the statement"). Labelled ELLIOT. As a formal step it is an ON THE SPOT identification. Sketch: build both scalars from one retained finite diagram, and show the coordinate is invariant under the retained homotopy equivalences, which have unit determinants.

##### Departures (clearing_model)

- D-CL1. K is existential (ClearingFull.lean:81; Leaves.lean:531). The text has the final K = ℚ(√k) (tex 5209, 5229, 5256).
- D-CL2. Scope: the field is also requested in Branch 1 (Leaves.lean:532-533). The text works only in the branch where the odd empty configuration is not a unit (tex 5210-5211, 5223-5224).
- D-CL3. The two-place data are discarded by the deduction (ClearingFull.lean:93-97; Leaves.lean:523-524). `Q = ∅` is admitted (Leaves.lean:513).
- D-CL4. The family-Selmer clause is met by every complex. `M₀`, `Δ₀` are not related to `Mf`, `Δf`. `OrigCoordLink3` does not supply the provenance of z, λ, η (Leaves.lean:525-531). The text's z, λ are the actual class and paired functional (tex 5513-5515, 5604).
- D-CL5. `BudgetInputsAt` quantifies abstract modules H1C, H2C, J, H3C (NewLocalModel.lean:266-282). The text's are H^i(C_K), J_r (tex 5351-5372).
- D-CL6. Exponent a = 0 (Leaves.lean:522). This is consistent with the text, which permits a = 0 (tex 3864-3869).

---

#### 3. `post.base_zero : BaseZeroLeafInputsText` (OneProof/RC/Wiring/BaseZeroText.lean:174)

rc-steps rows (16):
- b1 `PostLeaves.base_zero` (Leaves.lean:574)
- b2 `:def` (BaseZeroText.lean:174)
- b3, b4 `>BaseZeroLeafInputsSqrt` and `:def` (OneProof/RC/Wiring/BaseZeroSqrt.lean:54)
- b5 `>…>BaseZeroLeafModelSqrt` (BaseZeroSqrt.lean:34); b6-b10 its `.hE`, `.K`, `.P`, `.heegner`, `.core` (BaseZeroSqrt.lean:36, 38, 43, 45, 47)
- b11 `>BaseZeroLeafModelText` (BaseZeroText.lean:154); b12-b16 its `.hE`, `.K`, `.P`, `.heegner`, `.core` (BaseZeroText.lean:156, 158, 163, 165, 167)

The leaf is `SelmerCorankOneOverK ℓ k → AnalyticRank (E^{(k)}) 0 → ∀ Co Ce F, FinalFamilyAt → Nonempty (BaseZeroLeafModelText D F)`. The core is `BaseZeroCoreText` (BaseZeroText.lean:78).

Consumer: `baseZeroTarget_of_leaves` (OneProof/RC/BaseZeroAssembly/Assembly.lean:191) via `baseZeroLeafInputs_of_text` (BaseZeroText.lean:185), plus:
- `RCLeaves.artin` (Leaves.lean:662; a theorem from field `modularNewform` and Prints);
- `Prints.cst`;
- fields `common_coordinate` and `prim_regular`.

The target `BaseZeroTarget` (Data.lean:151) adds `ProductOrderGeTwo` (CloudB3RC53/Basic.lean:83), which equals L'(E/K,1) = 0 given the factorization. This matches the lemma's hypotheses (tex 4331-4333).

| step (tex) | citation as printed | Lean at main | Q1 | Q2 | Q3 | mark | tier | what a discharge would remove |
|---|---|---|---|---|---|---|---|---|
| BZ1: E_ℓ elliptic. Rows b6, b12. | none | `hE` | yes: `isElliptic_Ecurve` (CommonCoordinate6NonVacuity.lean:90; ℓ > 0); proved | none | not needed | V | cheap | nothing |
| BZ2: K = ℚ(√k) split at 2 and conductor-one Heegner point with its data (2834-2838, 2915-2932; 4345-4346; 2599, 2720). Rows b5, b7-b9, b11, b13-b15. | \cite{ccl} Thm 2.15 (2918), for the relations, not the point; no citation for the CM point itself | `K`, `P`, `heegner : HeegnerDataSqrt` (OneProof/RC/Wiring/Height.lean:82) | No theorem builds `HeegnerDataSqrt`. Pieces that are proved: the factorization from `lFactorizationConductorOne_of_artin` (OneProof/RC/Height/ArtinG2.lean:211) via `heegnerData_of_sqrt` (Height.lean:103); a Heegner form from `exists_heegnerForm` (OneProof/RC/StageSelector/Forms.lean:37); the height formula from `hheight_of_heegnerDataSqrt` (Height.lean:115) with `Prints.cst` and `ProductOrderGeTwo`. | none | Q3-BZ2 | V | big | The conductor-one Heegner point, given as data. |
| BZ3: two-term model of the primitive complex at the base over A = Λ_(t), with its retained cycle (4341-4343, 4353-4368). Rows b1, b10, b16 (`m`, `Dm`, `z`, `hz`, `CU`, `e1`, `e2`, `hd`). | none | BaseZeroText.lean:85-118 | Partial: `centralTwoTermModelAt_proof` (CloudB3RC53/MinimalComplexes/BaseZeroBridge.lean:201; proved). It is the Smith reduction of an actual finite free complex over a local ring with central dimensions (1,1) to unit disks plus a two-term model. Composed in `baseZero_node_genuine_of_complex_CST_of_artin` (OneProof/RC/GlueSweep/CentralBaseZero.lean:375). The actual complex is open. | none | Q3-BZ3 | V | medium | The free matrix window; at present `CU` is constrained only in degrees 1-2 (BaseZeroText.lean:105-118). |
| BZ4: central comparison: central H¹ ≅ V₂Sel(E/ℚ) × V₂Sel(E^{(k)}/ℚ) (4350-4352, 3952-3962, 5305-5311). Rows b1, b16. | none | `central : CentralSelmerComparison` (OneProof/RC/BaseZeroLimit/Central.lean:80) | Consumers are proved: `hcentral_of_selmer` (Central.lean:177) and `nonempty_centralSelmerComparison_iff_hcentral` (Central.lean:165; equivalent to rank ρ(Dm) = m). Conditional: `leafCentral` (RC53Assist/CentralKummer/RationalKummer.lean:1106) builds it from pinned input (1) `KummerInputOne` plus universal-coefficient/descent data. Input (1) is characterized by `leaf_input_one_iff` (RationalKummer.lean:1084). | none | Q3-BZ4 | V | medium | An abstract ℚ₂-equivalence with no naturality (BaseZeroText.lean:96-99). |
| BZ5: pairing with Leibniz identity, chain map ψ, cocycle c z; λ = PD(·, ψ(cz)) closed (3704-3880). Rows b1, b16. | \cite[Sections 6.2.5--6.2.8 and Theorem 6.3.4]{nekovar} (3833) | `C'`, `C`, `pd1`, `pd2`, `ε`, `hL1`, `ψ`, `cz`, `hcz` (BaseZeroText.lean:120-139) | Closedness proved: `baseLam_closed` (CloudB3RC53/BaseZeroLam/Lam.lean:71). Construction from a homotopy equivalence j: `exists_baseLam` (Lam.lean:79). ψ and cz are not tied to j⁻¹ or c(z). | blueprint/…/section-8/proposition-8-6-paired-functional.md: `pairedFunctionalSelmer_proof` and `pairedFunctionalHeightOne_proof` (SelmerCone.lean:244; HeightOneProposition.lean:113) build them from the cone hypothesis, which remains. blueprint/…/section-8/lemma-8-2-conjugate-duality.md: `conjActualSelmerDuality_of_prints` (OneProof/RC/KummerMaps/ActualConj.lean:129) and `conjActualSelmerDuality` (OneProof/RC/KummerMaps/ConjComplements.lean:1104) concern finite-level duality, not this core. | Q3-BZ5 | V | medium | The arbitrary ψ and independent cz (BaseZeroText.lean:130-137). |
| BZ6: coordinate statement for the row of λ (Definition, 3877-3892). Rows b1, b16. | none | `uprim`, `hu : IsClassFunctionalCoord` (BaseZeroText.lean:140-145); `IsClassFunctionalCoord` at OneProof/RC/Central/Coordinate.lean:62 | Uniqueness when adj ≠ 0 is proved: `isClassFunctionalCoord_unique` (Coordinate.lean:66). The acyclic case gives u = 0 automatically (z = 0, adj invertible), matching tex 3889-3890. | none | definition once BZ3 and BZ5 are genuine | V | cheap | nothing beyond BZ3/BZ5 |
| BZ7: retained inner-limit data of (4.5) at the base (3912-3921, 3952-3968, 4401-4406). Rows b1, b16. | none | `limit : InnerLimit45Base` (OneProof/RC/BaseZeroLimit/Boundary.lean:108) | Proved: `nonempty_innerLimit45Base_iff` (OneProof/RC/BaseZeroLimit/NonVacuity.lean:371), which is equivalent to z̄ = Lκ(P), L ≠ 0. Proved: `central_eq_zero_of_torsion` (Boundary.lean:290). Conditional: `InnerLimit45Base.ofStages` (Boundary.lean:546) with `boundary45_finite` (OneProof/RC/BaseZeroAssembly/Boundary45.lean:198) supplies `hstage`. Comparison data `pi0`, `hz`, `kappa`, `hkappa` stay. | blueprint/…/section-8/equation-4-5-retained-boundary.md: `boundary45_finite` and `boundary45_finite_of_construction` (Boundary45.lean:198, 266) give (4.5) at each stage from a `SplitNormStage`, class inputs (`hzcls`, Prop ex:arith-finite-heegner), and the `selmerCone_lift` local facts. These remain. | Q3-BZ7 | V | medium | The abstract comparison maps (definitions), which are not tied to the actual cone. |
| BZ8: `hprimId`: u_prim,0 is the t-expansion of `uprim` (3877-3892; 4335-4336, 4362-4368). Rows b1, b16. | none | `hprimId` (BaseZeroText.lean:148-149); `IsTExpansion` forces regularity at t = 0 (Uniform.lean:103-114) | none | none | Q3-BZ8 | V | medium | An assumed regularity that the lemma proves (D-BZ5). |

##### Q3 decompositions (base_zero)

**Q3-BZ2** (the conjuncts of `HeegnerDataSqrt`, Height.lean:82-98):
- (a) PRINT \cite{bcdt} Theorem A (= `Prints.bcdt`) plus GLUE. A weight-2 cusp form f on Γ₀(N) whose q-coefficients are those of L(E, s).
- (b) GLUE (uniformization). A lattice of E (`IsLatticeOf`) and a non-CM lattice. E_ℓ is non-CM per tex 2834, "Fix the non-CM elliptic curve" (definition/ELLIOT).
- (c) GLUE. Parametrization scale κ (`IsParamScale`), the modular parametrization π: X₀(N) → E with π(∞) = 0 (tex 2834-2835).
- (d) field `RCSteps.companion` (OneProof/RC/Skeleton/Steps.lean:197) and definition. The K conditions: degree 2, totally complex, discr ≠ −3, −4, level primes split, 2 split, √k ∈ K \ ℚ (tex 2599, 2720, 2836-2838).
- (e) proved. A Heegner form of discriminant D_K (`exists_heegnerForm`).
- (f) GLUE. CM-point algebraicity: y ∈ E(H₁) with ι(y) = φ_an(cmPoint). The manuscript asserts rationality over H_d without citation at tex 2915-2917 ("Choose the CM points x_d ∈ X₀(N)(H_d)"). Classical (Shimura reciprocity). In the manuscript's terms it is ON THE SPOT. Sketch: Shimura's reciprocity law for CM points on X₀(N).
- (g) GLUE (Galois descent). P ∈ E(K) with P_{H₁} = Σ_{σ ∈ Gal(H₁/K)} σ y.

**Q3-BZ3.**
- (a) ELLIOT plus GLUE (tex 4341-4343). The actual finite free primitive complex over A = Λ_(t), from the retained inner-limit diagrams (Lemma ex:limits-inner-limit, tex 4385-4451), with its retained cycle z.
- (b) ELLIOT (tex 4350-4351). Its central dimensions are (1,1) in degrees 1-2 and 0 elsewhere. This is BZ4 plus duality.
- (c) proved: the Smith reduction, `centralTwoTermModelAt_proof`.
- Sketch: `∃ (I) (deg) (d : Matrix I I A), IsGradedDiff deg d ∧ d*d = 0 ∧ (d models C_P,0) ∧ resDimAt … = (1,1)`.

**Q3-BZ4.**
- (a) ELLIOT, tex 3952-3962. i: K₀ → R₀ is a quasi-isomorphism (local rational vanishing at the changed places).
- (b) GLUE, tex 5305-5311. H¹(K₀) = V₂Sel_{2^∞}(E/K) by universal coefficients, with the divisible part of Ш.
- (c) GLUE, tex 2616-2626. V₂Sel(E/K) = V₂Sel(E/ℚ) ⊕ V₂Sel(E^{(k)}/ℚ) (eigenspaces after inverting 2).
- (d) GLUE. Unit-disk cancellation is a homotopy equivalence over A and commutes with A → ℚ₂.

**Q3-BZ5.**
- (a) PRINT \cite[Sections 6.2.5--6.2.8 and Theorem 6.3.4]{nekovar} (tex 3833; UNVERIFIED). The retained global duality pairing PD with its Leibniz identity.
- (b) ELLIOT (tex 3838-3855, 3895-3950). j: C_{U⊥} → τ*C_U is an integral homotopy equivalence over A (active contraction with C = −2 ∈ A^×; moving-prime adjugates).
- (c) definition (tex 3846-3847). ψ := j⁻¹, cz := c(z).

**Q3-BZ7.**
- (a) PRINT \cite{ccl} Thm 2.15 via (4.1) (tex 2918-2925; UNVERIFIED). The split norm relation at each stage.
- (b) ELLIOT. Prop ex:arith-finite-heegner (H11) for I = ∅ (`hzcls`).
- (c) ELLIOT (tex 3919-3920). Local onto/injective facts for the Selmer-cone lift.
- (d) definitions with ELLIOT (tex 3952-3968). The central comparison `pi0` and κ = i∘κ_K, with c(iP) = q c_K(P).

**Q3-BZ8.** This is the lemma's conclusion "regular at (t)". It is proved in the text by:
- (a) ELLIOT (tex 4353-4360). The dichotomy: generically acyclic, or (1,1) in degrees 1-2. Checked.
- (b) definition (tex 3889-3890). Acyclic ⇒ u = 0.
- (c) ELLIOT (tex 4362-4368). In the (1,1) case no disk with r > 0 occurs, so integral determinant base change identifies the coordinate with its central tensor. It is therefore regular, and it is 0 when [z]₀ = 0.
- With BZ3 genuine, (a)-(c) prove `∃ uprim, IsTExpansion uprim U` for U := the expansion. What is left is GLUE: `D.uPrim F 0` is that U.

##### Departures (base_zero)

- D-BZ1. `CU` is constrained only in its degree 1-2 window. `cz` is independent of z. `ψ` is an arbitrary chain map. `central` is an abstract equivalence (BaseZeroText.lean:96-99, 103-105, 130-137; Leaves.lean:569-573). The text's are the actual complex, c(z), j⁻¹ and the natural comparison (tex 3846-3847, 3952-3966).
- D-BZ2. The Selmer group over K is replaced by two rational coranks (`SelmerCorankOneOverK`, OneProof/RC/Skeleton/Steps.lean:155; Central.lean:77-79). This is a departure of form, the identity used at tex 2616-2626.
- D-BZ3. `InnerLimit45Base`: the ranks N, M0 are fixed; the comparison is recorded only in degree one at the centre (Boundary.lean:43-49, 87). The text bounds ranks on a set in the ultrafilter (tex 4444-4445).
- D-BZ4. K is existential, but `HeegnerDataSqrt` forces finrank 2 and √k ∈ K \ ℚ, so K ≅ ℚ(√k). There is no effective departure from tex 2599. The factorization L(E/K) = L(E)L(E^{(k)}) (tex 4345-4346, 5736) is replaced by the K conditions, and it is proved from `RCLeaves.artin`.
- D-BZ5. `hprimId` (via `IsTExpansion`) assumes that u_prim,0 is regular at t = 0. The lemma proves this (tex 4335-4336, 4362-4368). Lean's other fields cannot derive it, because the window model is free. This input is conclusion-shaped.
- D-BZ6. The leaf has no Branch-1 caveat in its docstring. The text works in the final fixed-K construction (tex 4331).

---

#### Manuscript check (steps read closely)

| tex | step | verdict |
|---|---|---|
| 4142-4156 | Lemma ex:arith-common-coordinate statement | OK |
| 4157-4167 | cup-pairing naturality, \cite[6.4.1--6.4.3]{nekovar} | unverified (print) |
| 4168-4177 | z_R = e_q i(z_P), e_q^c = e_q, λ_R∘i = e_qλ_P | OK |
| 4178-4182 | δ_q = q⁴l_q | OK (checked) |
| 4183-4194 | (4.7) and the unit claim (unit disks, limits) | OK as stated (ELLIOT; limits of A_i-units not detailed) |
| 4196-4208 | ē_q = t²/(1+t); a_q even because E[2] is rational | OK |
| 4209-4222 | q²l_q identity, v_q ∈ 𝒪[G], η | OK (checked) |
| 4232-4289 | simultaneous prescriptions, class-group compatibility | read only; not keyed to these fields |
| 4290-4320 | Frobenius-lift independence, (1+g_q)(v'−v) = 0 | OK (needs R 2-torsion-free, stated) |
| 4310-4320 | expansions of q²l_q and v_q; l̄_q = t⁴/(1+t)² | OK (checked) |
| 4330-4339 | Lemma ex:arith-base-zero statement | OK |
| 4340-4348 | torsion via height formula, z₀ = 0 via (4.5) | OK; the height formula is uncited at this line (cited at 2428) |
| 4349-4360 | central (1,1), Smith dichotomy | OK (checked) |
| 4361-4376 | regularity, u_prim,0(0) = 0, ũ₀ = ε₀u_prim,0 | OK |
| 3470-3481 | (4.4), augmentation splitting | OK (checked) |
| 3483-3499 | support change \cite[Proposition 7.8.8(ii)]{nekovar} | unverified; Prop/Thm label mismatch with the bibitem |
| 3704-3880 | paired functional, integral closed lift | OK as argument (ELLIOT); Nekovář citation at 3833 unverified |
| 3877-3892 | Definition ex:arith-coordinate | OK (definition) |
| 5208-5232 | Lemma ex:limits-fixed-field-budget statement | OK |
| 5234-5250 | (5.6), residual order four | OK |
| 5254-5270 | d_K, t_K, h_K finite; corank one | OK |
| 5271-5281 | (5.7a), \cite[5.1.1--5.1.6, 6.3.4]{nekovar} | OK given the print (unverified) |
| 5283-5310 | H¹_tors = E(K)[2^∞], (5.7b), free ranks one | OK |
| 5312-5330 | singular complex, det(Φ−r) = r(r+1−a) | OK (checked) |
| 5331-5350 | (5.7c) in the limit | OK |
| 5351-5372 | (5.7d), h₁ ≤ h_K+2c_E+2t_K | gap filled: H⁰(D_c) = 0 is implicit (H⁰(C_K) = 0, and Q_r sits in degrees 1-2) |
| 5373-5388 | (5.7) rank and m bounds | OK |
| 5389-5430 | lift over Λ[G], B₀ = diag(A_q), T₀ = 0, Schur | OK |
| 5431-5486 | (5.8), pole ≤ 4M; Ā_q entries; det Ā_q | OK (orders checked) |
| 5487-5505 | Proposition ex:limits-fixed-field-clearing statement | OK |
| 5506-5545 | Δ, v₂Δ₀(0) ≤ h₁ | OK |
| 5546-5600 | single-inverse cancellation, T, P = ΔT, Q | OK (checked) |
| 5601-5617 | ũ_x = 2^{−a}ηQ/Δ³; acyclic case | OK (checked); the "same z, functional, basis" identification is asserted (see Q3-CL6 (d)) |
| 5618-5645 | f, d, (5.9), L_T(M) = 16(d_K+5)M | OK (checked) |

#### Counts

| field | clauses | with a Q1 route (complete / conditional) | with a Q2 route (partial) | decomposed (Q3) | unresolved |
|---|---|---|---|---|---|
| common_coordinate | 6 (CC1-CC6) | 3 complete (CC1, CC2, CC3); 3 conditional through `commonCoordinateInputsNF_of_genuineS` (CC4, CC5, CC6) | 2 (CC5: equation-4-7; CC6: lemma-8-10, as consumer) | 3 (CC4, CC5, CC6) | 0 (CC4 overlaps field `prim_regular`) |
| clearing_model | 6 inputs (CL1-CL6) plus CL7 info | 0 complete; 2 partial or degenerate (CL4 `quotMap_quasiIso`; CL6 only at ũ = 0 or via `RelIsKMG`) | 4 (CL2 eq-5-8, CL3 eq-5-7, CL4 eq-5-6, CL5 prop-8-6); CL6 only consumed (prop-9-8) | 5 (CL2-CL6); CL1 is a definition | 0; CL6 (d) is an ON THE SPOT identification step |
| base_zero | 8 (BZ1-BZ8) | 1 complete (BZ1); 5 partial or conditional (BZ3 Smith reduction, BZ4 `leafCentral`, BZ5 `baseLam_closed`/`exists_baseLam`, BZ6 uniqueness, BZ7 `ofStages` + `boundary45_finite`) | 2 (BZ5 prop-8-6, BZ7 eq-4-5); lemma-8-11 (`baseZeroTarget_of_LF`, CommonCoordinate6.lean:124) only consumes the leaf | 6 (BZ2, BZ3, BZ4, BZ5, BZ7, BZ8) | 0; BZ2 (f) is uncited in the manuscript (ON THE SPOT / classical GLUE) |

## Departures

Changes to the plan's list (numbers 1–20 are the plan's):

| # | change | Lean lines | tex lines |
|---|---|---|---|
| 6 | **status changed**: no longer "reroute; for Jack" but "manuscript correction". The text's "every total type" is false at negative types of root number −1. The Lean's prepared/referenced types are the repaired reading | RC/Wiring/AuxFactor3.lean:64, 82–87, 95; RC/AuxInputs/Source.lean:20, 31 | 2360–2366, 10131–10132 (false); 2384–2385, 10139 (used); 1976–1979, 8586–8588 (parity) |
| 8 | **refined**: the faithful route `AddressDensityLeafGenuineEven` is not an equivalent swap ((O1)–(O3) in "Plan routes, checked") | RC/EvenReading/DensityLeaf.lean:58–72; RC/AddressGenuine/DensityLeaf.lean:97–100; Chebotarev.lean:370 | 10288–10322 |
| 5 | **refined**: pinning is stronger, not neutral. At N₀ = 0 the cube clause becomes "every partitionable corank-zero d is a unit", which is stronger than the text in that clause, while bullet 2 becomes weaker | RC/Wiring/EvenUpper3.lean:46–52; RC/Even/EvenSource.lean:155 | 1836–1837, 1864–1869, 10114–10125 |

New departures:

| # | where | departure | Lean lines | tex lines |
|---|---|---|---|---|
| 21 | G.2 / G-3 | the plan's `EvenSideLeaves` needs `W.Partitionable = partitionCertificate …` (equality); with only the forward inclusion the even upper consumer does not reach W | RC/AuxInputs/Assembly.lean:142–147; RC/EvenUpperCubes/Application.lean:253–260; RC/Wiring/EvenUpper3.lean:50 | 2181–2185, 2296–2297 |
| 22 | G.4 | the packet premise `hlow` (old unit) is not a consequence of G.2's even source unless \|k\| is a unit of the source of its type | RC/KsplitHpacket/Packet.lean:152; RC/AuxInputs/Source.lean:61–63 | 10303–10314 |
| 23 | §7.6 / G.4 | `CompanionLeaf` omits "k is a unit of the separate even symbol". `exists_companion`'s k comes from nonvanishing, not from that symbol, and the address leaf needs the unit condition at the same k | RC/Wiring/CompanionLeaf.lean:25–29; ZInQKernel/Contrib/CloudB3RC53/Companion/Leaf.lean:79–96 | 2596–2599, 10260, 10276, 10312–10314 |
| 24 | §9.4 / (3.5) | in `Eq35InputsGenuineABoundedR`, `uprim` is existential, not the primitive coordinate of the ring instance, and `W.jrc` is free interface data, not the index valuation of P^rc | RC/Wiring/GenuineEq35R.lean:92; RC/Skeleton/Steps.lean:94 | 4913, 3877–3892, 2411–2416 |
| 25 | §9.4 | the regularity clauses become Elliot's conclusion only under `hE` (a one-stage residue fibre at each 𝔭), which is ON THE SPOT and open for characteristic-zero coefficients | RC/Wiring/GenuineSwitchPKNonVacuity.lean:265; RC/CoefModules/Collapse.lean:38–45 | 4976–5197 |
| 26 | §8.5 (4.6) | the Ш and torsion orders, component numbers, pullbacks and periods are free numbers, so `hEdix`, `hA1`, `hcancel` hold by definition and the Edixhoven print is not exercised; `hmilne` takes dual torsion equal to torsion | RC/Wiring/CalibrationLeaf3.lean:105–182 | 4038–4046, 4091–4138 |
| 27 | §8.5 (4.6) | the moving prime need not be prime, `amov` is not a_r, and c_E is chosen per model | RC/Wiring/CalibrationLeaf3.lean:189–205 | 4066–4076 |
| 28 | §8.5 / base | `hprimId` uses `IsTExpansion`, which builds in the regularity of u_{prim,0} at t = 0, part of the lemma's conclusion | RC/Wiring/BaseZeroText.lean (field `hprimId`; see the base_zero table) | 4362–4368 |
| 29 | §8.5 (4.7) | `hprim` asks u_prim regular at every address; Lemma `ex:arith-common-coordinate` does not claim it (overlap with `prim_regular`) | RC/Wiring/CommonCoordinate9.lean:39 (see the common_coordinate table) | 4153 |
| 30 | §9.4 (5.1) | the size cap bounds the index `nOf`, which is weaker than the text's total-rank cap | RC/Wiring/GenuineEq35Pad.lean:864; RC/Wiring/GenuineEq35A.lean:55 | 4453–4460, 4936–4938 |
| 31 | §9.4 | the (4.6) conjunct of eq35 takes an existential t with t_p ≤ 2 (weaker than the exact t_p) and is conditional on `uprim ∈ Λ[1/2]` | RC/Wiring/GenuineEq35R.lean:95–100 | 3987–4141 |
| 32 | §9.5–9.6 | `BudgetInputsAt` uses abstract modules, not H^i(C_K); the two-place data are discarded by the deduction; the family-Selmer clause holds for any complex | RC/Wiring/ClearingFull.lean:80 (see the clearing_model table) | 5394–5430, 5456–5457, 5522–5543 |

The readers' per-field departure lists (calibration D1–D10, eq35/prim_regular, and the three-field file) appear in
full under "Second pass". The list above keeps those that change what a discharge must supply.

## For the plan

Rows for appendix-plan-1128.md, in its format, for the roadmap desk to fold in.


| plan location | current text (short) | change to |
|---|---|---|
| Summary, departure 6 | "The Lean docstring says the text's version fails at negative types of root number −1 (U)" | "… (V; manuscript error, tex 2360–2366 and 10131–10132: at negative total types of root number −1 there is no nonzero reference, hence no source or seed; the proof needs only types with a nonzero central value, which `PreparedType` ⊆ `HasReference` implement; .fleet/rcleaves-scan-1128-verdict.md)". Kind: "manuscript correction; Lean faithful to the repaired text" |
| Summary, departure 8 | "a faithful route exists" | "a faithful route exists but is not an equivalent swap: `AddressDensityLeaf` ⇏ `AddressDensityLeafGenuineEven` ((O1) the density models' `reading` pins `Rev`; (O2) `m₁` coprime to k; (O3) `GenuineEvenSource` needs `WaldspurgerNonvanishing`, `WaldspurgerCor2`, `RamseyAlgebraicModel`, none in `Prints`)" |
| E: decomposition, item 9 | "Pin N₀ := N₀ ℓ … or consume evenScalar32_of_kato_fixed. Cheap." | "Pin … : stronger at the same count (pinned ⇒ existential only; at N₀ = 0 families are constant), so a swap is forbidden by the fold rule; owner's call. `evenScalar32_of_kato_fixed` (Fixed.lean:28) and `evenScalar32_of_kato_ecurve` (EvenKato.lean:31) give bullet 2 from `KatoZetaLeaf`, `CMjInteger` (both outside `Prints`) and the open bundle `AppEFromKato`. Cheap as a statement; not a fold gain. V" |
| F: decomposition, item 2 | "check that `withParamIndices a` agrees with `withPreparedStagesSeparated …` (U)" | "(V by field reading, UNCHECKED: the two updates touch disjoint fields (`jgen`, `jrc` vs `S`, `hstar`, `prepared`, stages); install the separated support before `ParamInputs`, add the stages after `withParamIndices`; `hdisj` needs S0 ℓ ⊆ primes(2N), a GLUE fact with no Lean lemma found)" |
| G table, G.2 row | "faithful route … not wired" | add: "`auxFactorInputs_of_compatible_partition` gives seeds exactly at `HasReference` types (not at every total type); needs `BudgetRealization` (open) and three prints outside `Prints`" |
| G: decomposition, item 1 | "Rewire … (theorem exists). Removes FreshPrime, EvenFilter and EvenReading. Cheap." | "… Removes FreshPrime, EvenFilter, EvenReading and the free `Rev`; adds `Sold`, `S`, `C`, `hk`, `G : GenuineEvenSource`, m₁-primes ⊆ Sold, Sold ∤ k, three support inclusions, `C.Lstar = W.Lstar`. Stronger at the same count (converse blocked by (O1)–(O3)); add-only variant or owner's call. V (bridge); refuted as an equivalent swap" |
| G: decomposition, item 2 | "removing departure 6 if every total type is covered" | "does not cover every total type (only `HasReference` ones), and need not: departure 6 is a manuscript correction (see above)" |
| G: decomposition, item 3 | sketch with `(∀ d, partitionCertificate … d → W.Partitionable d)`; "check the withPartitionCertificate_eq composition (U)" | "replace that conjunct by `W.Partitionable = partitionCertificate W hS (symbolFamily P hS)`: `rc11Inputs_of_sourceFamily` and `evenUpper33b_of_sourceFamily` conclude for `withPartitionCertificate W …`, and `EvenUpperRC11Inputs` is antitone in `Partitionable`, so the forward inclusion alone does not pass to W (abstract check c04). Refuted as sketched; V with the equality" |
| G: decomposition, item 4 | "`theorem kSplitSeed_of_packetInputs : KSplitPacketInputs D G → KSplitSeed W D (RevGen S G.r)` … The old source at d_k should be G.2's `EvenSource` of k's type (U)" | "`KSplitPacketInputs D G` must bind `∃ (O : Subring ℂ) (B : ℕ)`; it then is a projection to `kSplitSeed_of_packets`. Usable only inside the G-1 genuine form. The old-source premise `hlow` follows from G.2's `EvenSource` of k's type only if \|k\| is a unit (a minimizer) of that source; the text supplies this by choosing k as a unit (tex 2598, 10260, 10312–10314); `CompanionLeaf` lacks it (new departure). Refuted as stated" |
| new row (G.4 / §7.6) | — | "`companion`: full route in the tree, `exists_companion` (CloudB3RC53/Companion/Leaf.lean:79) + `companionLeaf_of` (:116); the support conjunct is data. Caveat: the text's k is a unit of the separate even symbol (tex 2596–2599); `exists_companion`'s k is not, and `address` needs the unit condition at the same k. Cheap (route); medium (unit-k selection)" |

### New second-pass sections (append after "Appendix D"; full tables under "Second pass" above)

| step field (tex) | citation as printed | Lean at main | mark | tier | what a discharge would remove |
|---|---|---|---|---|---|
| calibration, (4.6) (3987–4141) | `\cite[proof of I.7.3, (7.3.1)]{milne}`; `\cite[Theorem~5.3 and Remark~5.4.1, pp.~299--300]{edixhoven}` | `CalibrationInputsH` RC/Wiring/CalibrationLeaf3.lean:346; model `CalibrationModelH` :102 | V | big (C7 Milne core); cheap for the free-witness clauses | effectively (4.6) itself; a faithful discharge needs genuine Ш/torsion/component/period invariants of 𝒜, ℬ and a Milne print row |
| eq35, (3.5) (2418–2446, 4909–5202) | Nekovář 6.3.3–6.3.4 (inside the switch); Milne I.7.3 and Edixhoven via (4.6) | `Eq35InputsGenuineABoundedR` RC/Wiring/GenuineEq35R.lean:91 | V | big | the retained models with the (5.1) cap, genuine two-term models, the outer switch data, (4.6) at every rough companion |
| prim_regular (4976–5197) | Nekovář 6.3.3–6.3.4 (5070) | `PrimRegularityInputsHPK` RC/Wiring/GenuineSwitchHPK.lean:237 | V | big | `u ∈ Λ[1/2]` plus `hE`, or the full switching construction on genuine Λ_𝔭 fibres |
| base_zero (4330–4376) | CST Thm 1.1 (cited at 2428; uncited at 4345) | `BaseZeroLeafInputsText` RC/Wiring/BaseZeroText.lean:174 | V | big | Heegner data (no construction in the tree), the two-term model at the base, the central comparison |
| common_coordinate, (4.7) (4142–4328) | none at the step; route prints `MilneADT_I_2_8`, Cai–Chen–Liu Thm 2.15, `SerreThm3` | `CommonCoordinateInputsNF` RC/Wiring/CommonCoordinate9.lean:39; conditional route `commonCoordinateInputsNF_of_genuineS` RC/Wiring/CommonCoordinate19Leaf.lean:113 | V | medium | u_prim regular in F, the `NaturalStep` models, ũ = η·u_rel |
| clearing_model, (5.9) (5208–5645) | `\cite[Proposition 7.8.8(ii)]{nekovar}` (3483, 4616); Nekovář 5.1.1–5.1.6, 6.3.4 | `ClearingInputsG3Q2` RC/Wiring/ClearingFull.lean:80 | V | big | the cancellation core and budget (5.7), the Galois comparisons, `OrigCoordLink3` |

## Manuscript check

Read closely by the lead reader:
- tex 2360–2366 (seeds for every possible total type): **error** (verdict file); proof survives with the restriction to types with a nonzero central value.
- tex 10131–10132 (sources and seeds for every total type): **error**, same as above.
- tex 10055–10150 (Prop. `ex:app-rough-companion`, (F.1)–(F.3)), apart from 10131–10132: OK.
- tex 2343–2401 (Prop. `ex:sec7-rough-companion`), apart from 2360–2366: OK.
- tex 2015–2051 (Definition `ex:sec7-typed-graph`): OK.
- tex 2066–2085 (Definition `ex:sec7-symbol`): OK.
- tex 2176–2185 (unit seeds, partitionable lists): OK.
- tex 1968–1979 (nonvanishing in a signed unit filter; even/odd filters): OK.
- tex 1761–1766 (E_ℓ invariants c₄ = 208ℓ², Δ = 2304ℓ⁶): OK (recomputed).
- tex 8577–8590 (twist root number w(E^{h_*}) = w(E)χ_{h_*}(−N)): OK.
- tex 8130–8146 ((E.11)): OK as used here.
- tex 2586–2630 (fixing the final companion; k is a unit of an even symbol): OK; the unit condition is missing in the Lean (departure 23).
- tex 10258–10322 (Prop. `ex:app-nonempty-seeds`, transport, old unit condition at d_k): OK.

Read closely by the second-pass readers (details under "Second pass"):
- tex 3894–4141 ((4.6)): OK. Gap filled: "the Weil restriction has connected special fibre" (4128–4130) needs BLR 7.6/6, not cited. Unverified: Milne I.7.3, Edixhoven 5.3/5.4.1.
- tex 4909–5202 ((3.5), regularity): OK. Gap filled: (5.5) → (3.5) at 5199–5201 needs v_𝒪 to be the Gauss valuation on Λ[1/2] (in the tree: `valuationOfO_genuine`, RC/Rings/OValuation.lean:241). The constant a at 4963 is defined at 3866.
- tex 4142–4328 ((4.7)): OK; identities at 4179–4182, 4209–4211, 4310–4313 checked numerically by the reader.
- tex 4330–4376 (base zero): OK; uncited conductor-one height formula at 4345 (cited at 2428 as CST Thm 1.1).
- tex 5208–5645 (clearing): OK. Gap filled: H⁰(D_c) = 0 used without statement at 5351–5372. Citation remark: "Proposition 7.8.8(ii)" (3483, 4616) vs the bibitem's "Theorems … 7.8.8" (11126): unverified.

## Known issues

- **No `RC/` type-check.** The worktree has no `RC/` oleans and `lake build` is forbidden. Borrowing another lane's
  oleans through an appended `LEAN_PATH` fails: Lean resolves the package root in the first search-path entry
  (log, c01). Every implication against an `RC/` declaration is UNCHECKED. The only check that passed (c04) is an
  abstract restatement of the G-3 shape. A follow-up with a built `RC/` closure should type-check, in order: the
  G-1 bridge, the G-3 composition with the equality conjunct, ∃-introduction for E-9, and
  `exists_companion` → `companionLeaf_of`.
- The second-pass tables were drafted by three model readers and spot-checked by the lead reader by grep, not
  re-derived. Their hand and numerical checks of manuscript identities are their own and were not repeated.
- No print was opened. Every theorem number and page is as the manuscript cites it, UNVERIFIED.
- The verdict on tex 2360–2366 and 10131–10132 rests on the twist root-number formula the manuscript itself states
  (8586–8588) and on v₃(N(E_ℓ)) = 1, computed by hand from tex 1763–1765. No Lean check was run.
- `S0 ℓ ⊆ primes(2N)` (used for F-2's `hdisj`) is a GLUE fact with no Lean lemma found.
- The rc-steps.tsv rows for `CalibrationInputsP` point at the CalPoint namesake (finding 4 of the main result).
