# rcleaves-scan-1128 results log

Base: main 4cf2d1088910d977abc50cd341cc07b794ec1336. Branch: the scan's own work branch (rcleaves-scan-1128), landed with the type checks in 639e40a6b55e.

## Inputs

| file | md5 expected | md5 found |
|---|---|---|
| appendix-plan-1128.md | ae6bd8ead44869af9ae65fd91a5c9bc2 | ae6bd8ead44869af9ae65fd91a5c9bc2 (match) |
| keys.md | 21fabf6aa11646eba97a75d72da1af47 | 21fabf6aa11646eba97a75d72da1af47 (match) |
| rc-steps.tsv | 2716cb44c70a51300256852aaa4a6132 | 2716cb44c70a51300256852aaa4a6132 (match) |

rc-steps.tsv rows per field: calibration 156, eq35 26, address 24, base_zero 16, prim_regular 10,
aux_factor 6, clearing_model 6, even_upper 5, stage_support 5, common_coordinate 2, companion 2.

## Build state (blocks most type-checks)

- The worktree's `.lake/build` holds oleans for 10625 of 13892 ZInQKernel modules. The import closure of
  `RC.Wiring.Leaves` has 2505 local modules, 637 without an olean. No `RC/` module has an olean at
  all (`.lake/build/lib/lean/ZInQKernel/Contrib/OneProof/RC` does not exist).
- The brief forbids `lake build` and running Lean on repository files, so a scratch file that imports an
  `RC/` module fails with a missing-olean error. Per target (closure size; missing oleans):
  EvenReading.DensityLeaf 1870/145, AddressGenuine.DensityLeaf 1818/101, AuxInputs.Assembly 1961/179,
  EvenUpperCubes.Application 1985/201, AppE32Fixed.Fixed 1632/108, GlueSweep.EvenKato 1666/76,
  KsplitHpacket.Packet 1983/199, Wiring.StageData 1945/165, Wiring.CompanionLeaf 1330/17,
  Wiring.GenuineEq35R 1419/106, Wiring.CalibrationLeaf3 1381/62, Wiring.CommonCoordinate9 2111/350,
  Wiring.GenuineSwitchHPK 1412/99, Wiring.ClearingFull 1434/120, Wiring.BaseZeroText 1415/98,
  Wiring.AuxFactor3 1598/80, Wiring.EvenUpper3 1602/84.
- Consequence: a check is run only where a scratch file can import modules that do have oleans and
  restate the rest; everything else is marked UNCHECKED (reason: olean closure not built).

## Lean checks

All checks: `LEAN_NUM_THREADS=4 systemd-run --user --scope -q -p CPUQuota=1600% -p MemoryMax=60G nice lake env lean FILE`
from the worktree root, FILE under the scratch directory outside the repository (written below as `scratch-dir/`).
Host load and memory read with `uptime` and `free -g` before each run (all runs: load < 13, ≥ 150 GB available).

### c01_stage.lean: FAILED (missing olean)

```
import ZInQKernel.Contrib.OneProof.RC.Wiring.StageData
import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
open ZInQ.Manuscript.RC.Wiring
#check @stageSupport_withPreparedStagesSeparated
#check @withPreparedStagesSeparated
#check @StageSupport
#print axioms stageSupport_withPreparedStagesSeparated
#check @ZInQ.Manuscript.RC.Even.EvenScalar32
#check @ZInQ.Manuscript.RC.Even.evenScalar32_of_appE
#check @ZInQ.Manuscript.RC.Even.BinaryFamily
```

Run with `LEAN_PATH` set to another lane's build directory appended (a read-only attempt to borrow its
`RC/` oleans). Output:

```
scratch-dir/c01_stage.lean:1:0: error: object file '<worktree>/.lake/build/lib/lean/ZInQKernel/Contrib/OneProof/RC/Wiring/StageData.olean' of module ZInQKernel.Contrib.OneProof.RC.Wiring.StageData does not exist
```

Lean resolves the package root `ZInQKernel` in the first search-path entry, so an appended entry
cannot supply its missing modules. No other route was tried: the worktree's own `RC/` oleans do not
exist, and `lake build` is forbidden. **Every check against an `RC/` declaration is therefore
UNCHECKED in this report.**

### c02_g3_abstract.lean: FAILED (import)

The same content as c04 with `import Mathlib.Logic.Basic`. Output:
```
scratch-dir/c02_g3_abstract.lean:1:0: error: object file '<worktree>/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Logic/Basic.olean' of module Mathlib.Logic.Basic does not exist
```

### c03_g3_abstract_core.lean: FAILED (notation)

c02 without the import, still with `ℕ`/`ℤ` (Mathlib notation). Output began:
```
scratch-dir/c03_g3_abstract_core.lean:4:10: error: Constructor field `rest` of `WD.mk` contains universe level metavariables at the expression
  {ℕ : Sort ?u.8} → ℕ
in its type
  {ℕ : Sort ?u.8} → ℕ
```

### c04_g3_abstract_core.lean: PASSED (exit 0, no messages)

An abstract restatement of the G-3 composition (core Lean only):
```
/-! Abstract restatement of the G-3 composition: `EvenUpperRC11Inputs` reads `W.Partitionable`
only in the hypothesis of its cube clause (RC/Wiring/EvenUpper3.lean:50), so it is antitone in
that predicate; `withPartitionCertificate` replaces only that field (RC/AuxInputs/Assembly.lean:138). -/
structure WD where
  part : Int → Prop
  rest : Nat
def Cube (Q : Int → Prop) (W : WD) : Prop := ∀ d, W.part d → Q d
def withCert (W : WD) (c : Int → Prop) : WD := { W with part := c }
-- equality of predicates suffices (the route of `withPartitionCertificate_eq`)
example (Q : Int → Prop) (W : WD) (c : Int → Prop) (h : W.part = c)
    (hc : Cube Q (withCert W c)) : Cube Q W := by
  intro d hd; exact hc d (h ▸ hd)
-- the reverse inclusion alone suffices too
example (Q : Int → Prop) (W : WD) (c : Int → Prop) (h : ∀ d, W.part d → c d)
    (hc : Cube Q (withCert W c)) : Cube Q W := fun d hd => hc d (h d hd)
-- the forward inclusion of the sketch (`partitionCertificate → W.Partitionable`) does not suffice
example : ¬ ∀ (Q : Int → Prop) (W : WD) (c : Int → Prop), (∀ d, c d → W.part d) →
    Cube Q (withCert W c) → Cube Q W := by
  intro h
  have := h (fun _ => False) ⟨fun _ => True, 0⟩ (fun _ => False) (fun _ h => h.elim)
    (fun _ h => h)
  exact this 0 trivial
```
It checks the abstract shape only, not the `RC/` definitions (whose fields were read in the source).

## Item 1: declarations read (source, at main)

| name | file:line | read |
|---|---|---|
| AddressDensityLeafGenuineEven | RC/EvenReading/DensityLeaf.lean:58 | yes |
| addressDensityLeaf_of_genuineEven | RC/EvenReading/DensityLeaf.lean:68 | yes |
| genuineEvenSource_for_labels | RC/EvenReading/DensityLeaf.lean:30 | yes |
| evenFilter_of_genuineEven | RC/EvenReading/DensityLeaf.lean:15 | yes |
| AddressDensityLeaf | RC/AddressGenuine/DensityLeaf.lean:97 | yes |
| EvenDensityModels / OddDensityModels | RC/AddressGenuine/DensityLeaf.lean:45 / :39 | yes |
| GaloisDensityModel (field `reading` :370) | RC/AddressGenuine/Chebotarev.lean:315 | yes |
| LabelData | RC/AddressGenuine/Assembly.lean:84 | yes |
| FreshPrime, OddFilter, PreparedFilter, EvenFilter, KSplitSeed, EvenReading | RC/AddressGenuine/Assembly.lean:215, 245, 252, 265, 275, 287 | yes |
| GenuineEvenSource, RevGen | RC/EvenReading/Source.lean:52, :65 | yes |
| genuineEvenSource_of_prints | RC/EvenReading/Source.lean:70 | yes |
| freshPrime_of_support, genuineEvenSource_of_companion, evenReading_of_genuineEven | RC/EvenReading/Leaf.lean:18, 57, 93 | yes |
| Prints (fields bcdt, kolyvagin, dd, cst) | ZInQKernel/Contrib/CloudB3RC53/Prints.lean:74 | yes |
| AuxFactorInputs, PreparedType | RC/Wiring/AuxFactor3.lean:89, :64 | yes |
| auxFactorInputs_of_compatible_partition | RC/AuxInputs/Assembly.lean:161 | yes |
| auxFactorInputs_of_realizations, withPartitionCertificate(_eq), partitionCertificate, symbolFamily(_seed), sourceFamily_of_prints, SourceFamily, EvenSource.BudgetRealization | RC/AuxInputs/Assembly.lean:149, 138/142, 132, 91/120, 81, 78, 45 | yes |
| HasReference, prepared_hasReference, EvenSource, evenSource_of_prints | RC/AuxInputs/Source.lean:20, 31, 50, 87 | yes |
| EvenUpperRC11Inputs, evenUpper33b_of_RC11Inputs | RC/Wiring/EvenUpper3.lean:45, :56 | yes |
| rc11Inputs_of_sourceFamily, units33a_of_sourceFamily, evenUpper33b_of_sourceFamily, SourceRules, sourceRules_of_realizations | RC/EvenUpperCubes/Application.lean:253, 180, 263, 136, 143 | yes |
| N₀, SourceConsequenceInputs, rc11Inputs_of_sourceConsequences | ZInQKernel/Contrib/RC53Assist/EvenUpper/Faithful.lean:43, 138, 261 | yes |
| appEOutputs_of_kato_fixed, evenScalar32_of_kato_fixed | RC/AppE32Fixed/Fixed.lean:16, :28 | yes |
| evenScalar32_of_kato_ecurve | RC/GlueSweep/EvenKato.lean:31 | yes |
| AppEFromKato, evenScalar32_of_kato | RC/Even/KatoBridge.lean:39, :52 | yes |
| EvenScalar32, AppEOutputs, evenScalar32_of_appE, BinaryFamily | RC/Even/EvenSource.lean:182, 518, 552, 147 | yes |
| MatchedPacket, kSplitSeed_of_packets | RC/KsplitHpacket/Packet.lean:94, :147 | yes |
| StageSupport, stageSupport_withPreparedStagesSeparated, withPreparedStagesSeparated | RC/Wiring/StageData.lean:94, 301, 296 | yes |
| withParamIndices (two copies) | RC/SelectorTotal/Assembly.lean:62; RC/CMScope/Selector.lean:62 | yes |
| withPreparedStages | RC/Stages/PreparedStages.lean:14 | yes |
| CompanionLeaf | RC/Wiring/CompanionLeaf.lean:25 | yes |
| exists_companion, companionLeaf_of | ZInQKernel/Contrib/CloudB3RC53/Companion/Leaf.lean:79, :116 | yes |
| RCLeaves.modularNewform, RCLeaves.hl, RCLeaves.twistSign | RC/Wiring/Leaves.lean:631, 639, 650 | yes |
| kinds.tsv | docs/one-proof/kinds.tsv (34 lines; no row for Kato, Waldspurger, Ramsey, Serre, CMjInteger) | yes |

## Item 1 outcomes (summary; detail in the report)

- G-1: bridge read (genuine ⇒ current, given companion). Converse blocked: (O1) `GaloisDensityModel.reading` pins
  the reading; (O2) m₁ coprime to k not available; (O3) `GenuineEvenSource` needs three prints outside `Prints`.
  Mark: refuted as an equivalent swap.
- G-2: route exists; seeds exactly at `HasReference` types; departure 6 not removed. Stronger.
- G-3: sketch composition refuted (needs the reverse inclusion or equality of `Partitionable`); fixed with an
  equality conjunct. Abstract shape checked (c04).
- E-9: pinning stronger (∃-intro only); `evenScalar32_of_kato_fixed`/`_ecurve` conditional on `AppEFromKato` plus
  print-new `KatoZetaLeaf`, `CMjInteger`.
- G-4: sketch typechecks only with ∃ O B inside; usable only after G-1; `hlow` needs |k| to be a minimizer of
  the G.2 source of k's type (refuted as stated).
- F-2: discharge by data construction; `withParamIndices` and `withPreparedStagesSeparated` touch disjoint fields.
- companion: full route in the tree (`exists_companion`, `companionLeaf_of`), support conjunct is data.
- Departure 6: verdict file written (.fleet/rcleaves-scan-1128-verdict.md): the sentence is false at root-number −1
  negative types; repaired by the restriction the Lean already makes.
- Computation for the verdict (by hand, from tex 1763–1765): for y² = x³ + 2ℓx² − 3ℓ²x, b₂ = 8ℓ, b₄ = −6ℓ²,
  b₆ = 0, b₈ = −9ℓ⁴; c₄ = b₂² − 24b₄ = 208ℓ²; Δ = −b₂²b₈ − 8b₄³ = 576ℓ⁶ + 1728ℓ⁶ = 2304ℓ⁶. 3 ∤ c₄, 3 | Δ:
  multiplicative at 3, v₃(N) = 1.

## Item 2: second pass

Three model readers drafted the tables (calibration; eq35 + prim_regular; common_coordinate + clearing_model +
base_zero) under one brief: read-only, no Lean, file:line verified with grep. Their drafts were kept outside the
repository and appended to the report under "Second pass".

### Item 2 spot-checks (grep -n at main)

- RC/Wiring/CalPointBlockZ.lean:398 `def CalibrationInputsP`; RC/Wiring/CalibrationPrints.lean:405 `def CalibrationInputsP` (two namesakes): match.
- RC/Wiring/CalibrationLeaf3Witness.lean:222 `nonempty_calibrationModelH_of_milne`: match.
- RC/Height/Discharge.lean:67 `regulator_inputs_sumDiff`; RC/Wiring/KmIdentPinned.lean:184 `leafHK`: match.
- RC/Wiring/GenuineSwitchHPK.lean:208, :222; RC/Wiring/GenuineSwitchPKNonVacuity.lean:265; RC/Wiring/Uniform.lean:751; RC/Rings/OValuation.lean:241: match.
- RC/CoefModules/Collapse.lean: the docstring (lines 20–45) limits `collapse_refuted_actual` to 2-power-torsion coefficients; the reader's summary was corrected in the report accordingly.
- RC/Wiring/CommonCoordinate19Leaf.lean:113 `commonCoordinateInputsNF_of_genuineS`; RC/Wiring/CommonCoordinate6Exact.lean:68 `goodAt_of_support`; RC/Wiring/CommonCoordinate9.lean:32 `frobeniusTrace_proved`: match.
- tex 11126 (bibitem nekovar): "Proposition 5.2.4, Theorems 6.3.4 and 7.8.8, and Sections 5.7 and 6.4" (the text cites "Proposition 7.8.8(ii)" at 3483 and 4616).
