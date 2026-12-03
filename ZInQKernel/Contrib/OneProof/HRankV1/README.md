# HRankV1: a point of infinite order on `E_l` from analytic rank one

For `l > 0` squarefree with `l ≡ 11 (mod 12)`, let `E_l : y² = x(x − l)(x + 3l)` be
`ZInQ.Manuscript.curve (l : ℚ)`. This directory proves that analytic rank one of `E_l` gives a
point of infinite order on `E_l(ℚ)` (`HRankV1Target`), from eight printed rows stated in
`HRankTwist/` and the row `CarayolRefold.CarayolThmAFrob`. The route goes through modularity: a
newform `g` attached to `E_l` by Theorem A of Breuil–Conrad–Diamond–Taylor; a comparison of the
`ℓ`-adic representation of `E_l` with Carayol's representation of `g`, which gives
`a_p(g) = a_p(E_l)` at every prime `p` and shows that `p` divides the level of `g` exactly when
`E_l` has bad reduction at `p`; agreement of all coefficients; and Gross–Zagier's Theorem (7.3).
The subdirectory `RouteC/` proves the same target with the newform of level 24 in place of
Theorem A and, in route C+, from `ES24`, R1 and the Atkin–Li row (section "Route C" below).

At 72e9b78a8, `ZInQKernel/OneProof/Main.lean` imports the generation
`ZInQKernel/OneProof/H/TailZ119.lean`, and `ZInQ.OneProof.frozenTarget` takes the bundles
`r : HDec.HSyn.OpenResearchLeaves90`, `t : HDec.HSyn.OpenTextbookLeaves18` and
`l : HDec.HSyn.OpenAddedLeaves31`, Theorem 5.3
(`hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`), Cassels's Theorem 1.1 of 1962
(`hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`),
`es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24`,
`gzThm73NonTorsionAtLevel : ZInQ.Manuscript.PoleS12.HRankTwist.GZThm73NonTorsionAtLevel` (R1) and
`atkinLiTwistNewform : ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform`. It obtains
`ZInQ.SixContactMin` from `HDec.HSyn.sixContactMin_of_open112 r t l` and pole completeness from
route C+'s `poleCompleteness_of_rows_casselsIV_cplus` (`RouteC/FoldCplus.lean`), applied to
`es24`, `gzThm73NonTorsionAtLevel`, `atkinLiTwistNewform`, `hRC` and `hCT`. The directory's main
route (`hRankV1Target_of_rows` and the skeleton `hRankV1Target_of_interfaces`) is therefore not on
the route of `frozenTarget` at 72e9b78a8: route C (0674ca289) replaced it by the copies in
`RouteC/Fold.lean`, and route C+ (0d68861f8) replaced route C. From the top level of the
directory, route C+ reads only `HRankV1Target`, `CurveLFacts` and `coeffN` (`Interfaces.lean`;
`coeffN` through the statements of `ES24`, `RouteC.AtkinLiTwistNewform` and
`RouteC.AllNNewformOfCurves`), `curve_facts` (`Curve.lean`) and `value_deriv_of_analyticRankOne`
(`Skeleton.lean`).

Before route C, the main route served the pole-completeness input of `frozenTarget`. At
ef9db7fa5, `Main.lean` obtained pole completeness from `HRankV1.poleCompleteness_of_rows_casselsIV`
(`Contrib/OneProof/CasselsIV/RowsFold.lean`), which applies `hRankV1Target_of_rows` and
`ZInQ.Manuscript.PoleRC.poleRCPointHyp_of_hRankV1Target`. `frozenTarget` passed it seven of the
eight printed rows as its own arguments, and R6S′ as
`ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2 tate1974Thm2`
(`Contrib/OneProof/SerreTate/TraceOfTate.lean`, which proves R6S′ from R6a). It also passed the
field `carayolThmAFrob` of the bundle `r : HDec.HSyn.OpenResearchLeaves89` (defined in
`ZInQKernel/OneProof/H/TailZ118.lean`, the generation `Main.lean` imported at ef9db7fa5), Theorem
5.3 (`hRC`) and Cassels's Theorem 1.1 of 1962
(`hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`). The docstring of `Main.lean`
records that the eight rows replaced the root argument `hRank`, Silverman's rank-one forward
implication (8fa746089). Commit 0674ca289 replaced `bcdtThmAPrinted` by `es24` through
`RouteC/Fold.lean`, and commit 0d68861f8 replaced `ddtProp212a`, `serre1972Sec56a`, `ddtThm31ae`,
`alThm3` and `tate1974Thm2` by `atkinLiTwistNewform` through `RouteC/FoldCplus.lean`. The
directory's declarations are in the namespace `ZInQ.Manuscript.PoleS12.HRankV1`, with some of
route C's in `ZInQ.Manuscript.PoleS12.HRankV1.RouteC`.

At 72e9b78a8 these modules outside the directory import it:

* `ZInQKernel/OneProof/Main.lean`: `Assembly`, `RouteC.Fold` and `RouteC.FoldCplus`;
* `ZInQKernel/Contrib/OneProof/CasselsIV/RowsFold.lean`: `Assembly`;
* `ZInQKernel/Contrib/AllContrib.lean`: the fifteen modules of the top level (no module of
  `RouteC/`);
* `ZInQKernel/Contrib/OneProof/BirchManin/Curve.lean` and
  `ZInQKernel/Contrib/OneProof/Ms7Mx/BCNB/Carrier.lean`: `RouteC.CurveOdd`;
* `ZInQKernel/Contrib/OneProof/Ms7Mx/BCNB/TwistMod.lean`: `RouteC.CuspTwist` and `RouteC.Twists`;
* `ZInQKernel/Contrib/OneProof/Ms7Mx/R3/Faltings/LocalFactor.lean`: `Frobenius`;
* in `ZInQKernel/Contrib/OneProof/RC/Even/`: `AppEKato124Two.lean` (`Interfaces`),
  `EllCarayolAbstract.lean` (`CompletionEmbedding`, `LocalMult`), `EllCurveFactsMod6.lean`
  (`Curve`), `EllLocalMultNonsplit.lean` (`LocalMult`), `EllNewformOfBCDT.lean` (`Interfaces`,
  `LFunctionEuler`), `EllNewformProviderV219.lean` (`RouteC.Twists`, `Interfaces`),
  `EllStrongNewform.lean` (`Skeleton`, `Curve`, `LFunctionEuler`, `LocAlg`, `LocalInertia`,
  `Frobenius`, `TateRep`, `TraceConj`, `Coef`, `LocalMult`) and `EllTwistNewform.lean` (`Curve`).

## Main results

* `hRankV1Target_of_rows` (`Assembly.lean`): `HRankV1Target` from nine rows. Eight are printed
  rows in `ZInQ.Manuscript.PoleS12.HRankTwist`: `BCDT.BCDTThmAPrinted` (BCDT),
  `GZThm73NonTorsionAtLevel` (R1), and `Local.DDTProp212a` (R2), `Local.Serre1972Sec56a` (R3),
  `Local.DDTThm31ae` (R4), `Local.ALThm3` (R5), `Local.Serre1972Sec41Rem2` (R6S′) and
  `Local.TateThm2` (R6a). The ninth is `CarayolRefold.CarayolThmAFrob`. The theorem is the
  skeleton with every package statement replaced by its proof.
* `poleCompleteness_of_rows` (`Assembly.lean`): `ZInQ.Manuscript.PoleCompleteness` from the same
  nine rows, `hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine` and
  `hCT : ZInQ.Manuscript.PoleS12.CasselsTatePairingCurves`, through
  `ZInQ.Manuscript.PoleRC.poleRCPointHyp_of_hRankV1Target` and
  `ZInQ.Manuscript.PoleS12.SilvermanRank.poleCompleteness_of_pointHyp`.
* `hRankV1Target_of_interfaces` (`Skeleton.lean`): `HRankV1Target` from R1 to R6a, the two
  abstractions `NewformOfBCDT` and `CarayolAbstract`, and the package Props of `Interfaces.lean`
  (`CurveLFacts`, `G1LocalGood`, `TateRepExists`, `FrobeniusExists`, `LocalFrobeniusExists`,
  `LocalInertiaMaps`, `SerreToTate`, `GoodTraceOfSerre`, `TraceConjOfIrreducible`,
  `CondConjInvariant`, `UnramifiedCondZero`, `LocalTrivialCondZero`, `CyclotomicLocal`,
  `FiniteUnipotentTrivial`, `LocalMult`, `CoefOfPrimeAgreement`). At each prime `p` it compares
  three representations over `K' = ℚ_ℓ(ιL(α_n))` for an auxiliary prime `ℓ ≠ p`: Carayol's
  `ρ_C`, the Tate module `ρ_E` and R4's `ρ_4`. It treats `p ∤ 6l` (good reduction), `p = 3`
  (split multiplicative) and `p = 2` or `p ∣ l` (additive) separately. No determinant statement
  is used. `newformCoeffAlgebraic` proves `NewformCoeffAlgebraic` from Tau Ceti's
  `HeckeRing.GL2.Newform.isIntegral_qExpansion_coeff`.
* The package proofs, one per Prop of `Interfaces.lean`:
  * `curve_facts` (the statement text of `CurveLFacts`), `g1LocalGood_holds` (of `G1LocalGood`:
    for `E/ℚ` with integral coefficients `a₁, …, a₆` and good reduction at `p`,
    `a_p = p + 1 − #Ẽ_p(𝔽_p)` with `Ẽ_p` the reduction of that equation mod `p`) and
    `lFunctionEulerQ_holds` (of `LFunctionEulerQ`: for `E/ℚ` with a minimal equation over `ℤ_[q]`
    at every prime `q`, Mathlib's `E.LFunction` is multiplicative with the two-term recursion at
    prime powers), with no hypotheses beyond those inside the statements.
  * `tateRepExists_holds : TateRepExists`, `serreToTate_holds : SerreToTate` and
    `goodTraceOfSerre_holds : GoodTraceOfSerre`. The last two Props are implications:
    `SerreToTate` assumes `LocalInertiaMaps` and R3, and `GoodTraceOfSerre` assumes R6S′, R6a and
    `G1LocalGood`.
  * `frobeniusExists_holds : FrobeniusExists` and
    `localFrobeniusExists_holds : LocalFrobeniusExists`.
  * `localInertiaMaps_holds`, `unramifiedLocal_holds`, `localTrivialCondZero_holds`,
    `unramifiedCondZero_holds` and `condConjInvariant_holds`, for the Props of the same names.
  * `finiteUnipotentTrivial_holds : FiniteUnipotentTrivial` and
    `cyclotomicLocal_holds : CyclotomicLocal`.
  * `localMult_holds : LocalMult`; the Prop `LocalMult` assumes R2, `CyclotomicLocal`,
    `LocalFrobeniusExists` and `TateRepExists`.
  * `traceConjOfIrreducible_holds : TraceConjOfIrreducible`, with no hypothesis: Chebotarev
    (`ZInQ.Contrib.chebotarevExists_c10`) and Brauer–Nesbitt (`TSkolemKW.hsynBrauerNesbitt`) are
    proved in the tree.
  * `coefOfPrimeAgreement_holds : LFunctionEulerQ → CoefOfPrimeAgreement`; the Prop
    `CoefOfPrimeAgreement` assumes R5. `hRankV1Target_of_rows` supplies `lFunctionEulerQ_holds`.
  * `completionEmbedding_holds : CompletionEmbedding`.
  * `newformOfBCDT_holds : HRankTwist.BCDT.BCDTThmAPrinted → NewformOfBCDT`.
  * `carayolAbstract_holds : CarayolRefold.CarayolThmAFrob → CarayolAbstract`.

## Route C

`RouteC/` replaces the newform of Theorem A by quadratic twists of the newform of level 24 of
`E₁ = curve 1` (route C), and then the prime-by-prime comparison by a newform with the
coefficients of `E_l` at every `n > 0` (route C+). It states two rows as definitions: `ES24`
(`ES24.lean`; Ligozat, *Courbes modulaires de genre 1*, Thm 2.2.3: a newform of weight 2, level
24 and trivial character with the coefficients of `E₁` at every `n > 0`) and
`RouteC.AtkinLiTwistNewform` (`AtkinLiRow.lean`; Atkin–Li, Invent. Math. 48 (1978), Theorem 3.1,
Theorem 3.2 and Corollary 3.1: for a newform `f` of weight 2, level 24 and trivial character and
every odd squarefree `D` prime to 3, a newform of weight 2 and trivial character at some level
with `aₙ = χ_D(n) aₙ(f)` for every `n > 0`, `χ_D` being `RouteC.kronChar D`).

* `RouteC.exists_cuspForm_twist` (`CuspTwist.lean`): for nonzero `N` and `m`, a cusp form `g` of
  weight `k` and level `Γ₀(N)` and `ψ : ZMod m → ℂ` invariant under multiplication by squares of
  units, a cusp form of level `Γ₀(N m²)` with `aₙ = ψ(n) aₙ(g)` for every `n`.
* `Twists.lean`: `RouteC.curve_eq_qtwist` (`E_d` is the quadratic twist of `E₁` by `d`),
  `RouteC.LFunction_qtwist_ecurve_eq` (`a_n(E_ℓ^{(D)}) = (ℓD/n) a_n(E₁)` when `ℓD` is squarefree
  and odd), `RouteC.curve_one_LFunction_even` (`a_n(E₁) = 0` for even `n`) and
  `isModular_qtwist_ecurve` (from `ES24`, `E_ℓ^{(D)}` is modular in the sense of
  `ZInQ.Manuscript.PoleS12.IsModular` when `ℓD` is squarefree and odd).
* `isModular_curve_of_odd` (`CurveOdd.lean`): from `ES24`, `curve c` is modular for every odd
  nonzero integer `c`.
* `newformOfCurves_of_es24 : ES24 → NewformOfCurves` (`Bridge.lean`), through
  `isModular_qtwist_ecurve` and the Hecke bridge
  `ZInQ.Contrib.RC53Assist.NewformGlueG0.exists_newform_almost_all_prime_coeff`.
  `NewformOfCurves` (`ES24.lean`) is the form of `NewformOfBCDT` the skeleton reads at the curves
  `E_l`.
* Route C (`Fold.lean`): `hRankV1Target_of_interfaces_curves` is the skeleton with
  `NewformOfCurves` in place of `NewformOfBCDT`; `hRankV1Target_of_rows_es24` and
  `poleCompleteness_of_rows_casselsIV_es24` are `hRankV1Target_of_rows` and
  `poleCompleteness_of_rows_casselsIV` with `es24` in place of `bcdtThmAPrinted`. They still take
  R1 to R6a and `carayolThmAFrob` (and, for pole completeness, `hRC` and `hCT`).
* Route C+ (`FoldCplus.lean`): `allNNewformOfCurves_of_atkinLi :
  ES24 → RouteC.AtkinLiTwistNewform → RouteC.AllNNewformOfCurves` (Atkin–Li at `D = l`, with
  `RouteC.LFunction_qtwist_ecurve_eq` and `RouteC.curve_one_LFunction_even`; its statement is the
  body of `RouteC.AtkinLiBridgeGoal`); `hRankV1Target_of_allN` (`HRankV1Target` from R1,
  `RouteC.AllNNewformOfCurves` and `CurveLFacts`: Gross–Zagier applied directly to the all-`n`
  newform); `hRankV1Target_of_rows_cplus` (`HRankV1Target` from `es24`, R1 and
  `atkinLiTwistNewform`); and `poleCompleteness_of_rows_casselsIV_cplus`
  (`ZInQ.Manuscript.PoleCompleteness` from `es24`, R1, `atkinLiTwistNewform`, `hRC` and
  `hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`, through
  `poleCompleteness_of_allN_casselsIV`, `ZInQ.Manuscript.PoleRC.poleRCPointHyp_of_hRankV1Target`
  and `ZInQ.Manuscript.PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_casselsIV`). Route C+
  uses none of the local rows R2 to R6a, the trace dictionary, `CarayolAbstract` or
  `carayolThmAFrob`.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Interfaces.lean` | `HRankTwist.LocalPrints`, `Hypotheses.PoleManuscript` | `curveL`, `HRankV1Target`, every package Prop, `IsTateRep`, `IsCarayolRep`, `Kprime`, `localCond`; nothing proved |
| `Skeleton.lean` | `Interfaces`, Tau Ceti `Newforms.NumberField` | `hRankV1Target_of_interfaces`, `conj_tate`, `conj_r4`, `newformCoeffAlgebraic`, examples at `l = 11` |
| `Curve.lean` | `Hypotheses.PoleManuscript` | the arithmetic of `E_l` (items (a) to (m)), `curve_facts`, `curve_eleven`, `g1LocalGood_holds` |
| `LFunctionEuler.lean` | `Curve` | `lFunctionEulerQ_holds`; minimality and good reduction transported between `ℤ_[p]` and Mathlib's completion |
| `TateRep.lean` | `Interfaces` | package L3: `tateRepExists_holds`, `serreToTate_holds`, `goodTraceOfSerre_holds`, `exists_isTateRep_y_sq_eq_x_cube_sub_x` |
| `Frobenius.lean` | `Interfaces` | package L2b: `localFrobeniusExists_holds`, `frobeniusExists_holds` |
| `LocalInertia.lean` | `Interfaces` | package L2a: `localInertiaMaps_holds`, `unramifiedLocal_holds`, `localTrivialCondZero_holds`, `unramifiedCondZero_holds`, `condConjInvariant_holds` |
| `LocAlg.lean` | `Interfaces` | package L1: `finiteUnipotentTrivial_holds`, `cyclotomicLocal_holds` |
| `LocalMult.lean` | `Interfaces` | package L7: `localMult_holds`, `LocalMult.localCond_map_eq`, `LocalMult.clauseB_hyps_inhabited` |
| `TraceConj.lean` | `Interfaces`, `Chebotarev.Exists`, `HDecomp.Textbook.BrauerNesbitt`, `HDecomp.C10.C10` | package P-BN: `traceConjOfIrreducible_holds` |
| `Coef.lean` | `Interfaces` | package P-Coef: `coefOfPrimeAgreement_holds`, `Coef.rec_inhabited` |
| `CompletionEmbedding.lean` | `Interfaces` | package L6: `L6.embPlace`, `L6.emb`, `L6.range_emb`, `completionEmbedding_holds`, `completionEmbedding_rat_two` |
| `NewformOfBCDT.lean` | `Interfaces`, `HRankTwist.BCDTPrint`, `RC53Assist.BCDTPrint.Descent` | `bcdtThmAPrinted_original`, `newformOfBCDT_of_printed`, `newformOfBCDT_holds` |
| `CarayolAbstract.lean` | `CompletionEmbedding`, `LocalMult`, `CarayolRefold`, Tau Ceti `Newforms.NumberField` | `carayolAbstract_holds`, `CarayolAsm.isIntegral_of_eq_coeffN` |
| `Assembly.lean` | `Skeleton`, `NewformOfBCDT`, `CarayolAbstract`, `Curve`, `LFunctionEuler`, `LocAlg`, `LocalInertia`, `Frobenius`, `TateRep`, `TraceConj`, `Coef`, `LocalMult`, `SilvermanPointHyp` | `hRankV1Target_of_rows`, `poleCompleteness_of_rows` |
| `RouteC/ES24.lean` | `Interfaces`, `Curve` | the row `ES24` (a definition), `NewformOfCurves`, `newformOfCurves_of_newformOfBCDT` |
| `RouteC/CuspTwist.lean` | Tau Ceti `ModularForms.Degeneracy`, `ModularForms.TrivialNebentypus` | namespace `RouteC`: `transGL`, `transForm`, `twistForm`, `qExpansion_twistForm_coeff`, `twistForm_slash_Gamma0`, `exists_cuspForm_twist` |
| `RouteC/Twists.lean` | `RouteC.ES24`, `RouteC.CuspTwist`, `RC.Even.AppETwistCoeff`, `PoleS12.Leaves` | `RouteC.curve_eq_qtwist`, `RouteC.qtwist_ecurve_eq`, `RouteC.LFunction_qtwist_ecurve_eq`, `RouteC.curve_one_LFunction_even`, `RouteC.twistChar`, `isModular_qtwist_ecurve` |
| `RouteC/Bridge.lean` | `RouteC.Twists`, `RC53Assist.NewformGlueG0.HeckeBridge` | `newformOfCurves_of_es24` |
| `RouteC/CurveOdd.lean` | `RouteC.Twists`, `RC.Height.ModelInvariance` | `RouteC.isModular_of_LFunction_eq`, `RouteC.curve_Δ`, `RouteC.LFunction_curve_mul_sq`, `isModular_curve_of_odd` |
| `RouteC/Fold.lean` | `RouteC.Bridge`, `CasselsIV.RowsFold` | route C: `hRankV1Target_of_interfaces_curves`, `hRankV1Target_of_rows_es24`, `poleCompleteness_of_rows_casselsIV_es24` |
| `RouteC/AtkinLiRow.lean` | `RouteC.ES24` | `RouteC.kronTwo`, `RouteC.kronChar`, the row `RouteC.AtkinLiTwistNewform` (a definition), `RouteC.AllNNewformOfCurves`, `RouteC.AtkinLiBridgeGoal`; nothing proved |
| `RouteC/FoldCplus.lean` | `RouteC.AtkinLiRow`, `RouteC.Twists`, `CasselsIV.RowsFold` | route C+: `hRankV1Target_of_allN`, `hRankV1Target_of_rows_allN`, `poleCompleteness_of_allN_casselsIV`, `allNNewformOfCurves_of_atkinLi`, `hRankV1Target_of_rows_cplus`, `poleCompleteness_of_rows_casselsIV_cplus` |

The directory's sources contain no `sorry` and declare no `axiom`. Its only `#print axioms`
command is the one at the end of `RouteC/AtkinLiRow.lean`, for the statement
`RouteC.AtkinLiBridgeGoal`; `Main.lean` ends with `#print axioms ZInQ.OneProof.frozenTarget`.
Several declarations check that hypotheses can be met: the examples at `l = 11` in
`Skeleton.lean`, `curve_eleven`, `completionEmbedding_rat_two`,
`exists_isTateRep_y_sq_eq_x_cube_sub_x`, `LocAlg.finiteUnipotentTrivial_hyps_inhabited` and
`Coef.rec_inhabited` (for the binders of the generic lemmas of `Coef.lean`) take no hypotheses;
`LocalMult.clauseB_hyps_inhabited` shows that the hypotheses of clause (B) of `LocalMult` hold at
concrete data, assuming R2 and `TateRepExists` and given an elliptic `E` with split multiplicative
reduction at `p`.

## What the results assume

**The nine rows.** `hRankV1Target_of_rows` takes the eight printed rows and `carayolThmAFrob` as
hypotheses and proves nothing about them. BCDT is defined in `HRankTwist/BCDTPrint.lean`, R1 in
`HRankTwist/Prints.lean`, R2 to R6a in `HRankTwist/LocalPrints.lean` and `CarayolThmAFrob` in
`CarayolRefoldStatement.lean` (imported by `CarayolRefold.lean`). At ef9db7fa5 eight of the nine
were hypotheses of `frozenTarget` (seven printed rows as arguments, `carayolThmAFrob` as a field
of `r`); the remaining one, R6S′, is proved from R6a by
`ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2` (ed275e0e6). At 72e9b78a8 R1 is the
only one of the nine that is an argument of `frozenTarget`; `carayolThmAFrob` is still a field of
`r : HDec.HSyn.OpenResearchLeaves90`, which `frozenTarget` passes only to
`HDec.HSyn.sixContactMin_of_open112`, and `docs/one-proof/OPEN.md` lists both.
The field `carayolThmAFrob` was added by `ZInQKernel/OneProof/H/TailZ83.lean` (in place of
`carayolThmAIrr`), and no generation from `TailZ84` to `TailZ119` removes it.
The readings of the eight printed rows against their sources are recorded in
`docs/research/hrank-twist-readings-1129.md` (sections 3 to 10), and those of `carayolThmAFrob`
against Darmon–Diamond–Taylor's Theorem 3.1 in `docs/research/y3-adversarial-readings.md`
(section 14). `poleCompleteness_of_rows` also takes `hRC` and
`hCT : ZInQ.Manuscript.PoleS12.CasselsTatePairingCurves`. `CasselsIV/RowsFold.lean` restates it
with `hCT` replaced by `ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`
(`poleCompleteness_of_rows_casselsIV`); `frozenTarget` used that form at ef9db7fa5
(`CasselsIV/README.md`), and at 72e9b78a8 it uses `poleCompleteness_of_rows_casselsIV_cplus`,
which takes `hCT` in the same form.

**Route C's rows.** Route C and route C+ take `ES24` (`RouteC/ES24.lean`) and, for route C+,
`RouteC.AtkinLiTwistNewform` (`RouteC/AtkinLiRow.lean`) as hypotheses and prove nothing about
them; at 72e9b78a8 both are arguments of `frozenTarget` (`es24`, `atkinLiTwistNewform`), and
`docs/one-proof/OPEN.md` lists them. The docstring of `ES24.lean` reads Ligozat's
`L(X₀(24), s) = D(f₂₄, s)` at `E₁ = curve 1 = [0, 2, 0, -3, 0]` (Cremona's 24A1 after
`x ↦ x + 1`), with `X₀(24)` identified with `E₁` as a textbook dictionary (Fricke). The Atkin–Li
row gives the twisted newform at an unspecified level; `allNNewformOfCurves_of_atkinLi` reads it
only at `D = l`.

**Readings inside the directory.**
1. `IsCarayolRep` omits the determinant clause of `carayolThmAFrob`; nothing downstream reads it.
   `CarayolAbstract` reads the row's irreducibility over the completion `K_{f,λ}` as
   irreducibility over `K' = Kprime ⊥ ιL α`, which `carayolAbstract_holds` identifies with the
   image of `K_{f,λ}` under the embedding `L6.emb` of `CompletionEmbedding.lean`.
2. `localCond` is R2's conductor `codim ρ^{I_p} + ∫₀^∞ codim ρ^{I_p^u} du`, written with
   LadicCond's `codimInv`, `inertiaSet` and `upperAbs`. `LocalInertia.upperAbs_subset_inertiaSet`
   gives `upperAbs p u ⊆ inertiaSet` for `u > 0`, and `localInertiaMaps_holds` maps `inertiaSet`
   into Mathlib's inertia subgroup of a place of `ℚ̄` above `p`.
3. `newformOfBCDT_holds` starts from the restatement `HRankTwist.BCDT.BCDTThmAPrinted`, which
   `bcdtThmAPrinted_original` turns into the original
   `ZInQ.Contrib.RC53Assist.BCDTPrint.BCDTThmAPrinted` by unfolding (the four definitions have
   the same bodies).
4. `a_n(E)` is Mathlib's `WeierstrassCurve.LFunction`, read from a minimal model over the
   completion of `ℚ`; `Curve.lean` and `LFunctionEuler.lean` connect it to models over `ℤ_[p]`
   and to the point count of the reduction.

Some hypotheses inside the Props are not needed by their proofs: `p ≠ ℓ` in
`UnramifiedCondZero`, and the unramifiedness clauses in `TraceConjOfIrreducible`.
`CompletionEmbedding` and `UnramifiedLocal` are proved but are not hypotheses of the skeleton. The
docstrings of `TraceConj.lean` mark the literature locators for Chebotarev density and
Brauer–Nesbitt (Serre, Curtis–Reiner, Lang) as UNVERIFIED; they cite steps that are proved.
