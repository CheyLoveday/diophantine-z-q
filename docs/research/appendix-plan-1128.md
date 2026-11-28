# appendix-plan-1128: decomposing the open assumptions along Elliot's appendices

Base: fork main 4cf2d1088 (2026-11-28). Manuscript: `diophantine_zq.tex` at main, sha256 cb1148cd…d792b, the
copy the docs desk anchored. Direction (Jack, relayed by the lead, verbatim): "Let's make sure we are also
following Elliot's original manuscript there are still several assumptions that need to be decomposed
following his appendix".

Read-only plan. Four model readers took Appendices E (tex 6825–8205), F (8206–9980), G (9981–10935), and H
(10936–11007) with D (6783–6824). Nothing was built. Every Lean file the readers cite is byte-identical at
main: since the branch base fbe27312a, main has only added Lean files, none under `RC/`, and modified `Main.lean`
and `Contrib/AllContrib.lean`. The H/D reader read at main directly. Spot-checks against main: `AppEFromKato` is one
bundled hypothesis (Contrib/OneProof/RC/Even/KatoBridge.lean:39); `rc11Inputs_of_sourceFamily` takes `Even.EvenScalar32`;
`oddStagedOfSamePlace` is on main (Contrib/OneProof/RC/GoodRowWire/Assembly.lean:83); (F.1) is tex 10091, inside Appendix G;
`addressDensityLeaf_of_genuineEven` (Contrib/OneProof/RC/EvenReading/DensityLeaf.lean:68) and
`auxFactorInputs_of_compatible_partition` (Contrib/OneProof/RC/AuxInputs/Assembly.lean:161) exist; and for Appendix H the tex
cites Scholze Cor. 1.8, the Hodge-number line (10996) has no citation, and the tex never cites Raynaud, EGA,
Colmez or Fontaine (its one "Raynaud" is "Raynaud's criterion \cite[Theorem 3.5]{silverbergzarhin}", line 816).

Marks: **V** = read in the tex or the tree at the stated line; **U** = not confirmed. Lean paths are relative
to `ZInQKernel/` (resolved against main's tree; a bare file name repeats the directory of the previous path).
Tiers: cheap, medium, big. Field names are those of `RCLeaves` (Contrib/OneProof/RC/Wiring/Leaves.lean:577).

**Scope note.** The reviewer's key scan (258 step-clause rows of `RCLeaves`) finds most open clauses keyed to the
main text, not the appendices: §8.5 (21), §9.4 (20), §7.3 (11). The appendix-keyed open inputs are, in this plan's
numbering: E.3 and E.4 (even_upper: (E.8) at 7775 via (3.2), and `ex:app-even-phase` at 7792 via (3.3a)), F.5 (address 21, aux_factor 2), G.2 (even_upper 4, aux_factor 3, address 2), G.4 (address 11, and
the companion's definition at 10282, 10292–10293, 10519–10521). A plan that follows only the appendices leaves
§§4–9 (calibration, common_coordinate, clearing_model, base_zero, prim_regular, eq35) to a second pass.

**Headings** number the appendices' propositions, not the tex's subsections: E.1–E.4 are Appendix E's four
propositions (subsections at 6832, 7613 and 7791 hold E.1–E.2, E.3 and E.4); F.1 is subsection 8224, F.2 spans
subsections 8408 and 8623, F.3–F.4 is subsection 9101, F.5 is subsection 9446; G.1–G.8 follow the propositions of
subsections 9995–10862.

## Summary: where the Lean departs from the appendices

| # | where | departure | kind |
|---|---|---|---|
| 1 | App E Props 1–3 | `AppEFromKato` takes all of (K1)–(K16), (E.1)–(E.8) as one hypothesis; given Kato's interface it is equivalent to its conclusion `AppEOutputs`. The proved step lemmas (Smoothing, Normalization, AppEK1, Kato812, Mackey, PositiveComplex, Lengths) are not wired into any discharge, and the modules are abstract | bundle, conclusion-shaped |
| 2 | App E Prop 4 | `WaldspurgerNonvanishing` is labeled "PRINT + ELLIOT": Elliot's local construction (7837–7940, incl. the two-power order of ψ) is packed into the Waldspurger print | bundle into a print |
| 3 | App E Prop 4 | `WaldspurgerCor2` omits (H1), which the tex derives from Waldspurger Prop. 2 (p. 377); its statement was taken from Purkait, arXiv:1208.4329, Cor. 5.2 (U) | step folded into a print |
| 4 | App E Prop 4 | `RamseyAlgebraicModel` (R-conj) includes Elliot's theta-multiplication reduction (8090–8095) and flat base change (8064–8083) | bundle into a print |
| 5 | App E/G | `even_upper`'s level N₀ is existential (N₀ = 0 makes the families constant); the tex uses the newform level | weakening of form |
| 6 | App G.2 | `aux_factor` asks seeds only at prepared types; the tex prepares them "for every total type" (10131–10132, also 2360–2361). The Lean docstring says the text's version fails at negative types of root number −1 (U) | reroute; for Jack |
| 7 | App G.2 | `aux_factor` and `even_upper` can be discharged with unrelated symbols (`unitSym` is free); the tex uses the same prepared sources for both | bundle, decoupled |
| 8 | App G.4 | `address` takes the ELLIOT-clause form `AddressDensityLeaf` (KSplitSeed, EvenReading, EvenFilter as clauses), not the proved route `AddressDensityLeafGenuineEven`; `KSplitSeed` is conclusion-shaped (Contrib/OneProof/RC/AddressGenuine/Assembly.lean:270–274) | bundle; a faithful route exists |
| 9 | App F | `odd_staged`'s field is the (O.7) comparison itself (Contrib/OneProof/RC/Wiring/Leaves.lean:297–304); Cornut–Jetchev §§3.1–3.6, 4.9–4.10, Voight 14.6.7 and Jetchev–Kane enter as hypotheses per pair (i, D) | bundle, conclusion-shaped |
| 10 | App F | every constructor of `OddStagedInstance` builds it for `withParamIndices a`, while `RCLeaves.data` is free | coupling |
| 11 | App F.2 | Weil's rational invariance and cusp holomorphy (III Thm 6, II.30 Prop. 5, III.41 Thm 6) are one hypothesis `StageTernaryTransformation` | bundle |
| 12 | App F.5 | the trace module and the forms F_U are abstract; the coefficient rules (O.9)–(O.12) reach the actual form only through the field `reading` | bundle |
| 13 | App G.4 | `SelmerCorankOneOverK` is a pair of corank statements over ℚ; Selmer over K is not defined (recorded) | form |
| 14 | App H | Scholze Cor. 1.8 with Thms 9.1/9.3 and the erratum, plus Milne AV Part I 12.1(a), are replaced by Colmez 1992 Thm 5.2, Milne 1986 (Storrs) Thm 7.1 and Fontaine 1982 Thm 2 (the three rows of `OpenAddedLeaves31`). The proper model exists only because Colmez's setting needs one. Appendix H's other citations are not replaced: Brinon–Conrad Thm 5.2.1, Props. 6.3.3 and 6.3.8 (steps H4 and H6, proved in Lean) and Faltings III Thm 4.1 (the remark H9, respected) | reroute; for Jack |
| 15 | App H | the uncited Hodge-number step (10996) is supplied by Fontaine 1982 | reroute of an uncited step |
| 16 | §4 (not App H) | `raynaudLNM119Normal` and `egaIV1757SmoothNormal` serve the Section 4 moduli model, where the tex (443–475) cites only Buzzard Thm 2.1 and Cor. 2.3 and asserts smooth projectivity of X₃₅ and X₃₅/G₅ without citation | reroute of uncited steps |
| 17 | §4 (App D "Height") | `gaudronRemondSec9LowerGR1Weak` cites GR1 (Comment. Math. Helv. 89, Cor. 8.4); tex 895 cites `\cite[Section 9]{gr2014}` (Duke) | reroute of citation |
| 18 | §4 (App D) | `javanpeykarThm111An` bundles Thm 1.1.1 with §2.3 (tex 870), with an analytic height and Néron semistability | bundle |
| 19 | §4 | `modularHTCoeff`: the tex step "Comparing {0,−1} with the modular weights {0,1−k}" (762–764) is uncited; the Lean cites Deligne/Faltings/Saito/Kato/Gee | reroute of an uncited step |
| 20 | App D "Forward finiteness" | `hRank` is Silverman AEC App. C 16.5.5; the tex (1092–1093) cites `\cite[Theorem A]{bcdt}` and `\cite[Theorem 1, pp.~4--5]{kolyvagin}`. A manuscript-shaped `KolyvaginThm1` exists (Contrib/OneProof/PoleS12/Leaves.lean:74) | reroute |

Departures 6, 14 and 15 change what is cited and need Jack's acceptance or a decomposition back to the text.

## Appendix E (tex 6825–8205)

Four propositions. Reach into `RCLeaves`: even_upper's (3.2) is `Even.EvenScalar32` (Contrib/OneProof/RC/Even/EvenSource.lean:182),
reached as `AppEFromKato` → `appEOutputs_of_kato_fixed` (Contrib/OneProof/RC/AppE32Fixed/Fixed.lean:16) → `evenScalar32_of_appE`
(Contrib/OneProof/RC/Even/EvenSource.lean:552); aux_factor takes (E.9) as `h9 : EvenLowerBound` in `sourceFamily_of_prints`
(Contrib/OneProof/RC/AuxInputs/Assembly.lean:81) and Prop 4 through `evenPhaseData_of_prints` (Contrib/OneProof/RC/AppE/Assembly.lean:85); address takes
Prop 4 at E^(k) through `GenuineEvenSource` (Contrib/OneProof/RC/EvenReading/Source.lean:52). The companion selection also uses
(E.9) (`exists_selection_of_prints`, Contrib/OneProof/RC/CompanionUnit/Provider.lean:238). `BudgetRealization` is App F, not E.

### E.1 Prop `ex:app-kato-system` (6846–7361): (K1) class Z_F, (K2) height-one bound, (K3) central reciprocity

"All numbered primary references in this subsection are to Kato~\cite{kato}" (6833).

| step (tex) | citation as printed | Lean at main | mark |
|---|---|---|---|
| retained route, (E.1) via the norm relation (6955–6965) | `\cite[Proposition 8.12]{kato}` | `KatoZetaInterface.es_euler` (Contrib/OneProof/RC/PrintsArith/Kato.lean:283); draft `KatoProp812Print` (Contrib/OneProof/RC/Kato812/Kato812Print.lean:46) | V |
| ¶1 lattice, symbol combination (K4) (6903–6929) | Kato (8.1.3) p. 180; §8.9 p. 185; §8.11; 13.6–13.7 p. 227 | none | V |
| ¶2 smoothing (K5)–(K6) (6931–6952) | (4.2.4) p. 143; Thm 6.6 p. 163; 13.1 | `smoothing`, `smoothing_modEq_one`, `smoothing_coprime`, `sF`, `padicValNat_sF_smoothing` (Contrib/OneProof/RC/Even/Smoothing.lean:26–108), proved | V |
| ¶3 integral j_* through ramified transfer (K7) (6953–6987) | `\cite[Tags 03Q9 and 03QA]{stackscohom}`; Kato §8.2 pp. 180–181 | Mackey `res_cor_eq_zero_of_forall_conj` (Contrib/OneProof/RC/SelmerComplex/Mackey.lean:670); Leray injection none | V |
| ¶4 primitive twisted Euler system (K8)–(K9), discriminant 4h (6989–7034) | Prop. 8.12 p. 186; 13.1 pp. 224–225 | `KatoZetaInterface812`; `finiteNorm_of_isEulerSystem`, `dyadicNorm_of_isEulerSystem` (Contrib/OneProof/RC/AppEK1/FiniteIdentity.lean:122, 139) | V |
| ¶5 coefficient map (K10), Z_F, (E.1), (E.2) (7036–7106) | `\cite[Corollary 4.1.3, p.~96]{nekovar}`; Prop. 8.12 | `coeffMap_equivariant`, `weightedMap_fullWeight_single` (E.2), `weightedTransfer_H1`, `finite_e1`, `finite_e1_812`; completed Z_F none | V |
| ¶6 central trace and periods (K12)–(K14) → (K3) (7108–7204) | Thm 9.7 p. 189; Thm 6.6 p. 163 | `KatoZetaInterface.recip`; `twistedSum_smul`; `K14_normalization`; `gaussRatio_sq`; `unusedFactor_central` | V |
| ¶7 hypotheses of Kato 13.4(2) → (K15) (7206–7255) | 13.4(2); Thm 13.5(2) p. 227; 13.4(1) | field `iw_thm13_4`; `KatoThm13_5_2` (Contrib/OneProof/RC/PrintsArith/Kato.lean:130, stated, unused); `curve_hasNoCM` | V |
| ¶8 paying for the full complex (K16) → (K2) (7257–7351) | Kato (12.2.3) p. 220 | none | V |

Bundled (departure 1). `KatoZetaInterface`'s modules and period map are abstract (Contrib/OneProof/RC/PrintsArith/Kato.lean:31); its range
excludes the family's odd conductor primes, and its smoothing scalar is not tagged by (c, d_s) (rc-appE-k1.md).

### E.2 Prop `ex:app-even-scalar` (7367–7611): (E.3)–(E.5)

No citation (Elliot's own). Every step is proved as algebra: free models (Contrib/OneProof/RC/Even/FreeModels.lean:81–256), the
two-class group (Contrib/OneProof/RC/Even/PositiveComplex.lean:65–207), (E.3) ranks (:263–397), (E.4) `E4_eq_two_wedge` (:425),
(E.4a) `E4a_nonneg` (Contrib/OneProof/RC/Even/Membership.lean:224), (E.5) `det_integral`, `E5_coefficientwise` (:233, :254). V.
Bundled under `AppEFromKato` (`EvenFamilyOutput.charEval_mem`, `.outer`, Contrib/OneProof/RC/Even/EvenSource.lean:502): no Lean object
for C⁺, θ or the class a, so the algebra is not instantiated on genuine cochains.

### E.3 Prop `ex:app-central-calibration` (7614–7787): (E.6)–(E.9)

| step (tex) | citation | Lean | mark |
|---|---|---|---|
| Kummer and Poitou–Tate → (E.6) (7638–7730) | `\cite[5.7.1.4--5.7.1.7]{nekovar}` | `E6_length` (Contrib/OneProof/RC/Even/Lengths.lean:81); inputs are fields of `CentralLengthInput` (Contrib/OneProof/RC/Even/EvenSource.lean:209) | V |
| positive cone, k = p₀ + a_s (7732–7747) | none | Contrib/OneProof/RC/Even/Lengths.lean:105, 183, 213 | V |
| (E.7) (7748–7754) | none | `E7_of_lengths` (:307) | V |
| (K3), g_q cancel, active primes length two → (E.8) (7755–7775) | (K3) | `ConstituentOutput` (:384, field `K3`), `E8_of_E7_K3` (Contrib/OneProof/RC/Even/Calibration.lean:167) | V |
| u_h(0) = 0 iff L_*(h) = 0 (7776–7779) | none | `central_zero_iff_of_wedge` (Contrib/OneProof/RC/AppE32Fixed/Central.lean:56) | V |
| forward rank zero (7780–7781) | `Lemma~\ref{lem:forward-rank}` | `forwardRankZero_of_prints` (Contrib/OneProof/RC/GlueSweep/EvenLowerBound.lean:97) | V |
| (E.9) from (E.5) and (E.8) at G = 1 (7782–7786) | none | `E9_of_E5_E8` (Contrib/OneProof/RC/Even/Calibration.lean:206), `evenLowerBound_of_evenScalar32` (:593) | V |

Follows the order, but `CentralLengthInput` takes arbitrary modules and free integers (:213–305); supplying it is
supplying (E.8). (E.9) is proved from (3.2), not an independent assumption.

### E.4 Prop `ex:app-even-phase` (7792–8200): (E.10)–(E.12) and the minimum

| step (tex) | citation as printed | Lean | mark |
|---|---|---|---|
| nonzero reference functional, theta lift (7821–7835) | `\cite[Theorem~1 and Proposition~1]{waldspurgerICM}`, `\cite[Proposition~18 and its proof, pp.~466--467]{waldspurger}` | `WaldspurgerNonvanishing` (Contrib/OneProof/RC/PrintsAnalytic/Waldspurger.lean:169) | V |
| local scalar type, α of two-power order (7837–7932) | none | folded into `WaldspurgerNonvanishing`; `sq_eq_one_mod_*` proved, unused | V |
| spherical coefficient 1 outside S₀ (7934–7937) | `\cite[Section~I.3, pp.~377--378]{waldspurger}` | folded into `WaldspurgerNonvanishing` | V |
| (H1) from the nonzero eigenspace (7955–7958) | Proposition~2 `\cite[Section~I.2, p.~377]{waldspurger}` | none; `WaldspurgerCor2` has no (H1) | V |
| Cor. 2 → (E.10) (7960–7987) | Corollary~2 `\cite[pp.~483--484]{waldspurger}` | `WaldspurgerCor2` (:137); `E10_of_waldspurgerCor2` | V |
| algebraic model, unary orthogonality (8041–8083) | `\cite[Definition~3.1 and Theorem~4.2]{ramsey}`; `\cite[Remark~4.4]{ramsey}` | `RamseyAlgebraicModel` (Contrib/OneProof/RC/AppE/Ramsey.lean:62) | V |
| Galois conjugation via theta multiplication (8086–8103) | none | (R-conj) clause; `conj_mem_eigenspace`, `twist_mem_eigenspace`, `halfIntegralTwist` | V |
| phase, (E.11); sieve, (E.12); attained minimum (8104–8199) | none | `E11_of_E10`, `E12_closed_form`, `even_phase_minimum`; `evenSource_of_phase` (Contrib/OneProof/RC/AuxInputs/Source.lean:66) | V |

Departures 2–4.

### E: decomposition still needed

1. `AppEK1E1 E N cE`: Z_F in genuine continuous H¹ over G_{ℚ,S} (S = primes of 2NF) with coefficients
   T ⊗ Λ[G](χ₀ψκ⁻¹), scaled by 2^{−cE}, specializing to (∏ unused q factor) • y_x. Finite part `finite_e1_812`;
   the genuine part needs `KatoFiniteComparison` (Contrib/OneProof/RC/AppEK1/Comparison.lean:137) and completed cochains. Big.
2. `AppEK2 fam Z FE`: `PowerSeries.coeff 0 FE ≠ 0` and, at every height-one prime of Λ[1/2],
   length (H² C_{S,x})_𝔭 ≤ length (H¹/(FE·Z_x))_𝔭; from `iw_thm13_4`, `KatoThm13_5_2` and (K16). Big.
3. `AppEK3 L Z FE e Cε`: v₂ exp*(FE Z_x)(0) = v₂ L_*(h) + Σ_unused v₂ #E^h(𝔽_q) + 2e + v₂ FE(0) + ε, |ε| ≤ Cε,
   replacing the free field `ConstituentOutput.K3`. Big.
4. `AppEPositiveModel fam` (genuine C⁺, (E.3), generator, positive lift) and `AppEKummer h` (genuine modules
   for (E.6), with `v2exp` the valuation of item 3). Big.
5. `theorem appEOutputs_of_steps : AppEK1E1 … → (∀ fam, AppEK2 … ∧ AppEK3 … ∧ AppEPositiveModel fam ∧ ∀ x,
   AppEKummer (fam.h x)) → AppEOutputs E N L`, from the proved lemmas above. Cheap as a statement refactor; it
   stays conclusion-shaped unless items 1–4 use the genuine modules.
6. `WaldspurgerNonvanishingPrint` (without `∃ k, ψ ^ (2 ^ k) = 1`) and
   `waldspurgerNonvanishing_of_localType (hP) (hloc : LocalScalarType)` for 7837–7932. Cheap (print split),
   medium (faithful `LocalScalarType`).
7. `WaldspurgerProp2H1`, `WaldspurgerCor2WithH1`, `waldspurgerCor2_of_H1`. Medium.
8. Split `RamseyAlgebraicModel` into `RamseySpan` and `ramseyConj_of_theta`. Medium.
9. Pin `N₀ := N₀ ℓ` (`CST.newformLevel`, Contrib/RC53Assist/EvenUpper/Faithful.lean:43) in `EvenUpperRC11Inputs`, or
   consume `evenScalar32_of_kato_fixed` (Contrib/OneProof/RC/AppE32Fixed/Fixed.lean:28). Cheap.

## Appendix F (tex 8206–9980)

Corrections to gap-map §1: `SamePlaceData` (Contrib/OneProof/RC/GoodRowWire/SamePlace.lean:36) and `oddStagedOfSamePlace`
(Contrib/OneProof/RC/GoodRowWire/Assembly.lean:83) are on main; the unmerged `wip/rc-same-place1` adds the files that fill its four fields. The
F.x tags are Appendix G's; Appendix F's tags are O.x. From App F, `address` needs only the odd and even density
models (Prop `ex:app-coefficient-rules`). `odd_staged` also covers 8409–9100 (its `ThetaSide`,
Contrib/OneProof/RC/Visibility/Models.lean:187). `exists_detector_stages` is at Contrib/OneProof/RC/Stages/DetectorStages.lean:31.

### F.1 Prop `ex:app-detector` (8225–8405): odd_staged, stage_support

| step (tex) | citation | Lean | mark |
|---|---|---|---|
| root number −1 under full corank one (8248–8250) | `\cite[Theorem 1.8]{dd}` | in `Stages.exists_fixed_discriminants` (Contrib/OneProof/RC/Stages/AnalyticWitness.lean:31) | V |
| h_* < 0, D_w > 0, support S' = S ∪ primes(h_*) (8250–8258) | `\cite[pp.~543--544]{bfh}` (ii), (i) | same; BFH as hypotheses `BFHNonvanishing`, `BFHSimpleZero` (Contrib/OneProof/RC/Nonvanishing/Prints.lean:88, 76) | V |
| P_{D_w} nontorsion (8260–8273) | `\cite[Theorem 1.1]{cst}` | premise of `exists_exactWitnessOn_Ecurve` (Contrib/OneProof/RC/Wiring/StageDataNonVacuity.lean:378); discharge U | V/U |
| multiplier L (8275–8306) | none | field `hL`, `MultiplierKillsNativeTorsion` (Contrib/OneProof/RC/Visibility/Genus.lean:156); `two_good_prime_bound`, `multiplier_character` | V |
| Kummer cocycle, nonzero image (8308–8338) | `\cite{serre}` (no locator) | `exists_detector_stages` with `hS : SerreThm3` (Contrib/OneProof/RC/PrintsArith/Serre.lean:61) | V |
| σ, row b, c_w = a+1; Chebotarev primes; κ_M, λ_M, (O.2) (8350–8405) | none | `exists_detector_stages`; `Stages.stageSequence`; `kappa_surjective`, `lambda_frobenius_plus` | V |

The pieces are theorems, but `RCLeaves` takes their outputs as fields; `SerreThm3` and the BFH clauses are not in
`Prints`. stage_support: `stageSupport_withPreparedStagesSeparated` (Contrib/OneProof/RC/Wiring/StageData.lean:301) proves the four clauses
for the constructed data.

### F.2 Prop `ex:app-theta-form` (8409–9100): odd_staged (`ThetaSide`)

| step (tex) | citation | Lean | how |
|---|---|---|---|
| B ramified at {ℓ₀, ∞}, Eichler order, supersingular set (8462–8474) | `\cite[Main Theorem 14.6.1]{voight-quaternion}`; `\cite[Sections 1.1--1.2 and 2.5]{jetchevkane}` | `AppF.VoightMainThm1461` (Contrib/OneProof/RC/AppF/Prints.lean:34), off the main route (explicit B(−1,−ℓ₀)); Jetchev–Kane as hypothesis `PMAdelic.JetchevKane` (Contrib/OneProof/RC/PMAdelic/Comparison.lean:81) | Voight rerouted (explicit algebra); Jetchev–Kane bundled. V |
| P_M Hecke and Atkin–Lehner eigen (8476–8494) | none | `relations` (Contrib/OneProof/RC/PMWire/Operators.lean:143); `SamePlaceData` fields | bundled. V |
| local Schwartz functions, (O.3) (8496–8590) | none | `ThetaClose.actualPmLocal` (Contrib/OneProof/RC/ThetaClose/Assembly.lean:25); Contrib/OneProof/RC/Odd/ThetaLocal.lean | follows. V |
| odd sign w(E^{h_*}) = w(E)χ_{h_*}(−N) (8577–8588) | none | GLUE field `hsign : AdmissibleOddSign` (Contrib/OneProof/RC/Visibility/Inputs.lean:59) | bundled. V |
| H_M (O.4) (8592–8621) | none | `Odd.card_dvd_c0_of_basis`; `AppF.ThetaStage.H` | follows. V |
| Weil operators, diagonal factor, (O.5a)–(O.5c) (8623–8950) | `\cite[I.13]{weil}`, `\cite[II.25 and II.28]{weil}`, `\cite[II.28, Proposition 4]{weil}`, `\cite[I.14, Theorem~2]{weil}`, `\cite[II.27]{weil}` | Metaplectic/, WeilIndex/ (Weil's index axiomatized), PoolCharacter/ | partial; assembly U |
| rational invariance, cusp holomorphy (8953–9013) | `\cite[III, Theorem 6]{weil}`, `\cite[II.30, Proposition~5]{weil}`, `\cite[III.41, Theorem~6]{weil}` | hypothesis `BlocksPerU.StageTernaryTransformation` (Contrib/OneProof/RC/BlocksPerU/ThetaTransform.lean:136) | bundled (departure 11). V |
| extraction, line counts, self-adjointness, (O.6) (8968–9099) | none | `AppF.ThetaStage.aθ`; `neighbor_identity`, `mass_adjoint`, `brandt_transfer` (Contrib/OneProof/RC/AppF/Brandt.lean) | follows. V |

Two records are both named `ThetaStage` (`Visibility.ThetaStage`, Contrib/OneProof/RC/Visibility/Theta.lean:138; `AppF.ThetaStage`,
Contrib/OneProof/RC/AppF/Stage.lean:59). The pin `ha`, that `W.aθ` is an integer representative of the phase-removed coefficient, comes
from tex 2081–2084, outside App F; no proof found (U).

### F.3–F.4 Props `ex:app-theta-comparison` (O.7) (9103–9405) and `ex:app-visibility` (O.8) (9407–9445)

(O.7) is `hcore : ComparisonCore` (Contrib/OneProof/RC/Wiring/OddModels.lean:72); `O7_of_inputs` (Contrib/OneProof/RC/Visibility/Theta.lean:395) derives it from the
fields. Steps: optimal embeddings (9120–9132, V); local orbit count `card_Tup` (field, bundled); rational
embedding `\cite[Proposition 14.6.7, $(v)\Rightarrow(iii)$]{voight-quaternion}` as hypothesis
`PMWire.Reference.embedding` (bundled); class-group torsor, genus character (fields); Cornut–Jetchev
specialization `\cite[\S\S3.1--3.3]{cornutjetchev}`, `\cite[Lemma~2.1(ii)]{cornutjetchev}`,
`\cite[Theorem~3.1]{cornutjetchev}`: print `CornutJetchevThm31` and `cj_bijection_of_kappa_one`
(Contrib/OneProof/RC/Odd/Comparison.lean:46, 67) exist but the route takes `Reference.hCM` instead (rerouted to a hypothesis); sign
fibre `\cite[\S3.6]{cornutjetchev}` and reduction "Sections~4.9--4.10 of \cite{cornutjetchev}" bundled into
`Reference.hCM`/`diagram`; weights, orientation, precision (9297–9404) as fields or proved
(`witnessLeaf_of_oddInstance`). (O.8) is proved (`Odd.visibility_of_comparison`, Contrib/OneProof/RC/Odd/Statements.lean:329).

### F.5 Prop `ex:app-coefficient-rules` (9447–9976): address (density models), aux_factor

| step (tex) | citation | Lean | how |
|---|---|---|---|
| coefficient support; level of V_p, U_{p²} (9470–9547) | none | GLUE field `unramified : GalNUnramified` (Contrib/OneProof/RC/AddressGenuine/Chebotarev.lean:315) | bundled. V |
| shell recurrence (O.9), (O.10); unary Θ_J, (O.11) (9548–9637) | none | `Odd.O9_odd_stage`, `Odd.O11_odd_stage` (Contrib/OneProof/RC/Odd/Statements.lean:100, 113) | follows. V |
| constituent module, trace and determinant; fresh reading; two fresh traces (9647–9750) | none | fields `M t d F`, `isOpen`, `trace_mul`, `reading`, `two_fresh`, `det_orbit`, `kummer` of `GaloisDensityModel` | bundled (departure 12). V |
| local Galois representation and conductor at p ∈ U (9751–9870) | `\cite[\S\S0.3--0.7, Theorem~A, pp.~409--411]{carayol}`, `\cite[Theorem~1, pp.~302--306]{casselman}`, `\cite[Corollary, p.~306, and Theorem~4, p.~313]{casselman}` | O12Local/ (`CasselmanCases`); `CarayolThmA` (ZInQKernel/OneProof/CarayolPrinted.lean:396) | partial; wiring U |
| (O.12) (9871–9918) | none | field `o12`; `O12.o12_at_one`, `inputs_of_theta` (Contrib/OneProof/RC/O12/Inputs.lean:73, 126) | bundled. V |

A partial chain exists: `KSplitSeed.oddDensityModels_of_stage_fields` (Contrib/OneProof/RC/KSplitSeed/Density.lean:114),
`O12.inputs_of_theta`, `O12StageVal.rodd_eq_intrinsic`. Side note: `ThetaJoin.FilteredSupport`
(Contrib/OneProof/RC/ThetaJoin/Support.lean:163) still has the operator-precedence misparse; the ThetaClose copy is fixed.

### F: decomposition still needed

1. `theorem setup_of_prints (P : Prints) (hAdm) (hSel) (hBFH₀ : BFHNonvanishing) (hBFH₁ : BFHSimpleZero)
   (hS : SerreThm3) (a : ParamInputs W₀) (L₀) : ∃ L, Nonempty (StageKummer.Setup (genusInstance a) L)`, composing
   `exists_fixed_discriminants`, `exists_exactWitnessOn_Ecurve`, `exists_detector_stages`; missing: non-CM of
   E^(D_w) and CST nontorsion. Cheap.
2. stage_support from `stageSupport_withPreparedStagesSeparated` at S' = S ∪ primes(h_*); check that
   `withParamIndices a` agrees with `withPreparedStagesSeparated …` (U). Cheap.
3. `theorem admissibleOddSign_of_twist (hw : RootNumber (Ecurve ℓ) (-1)) (hp : AdmissiblePrepared D) :
   AdmissibleOddSign D` (8577–8588). Cheap.
4. `VoightProp1467` and `reference_embedding_of_voight`. Cheap.
5. Change `pre.odd_staged` to the inputs of `oddStagedOfSamePlace` (fixing data := `withParamIndices a`); merge
   the SamePlace files of `wip/rc-same-place1`. Medium.
6. `JetchevKanePrint` → `PMAdelic.JetchevKane`; `reference_hCM_of_cj (hCJ : CornutJetchevThm31 P) (hκ) (hS36 :
   CJSignFibre P) (hS49 : CJReductionGeometric P)`. Medium.
7. `oddConstituent_of_stage` (from `AppF.ThetaStage`, `ThetaCoeff.Lift`, `StageTernaryTransformation`,
   divisions) feeding `oddDensityModels_of_stage_fields`; the same for the even source. Medium.
8. `stageTernaryTransformation_of_weil` from `WeilIII6`, `WeilII28Prop4`, `WeilII30Prop5`, `WeilI14Thm2`. Big.
9. `relations` (Hecke packets on the integral model) and `cusps`; the `ha` pin (tex 2081–2084);
   `GaloisConstituentModel` from actual forms with Carayol/Casselman at p ∈ U. Big.

## Appendix G (tex 9981–10935)

One citation in the whole appendix: `\cite[p.~436]{hl}` (9996). Everything else is named without a cite (CRT,
Dirichlet, the functional equation, "the forward theorem", "Waldspurger comparison", the trace identity,
quadratic reciprocity, Cauchy–Binet) or is a cross-reference.

| prop (tex) | fields | Lean | how |
|---|---|---|---|
| G.1 `ex:app-five-prime` (10001–10053) | hlPrint | `exists_signed_prime` (Contrib/OneProof/RC/Nonvanishing/Realization.lean:207), `fivePrime` (Contrib/OneProof/RC/Nonvanishing/FivePrime.lean:99), `roughCompanion_nonvanishing` (Contrib/OneProof/RC/Nonvanishing/Companion.lean:190); print `HoffsteinLuoTheorem` | follows; proved. V |
| G.2 `ex:app-rough-companion` (10056–10149), (F.1)–(F.3) | aux_factor, even_upper | leaf forms assume the seeds, (3.3a) at units and the cubes; `evenUpper33b_of_RC11Inputs` (Contrib/OneProof/RC/Wiring/EvenUpper3.lean:56); faithful route `auxFactorInputs_of_compatible_partition`, `rc11Inputs_of_sourceFamily`, `units33a_of_sourceFamily` (Contrib/OneProof/RC/EvenUpperCubes/Application.lean:180), not wired | bundled; departures 5–7. V |
| G.3 `ex:app-odd-minimum` (10152–10256), (F.4)–(F.7) | (consumes odd_staged, eq35) | `genusLowerF4_proof`, `coarseF5_proof`, `oddMinimumF6_proof`, `UnitSymbolF7` (Contrib/CloudB3RC53/AppGEndpoints/OddMinimum.lean) | follows; proved. C_H undefined in the tex, filled as C_per + 2 (recorded). V |
| G.4 `ex:app-nonempty-seeds` (10259–10506) | address | `FreshPrime`, `EvenReading`, `KSplitSeed` as ELLIOT clauses of `AddressDensityLeaf`; proved route `addressDensityLeaf_of_genuineEven`; `transported_lower_of_old_unit` (Contrib/OneProof/RC/KSplitSeed/Sieve.lean:126), `kSplitSeed_of_packets`, `MatchedPacket` (Contrib/OneProof/RC/KsplitHpacket/Packet.lean:94), `ksplit_seed` (Contrib/OneProof/RC/KSplit/Seed.lean:143) | bundled; departures 8, 13. Still ELLIOT inside `MatchedPacket`: H integrality, the trace identity, δ_B = δ_p, the Hecke formula at p′. V |
| G.5 `ex:app-odd-stabilization` (10508–10552) | address | `odd_stabilization` (Contrib/OneProof/RC/Symbols/Stabilization.lean:162) | follows; proved. V |
| G.6 `ex:app-simultaneous-address` (10554–10790) | address | `final_family_graphs`, `degree_count`, `address_general`, `one_symbol_address` (Contrib/OneProof/RC/Symbols/Address.lean) | follows; proved (Cauchy–Binet inside `assemble`, U in detail). V |
| G.7 `ex:app-final-family` (10792–10860) | address | `finiteIntersection_proof`, `RcUpperCJ`; `addressPackageStaged_of_genuine` (Contrib/OneProof/RC/AddressGenuine/Assembly.lean:462) | follows; proved from `AddressInput`. V |
| G.8 final contradiction (10862–10935) | consumes calibration, common_coordinate, base_zero, clearing_model, prim_regular | `central_upper_bound` (Contrib/OneProof/RC/Skeleton/Skeleton.lean:87), `missingAddressNode` (Contrib/OneProof/RC/Boolean/Node.lean:51), `finalRankDeductionNode_proof` (Contrib/CloudB3RC53/Assembly.lean:55) | follows; proved. Its five inputs are §§4–5 work. V |

### G: decomposition still needed

1. Rewire `post.address` to `¬ W.OddEmptyUnit → AddressDensityLeafGenuineEven W` (theorem exists). Removes
   FreshPrime, EvenFilter and EvenReading. Cheap.
2. Rewire `pre.aux_factor` to `auxFactorInputs_of_compatible_partition` with an explicit `SourceFamily` and
   `BudgetRealization`; seeds then come from `EvenSource.attained`, removing departure 6 if every total type is
   covered. Cheap (rewire), but `BudgetRealization` is a recorded stop.
3. One structure for the even side over a shared source family (departure 7):
   ```
   structure EvenSideLeaves {ℓ} (W : WData ℓ) (hS : SupportSpec W) : Prop where
     src : ∃ (C : Even.CentralNormalization (Ecurve ℓ)) (P : AuxInputs.SourceFamily W C),
       C.Lstar = W.Lstar ∧ (∀ τ h B, (P τ h).BudgetRealization hS B) ∧
       Even.AppEOutputs (Ecurve ℓ) (N₀ ℓ) C ∧
       (∀ d, AuxInputs.partitionCertificate W hS (symbolFamily P hS) d → W.Partitionable d)
   ```
   consumed by `auxFactorInputs_of_compatible_partition` and `evenUpper33b_of_sourceFamily`; check the
   `withPartitionCertificate_eq` composition (U). Medium.
4. Replace `KSplitSeed` by packet inputs: `KSplitPacketInputs D G` (a subring O with odd denominators, the
   old-unit premises of `transported_lower_of_old_unit`, (O.11) integrality, a `MatchedPacket` at each split p)
   and `theorem kSplitSeed_of_packetInputs : KSplitPacketInputs D G → KSplitSeed W D (RevGen S G.r)` by
   `kSplitSeed_of_packets`. The old source at d_k should be G.2's `EvenSource` of k's type (U). Medium.
5. Discharge `MatchedPacket`'s ELLIOT parts (Contrib/OneProof/RC/KsplitHpacket/Determinant.lean and the trace identity). Big.
6. Optional: Selmer over K and the sum-and-difference identity (departure 13). Big.

## Appendix H (tex 10936–11007) and the height rows

Appendix H is one lemma, `lem:de-rham-descent` (10936–10953), its proof (10954–11001) and a remark
(11003–11007); 11008–11250 is the bibliography. It is used once, in §4 at tex 735–741.

| # | step (tex) | citation as printed | Lean at main | how |
|---|---|---|---|---|
| H1 | rigid analytification; de Rham comparison (10953–10956) | `\cite[Corollary 1.8]{scholze2013}`, with `\cite{scholze-erratum}` | live: none. Unwired: `DeRhamScholze.ScholzeDeRhamAlg` (Contrib/OneProof/DeRhamScholze.lean:163) | reroute to Colmez 1992 Thm 5.2 (`Colmez1992DeRhamAbVarModel`, Contrib/OneProof/ColmezProperModel/ModelRow.lean:34). V |
| H2 | algebraic vs analytic cohomology; limits; invert ℓ (10956–10965) | `\cite[Theorems 9.1 and 9.3]{scholze2013}` | live: none; bundled into `ScholzeDeRhamAlg` | reroute. V |
| H3 | V_ℓ(A) ≅ H¹_ét(A_F̄, ℚ_ℓ)^∨ (10967–10972) | `\cite[Part I, Theorem 12.1(a)]{milne-av}` | live: none (Colmez works on T_p); unwired `T10Etale.T10_TateDuality` (HDecomp/Textbook/T10Etale.lean:523) | reroute. V |
| H4 | closure under duals and subquotients (10974–10975) | `\cite[Theorem 5.2.1 and Proposition 6.3.3]{brinon-conrad}` | proved: `DeRhamPrint.isDeRhamTensorOver_dual` (:331); `G9.overF_count` (Contrib/G9/OverF.lean:163) | follows. V |
| H5 | coefficient extension a direct sum (10976–10978) | none | `finrank_Dsp_pi`, `finrank_Dsp_prod` (Contrib/G9/OverF.lean:105, 133) | follows. V |
| H6 | finite Galois descent (10980–10994) | "the finite-extension case of `\cite[Proposition 6.3.8]{brinon-conrad}`" | `speiser_finrank`, `descent_finrank`, `core_dR`, `g9_deRham` (G9/) | follows (K = ℚ_p, its only use). V |
| H7 | "The two Hodge numbers of H¹_dR(A/F) are 2,2" (10996) | none | live: `TatePrints.Fontaine1982HTAbVar` (Contrib/OneProof/TatePrints/Rows.lean:92); unwired `HTAbVar.HodgeNumberH1AbVar` (Contrib/OneProof/HTAbVarScholzeDims.lean:55, "ELLIOT") | reroute of an uncited step. V |
| H8 | weights 0,0,−1,−1 → 0,−1; descent preserves them (10997–11000) | none | `core_ht`, `g9_hasHTWeights`, `deRhamComparisonHT_of_leaves` (ZInQKernel/OneProof/H/TailS.lean:730) | follows. V |
| H9 | remark: Hodge–Tate alone does not give de Rham (11003–11007) | `\cite[Chapter III, Theorem 4.1]{faltings1988}` | respected (de Rham comes from the Colmez pairing) | follows. V |

Live chain: `frozenTarget` takes `OpenAddedLeaves31` = {`fontaine1982HTAbVar`, `milneThm71Projective`,
`colmez1992DeRhamAbVarModel`}; `properModelExists_of_milne` (Contrib/OneProof/ColmezProperModel/MilneModel.lean:206),
`colmez1992DeRhamAbVar_of_model_milne`, `vpDual_of_colmezFontaine` (Contrib/OneProof/TatePrints/Glue.lean:603), then the proved G9
glue. Milne Thm 7.1 is from Milne's Storrs chapter; the manuscript's `milne-av` is the course notes.

**Integral model.** Appendix H uses no integral model. The proper model exists only for Colmez's setting.
`raynaudLNM119Normal`, `egaIV1757SmoothNormal` (the §4 moduli model, departure 16), `egaIV_9_7_7_OL` (the GR1
height comparison, tex 878–895) and `silverbergZarhinThm34` (tex 816, where the text cites SZ Thm 3.5,
Raynaud's criterion) belong to §4, not Appendix H.

### H: decomposition still needed

1. To follow the appendix at the same count (3 for 3), every piece is at main:
   `HTMerge.vpDual_of_pair (HTMerge.scholzeH1AbVar_of_old hS hH) hT : VpDualDeRhamAbVar`, over
   `hS : DeRhamScholze.ScholzeDeRhamAlg`, `hH : HTAbVar.HodgeNumberH1AbVar`, `hT : T10Etale.T10_TateDuality`.
   An add-only variant of `frozenTarget` shows the faithful wiring next to the LEAF route. Cheap. Cost: the three
   appendix-shaped statements are consequences (GLUE) today, while the live three are LEAF, so switching would
   lower the strict count by up to 3. Jack's call.
2. Narrow `ScholzeDeRhamAlg` to what the text uses (abelian varieties, i = 1), `ScholzeH1DeRhamAbVar`; split
   `T10_TateDuality` into Milne 12.1(a) over a separably closed field plus Galois equivariance in Lean (Rem. 12.5
   is stated without proof in the notes). Medium.
3. Scholze Cor. 1.8 and Thms 9.1/9.3 as separate prints need rigid-analytic spaces, absent from Mathlib. Big.
4. Keeping the live route leaves nothing in Appendix H to decompose; record departures 14–15 and get Jack's
   acceptance.

## Appendix D (tex 6783–6824): open rows behind the primary applications

| application (tex) | citation | open row at main | how |
|---|---|---|---|
| Selmer parity, Kato, BFH/Hoffstein–Luo, Waldspurger/Ramsey, CM norms and heights, duality (6786–6800) | `\cite{dd}`, `\cite{kato}`, `\cite{bfh,hl}`, `\cite{waldspurger,ramsey}`, `\cite{ccl,cst,cornutjetchev}`, `\cite{milne,nekovar}` | inside `hRC` (sections E–G above; duality as GLUE, e.g. `LocalizationDualityInput`, Contrib/CloudB3RC53/SwitchInputs/ExactSequences.lean:332) | see E–G |
| forward finiteness (6803) | `\cite{gz,kolyvagin}`; proof at 1092–1093 cites `\cite[Theorem A]{bcdt}`, `\cite[Theorem 1, pp.~4--5]{kolyvagin}` | `hRank` (Silverman AEC App. C 16.5.5) | reroute (departure 20); `KolyvaginThm1` exists |
| isogeny ratio (6805) | `\cite[proof of I.7.3]{milne}` | none by name; likely inside `hRC` (U) | — |
| height (6808) | `\cite{pan2022,javanpeykar,gr2014,fowler,cmheight,pazuki}` | `panThm104F`, `javanpeykarThm111An`, `gaudronRemondThm14GR1`, `gaudronRemondSec9LowerGR1Weak`, `egaIV_9_7_7_OL`, `fowlerProp27PrintCanonical`, `pazukiCor13Upper` | Fowler, GR Thm 1.4, Pan follow; GR lower bound and Javanpeykar depart (17, 18); Pazuki's level-2 coordinates open |
| primes (6813) | `\cite{greentao,moebius,gtz,bmor}` | no open row | — |

## Briefs, cheapest first

Ranked across all appendices; items that recur under two framings (leaf form vs. faithful route) are marked †.
All surfaced in this one pass except the SamePlace branch (11-27); a recency-corrected ranking does not move it.

**Cheap**
1. † G-1: rewire `post.address` to `AddressDensityLeafGenuineEven` (theorem exists).
2. E-9: pin N₀ to the newform level in `even_upper`.
3. F-1, F-2: `setup_of_prints` and stage_support from `stageSupport_withPreparedStagesSeparated`.
4. F-3, F-4: `admissibleOddSign_of_twist`; `VoightProp1467` with `reference_embedding_of_voight`.
5. E-6 (print split): `WaldspurgerNonvanishingPrint` without the two-power clause.
6. E-5: `appEOutputs_of_steps` as a statement refactor, so the Kato bundle is visible step by step.
7. H-1: add-only `frozenTarget` variant on the appendix's de Rham route (no count change; strict count cost if
   adopted).

**Medium**
8. † G-2/G-3: `EvenSideLeaves` over one source family (aux_factor and even_upper together); decide departure 6.
9. G-4: `KSplitPacketInputs` in place of `KSplitSeed`.
10. F-5: `pre.odd_staged` as the inputs of `oddStagedOfSamePlace`; merge the SamePlace files.
11. F-6: Jetchev–Kane and Cornut–Jetchev prints in place of `Reference.hCM`.
12. F-7: odd (and even) density models from the theta stages.
13. E-7, E-8, E-6 faithful: (H1), the Ramsey split, `LocalScalarType`.
14. H-2: narrow the Scholze leaf; split Milne 12.1(a) from its Galois equivariance.
15. D: `hRank` to `KolyvaginThm1` with BCDT if Lean-equivalent (ruling 2).

**Big**
16. E-1 to E-4: Kato's construction on genuine cohomology ((K1)–(K3), (E.3), (E.6)); every other Appendix E item
    depends on E-1. Issue #168 and rc-appE-32-fixed.md record the stops.
17. F-8, F-9: Weil's transformation law, Hecke packets on the integral model, the `ha` pin, constituent models
    with Carayol/Casselman.
18. G-5: `MatchedPacket`'s ELLIOT parts; `BudgetRealization`.
19. H-3: Scholze as printed (rigid-analytic geometry).

**For Jack:** departure 6 (seeds at every total type vs. prepared types), departures 14–15 (Colmez/Milne
7.1/Fontaine in place of Scholze and an uncited step) and H-1's strict-count cost, departure 16 (Raynaud/EGA for
uncited smooth projectivity in §4), and departure 20 (`hRank` vs. Kolyvagin with BCDT).
