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

**Update 11-28.** Three later results are folded in, in place where they change a row and in "Fold of the scan and
the type-check" at the end: the reviewer's scan of the step fields (scan report at 7e0de2e0c, base 4cf2d1088), which
had no `RC/` oleans and so read every route in the source; an independent two-skeptic check of its two serious
claims; and the type-check lane (docs/research/rcleaves-typecheck-1128.md as landed on main at 639e40a6b, with its two
review fixups; checks against oleans of the base tree b8f901a1d). Marks from these: CHECKED (a check elaborated), OPEN
(not derived, with the obstruction), UNCHECKED (read only). Since 11-29 every type-check mark here is the landed
report's (sections "Main result" and "Corrections to the scan and the plan"); where its review left a claim OPEN or
unchecked, the plan says so. Departures 21–33 extend the first-pass numbering.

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
| 5 | App E/G | `even_upper`'s level N₀ is existential (N₀ = 0 makes the families constant); the tex uses the newform level. Pinning N₀ is not neutral: at N₀ = 0 the cube clause becomes "every partitionable corank-zero d ≠ 0 is odd, squarefree and has `unitSym d`", stronger than or equal to the cube clause at any level, while bullet 2 becomes weaker or equal (both CHECKED); pinned ⇒ current is CHECKED, current ⇒ pinned OPEN, every `BinaryFamily 0` is constant (CHECKED), and the whole forms are OPEN in both directions ("neither implies the other" is UNCHECKED) (Contrib/OneProof/RC/Wiring/EvenUpper3.lean:46–52, tex 1836–1837, 1864–1869, 10114–10125) | weakening of form; pinning is not weaker |
| 6 | App G.2 | `aux_factor` asks seeds only at prepared types (`PreparedType`, Contrib/OneProof/RC/Wiring/AuxFactor3.lean:64, :95); the tex says "every (possible) total type" (2360–2366, 10131–10132). In context (2374 "every prepared total type", 10057–10058 "used for (3.3)", 10042–10046 and 10064: hk′ is a square at every place of 2Nh, root number +1) the text means the types in play, where the claim holds; read literally it fails at negative types of root number −1 (scan; the two-skeptic check found the arithmetic right and the sentences loosely quantified, not wrong). The Lean narrowing stays as a Lean restriction, because `aux_factor` quantifies over every h ≡ 1 mod 8 prime to S and leaves the class at 3 free. V | Lean restriction; loose quantifier in the tex, true as intended; not a manuscript correction |
| 7 | App G.2 | `aux_factor` and `even_upper` can be discharged with unrelated symbols (`unitSym` is free); the tex uses the same prepared sources for both | bundle, decoupled |
| 8 | App G.4 | `address` takes the ELLIOT-clause form `AddressDensityLeaf` (KSplitSeed, EvenReading, EvenFilter as clauses), not the proved route `AddressDensityLeafGenuineEven`; `KSplitSeed` is conclusion-shaped (Contrib/OneProof/RC/AddressGenuine/Assembly.lean:270–274) | bundle; a faithful route exists but is not an equivalent swap: `AddressDensityLeaf` ⇏ `AddressDensityLeafGenuineEven` ((O1) the density models' `reading` pins `Rev`; (O2) m₁ coprime to k; (O3) `GenuineEvenSource` needs `WaldspurgerNonvanishing`, `WaldspurgerCor2`, `RamseyAlgebraicModel`, none in `Prints`). The bridge genuine ⇒ current is CHECKED; the converse was not attempted |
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

Departures 14 and 15 change what is cited and need Jack's acceptance or a decomposition back to the text. Departure 6
needs neither (Lean restriction of a loosely quantified sentence). Departures 21–33, from the scan and the SamePlace
lane, are in "Fold of the scan and the type-check" at the end.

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
   consume `evenScalar32_of_kato_fixed` (Contrib/OneProof/RC/AppE32Fixed/Fixed.lean:28). The pin is stronger or equal at
   the same count (pinned ⇒ current CHECKED, current ⇒ pinned OPEN; departure 5), so as it stands it is not admissible
   as a same-count swap; owner's call.
   `evenScalar32_of_kato_fixed` and `evenScalar32_of_kato_ecurve` (Contrib/OneProof/RC/GlueSweep/EvenKato.lean:31)
   give bullet 2 from `KatoZetaLeaf`, `CMjInteger` (both outside `Prints`) and the open bundle `AppEFromKato`.
   Cheap as a statement; not a fold gain. CHECKED: pinned ⇒ current; the fixed route gives bullet 2 from its
   hypotheses; at N₀ = 0 the families are constant and the cube clause is exactly "d odd, squarefree, `unitSym d`";
   bullet 2 at any N implies it at 0, and the cube clause at 0 implies it at any N. UNCHECKED: the ecurve route's
   bullet 2 (its check gives `EvenScalar32 (Ecurve ℓ) N L` for each L with `AppEFromKato N L`, not bullet 2), and
   "neither form implies the other". OPEN: current ⇒ pinned, and the whole forms in both directions (pinned ⇒ the
   N₀ = 0 reading needs the cube clause at N₀ ℓ ⇒ at 0; the converse needs bullet 2 at 0 ⇒ at N₀ ℓ).

## Appendix F (tex 8206–9980)

Corrections to gap-map §1: `SamePlaceData` (Contrib/OneProof/RC/GoodRowWire/SamePlace.lean:36) and `oddStagedOfSamePlace`
(Contrib/OneProof/RC/GoodRowWire/Assembly.lean:83) are on main; the unmerged SamePlace branch adds the files that fill its four fields. The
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
2. stage_support from `stageSupport_withPreparedStagesSeparated` at S' = S ∪ primes(h_*); the two updates
   touch disjoint fields (`jgen`, `jrc` vs `S`, `hstar`, `prepared`, stages): install the separated support before
   `ParamInputs` and add the stages after `withParamIndices` (by field reading, UNCHECKED). `hdisj` needs
   S0 ℓ ⊆ primes(2N), a GLUE fact with no Lean lemma found. Cheap.
3. `theorem admissibleOddSign_of_twist (hw : RootNumber (Ecurve ℓ) (-1)) (hp : AdmissiblePrepared D) :
   AdmissibleOddSign D` (8577–8588). Cheap.
4. `VoightProp1467` and `reference_embedding_of_voight`. Cheap.
5. Change `pre.odd_staged` to the inputs of `oddStagedOfSamePlace` (fixing data := `withParamIndices a`); merge
   the files of the SamePlace branch. Medium.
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
| G.2 `ex:app-rough-companion` (10056–10149), (F.1)–(F.3) | aux_factor, even_upper | leaf forms assume the seeds, (3.3a) at units and the cubes; `evenUpper33b_of_RC11Inputs` (Contrib/OneProof/RC/Wiring/EvenUpper3.lean:56); faithful route `auxFactorInputs_of_compatible_partition`, `rc11Inputs_of_sourceFamily`, `units33a_of_sourceFamily` (Contrib/OneProof/RC/EvenUpperCubes/Application.lean:180), not wired; `auxFactorInputs_of_compatible_partition` gives seeds exactly at `HasReference` types and needs `BudgetRealization` (open) and three prints outside `Prints` (composition and seed placement CHECKED; converse OPEN, obstruction `BudgetRealization`) | bundled; departures 5–7, 21. V |
| G.3 `ex:app-odd-minimum` (10152–10256), (F.4)–(F.7) | (consumes odd_staged, eq35) | `genusLowerF4_proof`, `coarseF5_proof`, `oddMinimumF6_proof`, `UnitSymbolF7` (Contrib/CloudB3RC53/AppGEndpoints/OddMinimum.lean) | follows; proved. C_H undefined in the tex, filled as C_per + 2 (recorded). V |
| G.4 `ex:app-nonempty-seeds` (10259–10506) | address | `FreshPrime`, `EvenReading`, `KSplitSeed` as ELLIOT clauses of `AddressDensityLeaf`; proved route `addressDensityLeaf_of_genuineEven`; `transported_lower_of_old_unit` (Contrib/OneProof/RC/KSplitSeed/Sieve.lean:126), `kSplitSeed_of_packets`, `MatchedPacket` (Contrib/OneProof/RC/KsplitHpacket/Packet.lean:94), `ksplit_seed` (Contrib/OneProof/RC/KSplit/Seed.lean:143) | bundled; departures 8, 13. Still ELLIOT inside `MatchedPacket`: H integrality, the trace identity, δ_B = δ_p, the Hecke formula at p′. V |
| G.5 `ex:app-odd-stabilization` (10508–10552) | address | `odd_stabilization` (Contrib/OneProof/RC/Symbols/Stabilization.lean:162) | follows; proved. V |
| G.6 `ex:app-simultaneous-address` (10554–10790) | address | `final_family_graphs`, `degree_count`, `address_general`, `one_symbol_address` (Contrib/OneProof/RC/Symbols/Address.lean) | follows; proved (Cauchy–Binet inside `assemble`, U in detail). V |
| G.7 `ex:app-final-family` (10792–10860) | address | `finiteIntersection_proof`, `RcUpperCJ`; `addressPackageStaged_of_genuine` (Contrib/OneProof/RC/AddressGenuine/Assembly.lean:462) | follows; proved from `AddressInput`. V |
| G.8 final contradiction (10862–10935) | consumes calibration, common_coordinate, base_zero, clearing_model, prim_regular | `central_upper_bound` (Contrib/OneProof/RC/Skeleton/Skeleton.lean:87), `missingAddressNode` (Contrib/OneProof/RC/Boolean/Node.lean:51), `finalRankDeductionNode_proof` (Contrib/CloudB3RC53/Assembly.lean:55) | follows; proved. Its five inputs are §§4–5 work. V |

### G: decomposition still needed

1. Rewire `post.address` to `¬ W.OddEmptyUnit → AddressDensityLeafGenuineEven W` (theorem exists). Removes
   FreshPrime, EvenFilter, EvenReading and the free `Rev`; adds `Sold`, `S`, `C`, `hk`, `G : GenuineEvenSource`,
   m₁-primes ⊆ Sold, Sold ∤ k, three support inclusions and `C.Lstar = W.Lstar`. The bridge is genuine ⇒ current;
   the converse is blocked by (O1)–(O3) (departure 8), so this is stronger or equal at the same count: an add-only
   variant, or the owner's call. The bridge composition is CHECKED, given `CompanionLeaf W` and the branch.
2. Rewire `pre.aux_factor` to `auxFactorInputs_of_compatible_partition` with an explicit `SourceFamily` and
   `BudgetRealization`; seeds then come from `EvenSource.attained`, at `HasReference` types only, which is enough
   (departure 6). Cheap (rewire), but `BudgetRealization` is a recorded stop.
3. One structure for the even side over a shared source family (departure 7):
   ```
   structure EvenSideLeaves {ℓ} (W : WData ℓ) (hS : SupportSpec W) : Prop where
     src : ∃ (C : Even.CentralNormalization (Ecurve ℓ)) (P : AuxInputs.SourceFamily W C),
       C.Lstar = W.Lstar ∧ (∀ τ h B, (P τ h).BudgetRealization hS B) ∧
       Even.AppEOutputs (Ecurve ℓ) (N₀ ℓ) C ∧
       W.Partitionable = AuxInputs.partitionCertificate W hS (symbolFamily P hS)
   ```
   consumed by `auxFactorInputs_of_compatible_partition` and `evenUpper33b_of_sourceFamily`. The last conjunct must
   be an equality: with it both consumers conclude for `withPartitionCertificate W …` (CHECKED); `aux_factor` uses
   the forward inclusion and `even_upper` the reverse one (`∀ d, W.Partitionable d → partitionCertificate … d`),
   which alone gives `EvenUpperRC11Inputs W` (CHECKED); that it is the weakest conjunct that works is not checked.
   The forward-only form of the first draft does not elaborate, so that implication is OPEN on the `RC/`
   declarations; the scan's refutation holds for its abstract restatement only (departure 21).
   Medium.
4. Replace `KSplitSeed` by packet inputs: `KSplitPacketInputs D G` (a subring O with odd denominators, the
   old-unit premises of `transported_lower_of_old_unit`, (O.11) integrality, a `MatchedPacket` at each split p)
   and `theorem kSplitSeed_of_packetInputs : KSplitPacketInputs D G → KSplitSeed W D (RevGen S G.r)` by
   `kSplitSeed_of_packets`; `KSplitPacketInputs D G` must bind `∃ (O : Subring ℂ) (B : ℕ)`, and is usable only
   inside the item-1 genuine form. The old-source premise `hlow` follows from G.2's `EvenSource` of k's type only if
   |k| is a unit of that source; the text chooses k as a unit (2598, 10260, 10312–10314), `CompanionLeaf` does not
   (departures 22–23). Medium.
5. Discharge `MatchedPacket`'s ELLIOT parts (Contrib/OneProof/RC/KsplitHpacket/Determinant.lean and the trace identity). Big.
6. Optional: Selmer over K and the sum-and-difference identity (departure 13). Big.
7. `companion`: full route in the tree, `exists_companion` (Contrib/CloudB3RC53/Companion/Leaf.lean:79) with
   `companionLeaf_of` (:116); the support conjunct is data. Cheap for the route; medium to add the text's unit
   condition on k (departure 23), which `address` needs at the same k. CHECKED for data with `kfin := k`, the
   same h_* and primes(k) ⊆ `W.S`; since `exists_companion`'s k avoids its base support, `W.S` must be enlarged
   after k is chosen.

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
1. G-7: `companion` from `exists_companion` and `companionLeaf_of` (route in the tree; unit-k condition medium).
2. † G-1 and E-9 moved: G-1 is stronger or equal and E-9's pin is not weaker at the same count (converses OPEN),
   so add-only variants or the owner's call.
3. F-1, F-2: `setup_of_prints` and stage_support from `stageSupport_withPreparedStagesSeparated`.
4. F-3, F-4: `admissibleOddSign_of_twist`; `VoightProp1467` with `reference_embedding_of_voight`.
5. E-6 (print split): `WaldspurgerNonvanishingPrint` without the two-power clause.
6. E-5: `appEOutputs_of_steps` as a statement refactor, so the Kato bundle is visible step by step.
7. H-1: add-only `frozenTarget` variant on the appendix's de Rham route (no count change; strict count cost if
   adopted).

**Medium**
8. † G-2/G-3: `EvenSideLeaves` over one source family (aux_factor and even_upper together), with the equality conjunct.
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

**For Jack:** departures 14–15 (Colmez/Milne
7.1/Fontaine in place of Scholze and an uncited step) and H-1's strict-count cost, departure 16 (Raynaud/EGA for
uncited smooth projectivity in §4), departure 20 (`hRank` vs. Kolyvagin with BCDT), G-1 and E-9 (stronger at the same count), departure 23 (k
not a unit of the even symbol) and departure 33 (`frobenius_sq` by an unprinted route). Departure 6 no longer needs
a ruling.

# Second pass: the six main-text fields (§§7.3, 8, 9)

Same base, marks and format. Three readers took §8 (calibration, common_coordinate, base_zero), §7.3 with
§9.1–9.4 (eq35, prim_regular) and §8.3–8.4 with §9.5–9.6 (clearing_model). They read the Lean at 4cf2d1088 with
`git show`/`git grep`. The Lean cells are static readings, except where a cell carries CHECKED, OPEN or UNCHECKED: those marks are
the landed type-check report's (639e40a6b). The reviewer's scan and type-check lane of these fields are folded in at
the end, with their marks. Spot-checks:
the two `CalibrationInputsP` structures (Contrib/OneProof/RC/Wiring/CalPointBlockZ.lean:398, Contrib/OneProof/RC/Wiring/CalibrationPrints.lean:405); tex 4345 "The
conductor-one height formula" (uncited); Milne I.2.8 only at 4547; no Iwasawa citation; tex 3866 "permits $a=0$";
`clearingInputsG3Q2_of_zero` (Contrib/OneProof/RC/Wiring/ClearingFullNonVacuity.lean:79); `PrimRegularityInputsILP` (Contrib/OneProof/RC/Wiring/InnerLimitAddressPin.lean:612);
`eq35Target_of_inputsARP` (Contrib/OneProof/RC/Wiring/GenuineEq35ILP.lean:173); `regularityInputsActual_iff` (Contrib/OneProof/RC/CoefModules/Collapse.lean:307);
tex 5070 `\cite[6.3.3--6.3.4]{nekovar}`; tex 4922–4923 restricts the base clause to full corank one.

## Second pass: where the Lean departs from §§7.3, 8, 9

| # | field | departure | kind |
|---|---|---|---|
| S1 | calibration | `CalibrationModelH` (Contrib/OneProof/RC/Wiring/CalibrationLeaf3.lean:102) takes per-address data tied to nothing genuine: Ш and torsion orders, periods, pullbacks, the Milne identity `hmilne`, the moving prime, and an existential Kummer model whose `hK`/`hDW` amount to the pre-Milne valuation formula; Lemma `ex:arith-central-specialization` (3895–3986) has no object on the wired route | bundle, conclusion-shaped |
| S2 | calibration | the moving-prime fields `rmov amov chimov Bexp cE` are free, not the family character of Prop `ex:arith-moving-character` (3500) | decoupled |
| S3 | calibration | the unwired Lit/R/Z/P routes replace the uncited step at 4007–4018 by nine `CalibrationBookProps` (Contrib/OneProof/RC/Wiring/CalibrationLeafLit.lean:110), three of them not printed in the tex (Milne I.2.1 last sentence, I.4.15; Nekovář 5.4.1) | reroute if wired; for Jack |
| S4 | calibration | `hA1` (connected special fibre of the Weil restriction, 4128–4130, uncited) and `hcancel` are fields | bundle |
| S5 | common_coordinate | `CommonCoordinateInputsNF` (Contrib/OneProof/RC/Wiring/CommonCoordinate9.lean:39) is (4.7) plus ε_x = 1 on empty families plus u_prim ∈ F; `NaturalStep` and the coefficient datum `C : TateCoef` are existential, while the text fixes K = ℚ(√k) | conclusion-shaped |
| S6 | common_coordinate | the unwired GenuineS route adds `MilneADT_I_2_8` and `IwasawaGenerators`; the tex cites Milne I.2.8 only at 4547 (§9.1) and Iwasawa nowhere | reroute of an uncited step if wired; for Jack |
| S7 | common_coordinate | `exists_genuineFamilyMovingCharacter` (Contrib/CloudB3E1RingClass/CurveData.lean:157) takes all of `RCSteps D` but uses only `St.companion`, so as stated it cannot discharge a leaf without circularity | form |
| S8 | base_zero | `BaseZeroCoreText` (Contrib/OneProof/RC/Wiring/BaseZeroText.lean): `CU` is a matrix window, `cz` is independent of z, `ψ` is an arbitrary chain map, `central` is abstract; for torsion P the core is the conclusion (Contrib/OneProof/RC/Wiring/Leaves.lean:562–573); the Smith/semicontinuity step (4353–4361) is bypassed (the two-term `Dm` is an input) | conclusion-shaped |
| S9 | base_zero | the uncited conductor-one height formula (4345) is supplied by `CSTThm11Split` (Cai–Shu–Tian 1.1, which the tex cites at 2428 and 8269) with a GLUE Artin factorization | reroute of an uncited step (benign) |
| S10 | base_zero | `baseZeroInputsCST_of_leaf` (Contrib/OneProof/RC/BaseZeroAssembly/Assembly.lean:171) also consumes `HeightOneTarget` at x = 0, so base_zero depends on prim_regular, which the lemma does not need | coupling (read from `baseZeroInputsCST_of_leaf`'s signature); closes under R6 (CHECKED, c02h) |
| S11 | eq35 | eq35 picks `uprim` existentially and carries its own (4.6) at every rough companion (h, k′); `post.calibration` asks (4.6) again, only at (h_x, k) for `D.uPrim`. (4.6) at the varying companions is open inside eq35 | bundle; asked twice; for Jack |
| S12 | eq35 | `RetainedOuterModels` (Contrib/RC53Assist/OuterRealization/RetainedClass.lean:450) are existential; `IsGenuineTwoTermModel` (:749) asks for some genuine Selmer datum not tied to the instance; each step's `SelmerNonquadStep` (Contrib/CloudB3RC53/SwitchInputs/Plug.lean:407) is met by finite models (Contrib/OneProof/RC/Wiring/Leaves.lean:355–362) | existential family |
| S13 | eq35 | the (5.1) cap clause `T.nOf l ≤ eq51Cap ℓ A l.length` is never used ("the size bound is not used", Contrib/OneProof/RC/Wiring/GenuineEq35H.lean:88–92); the proved `residualRankCounts_genuine` (Contrib/CloudB3RC53/Mattuck/ResidualGenuine.lean:54) is not wired | dead clause |
| S14 | eq35, prim_regular | both consumers read only u ∈ Λ[1/2]; given one genuine `[k →0 k]` fibre per 𝔭 each field is equivalent to that conclusion (Contrib/OneProof/RC/Wiring/Leaves.lean:135–140; `regularityInputsGPK_iff_of_unitFibre`); Φ is existential and each `model c` arbitrary | conclusion-shaped CHECKED under `E` (the unformalized collapse condition): `RegularityInputsHPK u ↔ u ∈ Λ[1/2]`, `PrimRegularityInputsHPK ↔ PrimRegularityInputs`, `Eq35InputsGenuineABoundedR ↔ …RL` |
| S15 | prim_regular | vacuity trap: tied to the finite-level modules, every fibre is zero (`regularityInputsActual_iff : … ↔ u = 0`); the text's complex (4979) is the Λ-adic inner limit of Lemma 9.1 at 𝔭. Faithful-pin variants exist and are unwired: `PrimRegularityInputsILP`, `Eq35InputsGenuineABoundedRP` (Contrib/OneProof/RC/Wiring/GenuineEq35ILP.lean:69), also `…ILG`, `…ILA` | trap; unwired variants Refined (CHECKED): tied to 2-power-torsion actual fibres, the two forms checked collapse to u = 0: `GenuineSwitchData` (`regularityInputsActual_iff`) and the current HPK form's `HomologySwitchDataPK` (`regularityInputsHPKActual_iff`); the wired HPK field is not tied, and is target-shaped under `E`. ILP with u ≠ 0 gives, at every odd height-one 𝔭, some retained limit L over some elliptic curve and number field with H¹(L.finiteFibre 𝔭) ≠ 0, untied to ILP's own witness (CHECKED); for ILP's own pinned L this is OPEN (c02d's pinned form); whether ILP forces u = 0 is OPEN (missing: the Λ-adic fibre cohomology) |
| S16 | prim_regular | the x = 0 clause asserts regularity at the base of every final family; the text asserts it only at "the unknown full-corank-one base" (4922–4923, 5196–5199) | scope: the x = 0 clause ranges over every final family (CHECKED, c02f); resolved by R6, which the lead ruled in (below) |
| S17 | eq35 | Nekovář 6.3.3–6.3.4 (4896, 5070) is never stated; U = U^⊥ enters per step as GLUE `LocalizationDualityInput` (Contrib/CloudB3RC53/SwitchInputs/ExactSequences.lean:336) or field `hU`; rank-two detection as `hdet`/`DetectingPrime`; the proved detection and Chebotarev pieces are unwired | bundle |
| S18 | clearing_model | `clearingInputsG3_of_G3Q2` drops `below`, `lies`, `two`, `hqq`: the two-place data is inert; `hdet` is generic (d_q ≤ 4), so det Ā_q = t⁴/(1+t)² is never derived | bundle |
| S19 | clearing_model | `Identification3.Mf`, `Δf` are free, so the family-Selmer clause holds for any complex; K is existential and `dK hK cE tK` are free naturals | conclusion-shaped |
| S20 | clearing_model | `FullCore.budget : BudgetInputsAt` takes the (5.7) bound and (5.7d) on abstract modules; the proved `budget_57`, `moving_J_length_le`, `det_valuation_stable`, `total_rank_budget_of_singular_disks` are off-route | bundle; proved steps unwired |
| S21 | clearing_model | `z`, `lam`, `η` are free; `OrigCoordLink3` is the definition of ũ and holds with ũ = 0 (`clearingInputsG3Q2_of_zero`); λ is not tied to PD(−, j⁻¹c(z)), η is not the universal correction | conclusion-shaped |
| S22 | clearing_model | three printed citations drop out of the deduction: `\cite[Proposition 7.8.8(ii)]{nekovar}` (3483; the print `NekovarProp788ii` is used only in the unconsumed `support_qis`), `\cite[5.1.1--5.1.6 and 6.3.4]{nekovar}` (5276; no counterpart), `\cite[Sections 6.2.5--6.2.8 and Theorem 6.3.4]{nekovar}` (3833; only a hypothesis of the unwired `PairedFunctionalIntegral`) | citations carry no weight |
| S23 | all six | demanded in Branch 1 too (Contrib/OneProof/RC/Skeleton/Steps.lean:36–40) | scope |
| S24 | base_zero / hprimId (scan departure 28) | `hprimId : IsTExpansion uprim (D.uPrim Fam 0)` (BaseZeroText.lean:133): its regularity at (t) follows from `central`, `hu` and `SelmerCorankOneOverK` (`coord_regular` ∘ `hcentral_of_selmer`, CHECKED), so it adds only the interface identification of `D.uPrim Fam 0` with the t-expansion of `uprim`, as the text's "for the same coordinates" (4334–4335) | definition (interface identification) |

## §8.5 calibration: Prop `ex:arith-central-calibration`, (4.6) (3987–4141)

| step (tex) | citation as printed | Lean at main (static) | mark |
|---|---|---|---|
| H¹_tors = E(K)[2^∞], Selmer sequence, self-duality, ranks (4007–4018) | none | wired: inside `hK`; unwired `calibrationShape_of_literature` (Contrib/OneProof/RC/Wiring/CalibrationLeafLit.lean:203) | V |
| rank one and finite Ш at known simple zeros (4020–4021) | `Lemma~\ref{lem:forward-rank}` (proof: `\cite[Theorem A]{bcdt}`, `\cite[Theorem 1, pp.~4--5]{kolyvagin}`, 1091–1094) | `Prints.kolyvagin : KolyvaginThm1Printed` (Contrib/CloudB3RC53/Prints.lean:82); `shaA` free | V |
| sum/difference isogenies, regulator ratio (4022–4024, 4082–4090) | none | `regulator_inputs_sumDiff` (Contrib/OneProof/RC/Height/Discharge.lean:67), proved | V |
| isogeny identity (4025–4029, 4106–4112) | `\cite[proof of I.7.3, (7.3.1)]{milne}` | `Central.MilneIsogenyInvariance` (Contrib/OneProof/RC/Central/Calibration.lean:81) as per-address field `hmilne` | V |
| active split places, −4 (4032–4036) | none | existential `Bact`, `hact`; `hvprim_of_model_and_local_blocks` (Contrib/CloudB3RC53/Calibration/CentralBlocks.lean:103) | V |
| moving prime lengths cancel (4066–4075) | Prop `ex:arith-moving-character` | free fields (S2); `movingFields_of_nondiv` (Contrib/CloudB3RC53/Calibration/MovingFields.lean:28) | V |
| periods ab = 4 (4090–4104) | none | fields `aPull bPull hab gam kap hcv`; `padicValRat_period_ratio` (Contrib/OneProof/RC/Central/Calibration.lean:272) | V |
| Φ(E₀^(k)) ≅ Ẽ₀[2] (4116–4127) | `\cite[Theorem~5.3 and Remark~5.4.1, pp.~299--300]{edixhoven}` | `EdixhovenComponentNumberIso` (Contrib/CloudB3RC53/Calibration/EdixhovenModel.lean:198), "PRINT as GLUE" | V |
| connected fibre, c_p(𝒜) = 1 (4128–4130) | none | field `hA1` (S4) | V |
| assembly (4136–4141) | none | `calibration_46` (Contrib/OneProof/RC/Central/Calibration.lean:360), `calibrationTarget_of_H` (Contrib/OneProof/RC/Wiring/CalibrationLeaf3.lean:368) | V |

The feeding Lemma `ex:arith-central-specialization` (3895–3986) follows on an unwired point-half route:
`InnerLimit45Base` (Contrib/OneProof/RC/BaseZeroLimit/Boundary.lean:108) for (4.5) from "Cai--Chen--Liu, Theorem 2.15 \cite{ccl}"
(2918); `centralClassFunctional` and its two valuations (Contrib/OneProof/RC/Wiring/CalPointKmIdent.lean:103–121);
`actualPointData` (Contrib/CloudB3E1RingClass/CalPointActual.lean:143). Its specialization over A = Λ_(t) (3926–3945) has
no Lean counterpart.

## §8.5 common_coordinate: Lemma `ex:arith-common-coordinate`, (4.7) (4142–4328)

| step (tex) | citation as printed | Lean at main (static) | mark |
|---|---|---|---|
| β_R(v,iw) = β_P(jv,w) (4159–4167) | `\cite[Sections 6.4.1--6.4.3]{nekovar}` | `pairedFunctional_natural` (Contrib/CloudB3RC53/CommonCoordinate/Naturality.lean:136) for an abstract pairing; inside existential `NaturalStep` | V |
| z_R = e_q i(z_P) (4168–4177) | (4.1), `\cite{ccl}` | point-factor conjunct of `NaturalStep` | V |
| δ_q = q⁴ l_q (4178–4182) | none | `frobeniusTrace_proved` (Contrib/OneProof/RC/Wiring/CommonCoordinate9.lean:30) | V |
| (4.7) from the support triangle (4183–4187) | `\cite[Proposition 7.8.8(ii)]{nekovar}` (3483) | `CommonCoordinateTrianglesLF.hstep` (Contrib/OneProof/RC/Wiring/CommonCoordinate6.lean:51) | V |
| ε_q ∈ Λ^×; e_q a unit; integral η; ũ_x = ε_x u_prim,x (4188–4231) | none | `LamUnitF` (existential); `resG_eU_mul`, `residual_l_eq_e_sq`, `eval_etaU`, proved | V |
| one moving character for all of Q (4232–4280) | Props `ex:app-final-family`, `ex:arith-moving-character`; Lemma `ex:limits-inner-limit` | `GenuineFamilyMovingCharacter` (Contrib/OneProof/RC/Wiring/InnerLimitFamilyPinGenuine.lean:77), GenuineS only | V |
| independence of the Frobenius lift (4282–4310) | none | `correctionFactor_lift_independent`, `etaU_lift_independent`, proved | V |

## §8.5 base_zero: Lemma `ex:arith-base-zero` (4330–4376)

| step (tex) | citation as printed | Lean at main (static) | mark |
|---|---|---|---|
| finite free primitive complex, integral functional (4338–4343) | Prop `ex:arith-paired-functional` (proof: `\cite[Sections 6.2.5--6.2.8 and Theorem 6.3.4]{nekovar}`, 3833) | abstract fields of `BaseZeroCoreText` | V |
| L′(E/K,1) = 0 makes the point torsion (4344–4346) | none | `HeegnerDataSqrt` (Contrib/OneProof/RC/Wiring/Height.lean:82), `hheight_of_CST` (Contrib/OneProof/RC/Height/BaseZeroCST.lean:120), `CSTThm11Split` (S9) | V |
| (4.5) makes z₀ = 0 (4346–4348) | none | `limit : InnerLimit45Base`; conclusion-shaped (`nonempty_innerLimit45Base_iff`, Contrib/OneProof/RC/BaseZeroLimit/NonVacuity.lean:371) | V |
| central dimensions (1,1) (4350–4352) | none | `CentralSelmerComparison` (Contrib/OneProof/RC/BaseZeroLimit/Central.lean:80) | V |
| Smith reduction, semicontinuity (4353–4361) | none | none on the leaf; `baseZeroEndToEnd` (Contrib/CloudB3RC53/BaseZeroEndToEnd/EndToEnd.lean:270) starts from the two-term form; not covered by the type-check | V |
| u_prim,0(0) = 0; ũ₀ = ε₀ u_prim,0 (4363–4373) | Lemma `ex:arith-common-coordinate` | `baseZeroTarget_of_leaves` (Contrib/OneProof/RC/BaseZeroAssembly/Assembly.lean:191); the regularity's local argument (tex 4362–4369) CHECKED from the given two-term `Dm` (`coord_regular`, c05); the vanishing (from (4.5) and the height formula) not rechecked | V |

## §7.3 and §9.1–9.4: eq35 and prim_regular

`pre.eq35 : Eq35InputsGenuineABoundedR` (Contrib/OneProof/RC/Wiring/GenuineEq35R.lean:91) has one consumer, `eq35Target_of_inputsAR`
(:151). `post.prim_regular : PrimRegularityInputsHPK` (Contrib/OneProof/RC/Wiring/GenuineSwitchHPK.lean:237) has two, which read
only u_prim ∈ Λ[1/2]. §9's citations: Milne I.4.10/I.5.1 (4526), I.2.3/I.2.8 (4547), Nekovář 7.8.8(ii) (4616),
6.3.3–6.3.4 (4896, 5070); §7.3: CST Thm 1.1 (2428); Chebotarev uncited (4755, 4809, 5108).

| item (tex) | citation | Lean at main (static) | how |
|---|---|---|---|
| (3.5), Prop `ex:sec7-genus-lower` (2418–2459) | `\cite[Theorem 1.1]{cst}` for (3.4); forward references for (3.5) | `Eq35Target` (Contrib/OneProof/RC/Wiring/Data.lean:200); `eq35_of_eq55_eq46_absorbed` (Contrib/OneProof/RC/Uniform/LambdaHalf.lean:526) | follows; (4.6) bundled (S11). V |
| Lemma `ex:limits-inner-limit` (4391–4451) | none | `exists_finiteFreeModel`, `ex_limits_inner_limit_*` (RC/Limits/), all proved | proved, not used by the live fields. V |
| Lemma `ex:limits-residual-bound`, (5.1) (4453–4648) | `\cite[I.4.10 and I.5.1]{milne}`, `\cite[I.2.3 and I.2.8]{milne}`, `\cite[Proposition 7.8.8(ii)]{nekovar}` | prints with the printed numbering (Contrib/CloudB3RC53/RankCounts/GlobalPrints.lean:107, 127; Contrib/OneProof/RC/Limits/LocalPrints.lean:72, 94; `NekovarProp788ii`); `residualRankCounts_genuine` | follows, unwired (S13). V |
| Lemma `ex:limits-outer-evaluation`, (5.2)–(5.3) (4651–4745) | none | `OInf` DVR (Contrib/OneProof/RC/Limits/OuterDVR.lean:134), `ex_limits_outer_evaluation_*`; the residual Selmer comparison (4695–4704) not formalized | proved, unwired. V |
| Lemma `ex:limits-kernel-detection`, (5.4) (4748–4831) | none (Chebotarev uncited) | `coboundary_of_vanishes_on_kernel` (Contrib/OneProof/RC/Uniform/KernelDetection.lean:186), `exists_newPrime_frob` (Contrib/OneProof/RC/Uniform/ChebotarevRealization.lean:195), `exactChebotarevRealization_stage` | proved; bundled as `DetectingPrime`/`hdet` (S17). V |
| Lemma `ex:limits-derivative-switch` (4834–4908) | `\cite[Sections 6.3.3--6.3.4]{nekovar}` | GLUE `LocalizationDualityInput`; `relaxed_image_eq_span`, `switch_new_H1_spanned` (Contrib/OneProof/RC/Uniform/Switch.lean) | algebra proved; duality per step (S17). V |
| Prop `ex:limits-uniform-lower-bound`, (5.5) and height-one regularity (4909–5202) | Lemma 9.3, `\cite[6.3.3--6.3.4]{nekovar}` (5070), Props `ex:arith-finite-heegner`, `ex:arith-paired-functional` | `uniform_lower_bound_of_switchProcess` (Contrib/OneProof/RC/Uniform/OuterContradiction.lean:249), `exists_primitiveKernelVector`, `regular_of_homologyPK`, `mem_range_lambdaHalf_iff_forall_height_one`; under `E` the regularity clauses are equivalent to u ∈ Λ[1/2] (CHECKED, c01); the x = 0 clause ranges over every final family (CHECKED, c02f) | follows; models existential (S12, S14); base scope (S16). V |

## §§8.3–8.4, 9.5–9.6 clearing_model: (5.6)–(5.9) (5208–5645)

`PostLeaves.clearing_model : ClearingInputsG3Q2` (Contrib/OneProof/RC/Wiring/ClearingFull.lean:80). Citations: one in §9.5 (5276), one
in the field's part of §8.3 (3483), one in §8.4 (3833); §9.6 none.

| item (tex) | citation | Lean at main (static) | how |
|---|---|---|---|
| §8.3 support comparisons (3470–3499) | `\cite[Proposition 7.8.8(ii)]{nekovar}` | tame model and full condition proved (Contrib/CloudB3RC53/ClearingComplex/FullConditionTame.lean, Contrib/CloudB3RC53/ClearingComplex/FullConditionSelmer.lean); `NekovarProp788ii`, `Identification3.support_qis` | proved or printed, none consumed (S22). V |
| Lemma `ex:limits-fixed-field-budget`, (5.6), (5.7a)–(5.7d), (5.7), (5.8) (5208–5485) | `\cite[5.1.1--5.1.6 and 6.3.4]{nekovar}` (5276) | `sum_dims_57a` (Contrib/OneProof/RC/Determinant/BudgetLength.lean:371), `budget_57` (Contrib/OneProof/RC/Determinant/Budget.lean:166), unwired; `budget_rank`; (5.8) `newLocal_family_pole_genuine` (Contrib/OneProof/RC/Determinant/Genuine.lean:65), proved; the lift (5394–5430) as ELLIOT fields | order followed; cohomology bundled (S18–S20). V |
| Prop `ex:arith-paired-functional`, Def `ex:arith-coordinate`, η (3705–3892, 4210–4224) | `\cite[Sections 6.2.5--6.2.8 and Theorem 6.3.4]{nekovar}` (3833) | `pairedFunctional` (Contrib/CloudB3RC53/PairedFunctional/ConeInverse.lean:144), `pairedFunctionalIntegral_proof`, unwired; a = 0 literal in `coordLink_of_orig3`; η free | rerouted by omission (S21). V |
| Prop `ex:limits-fixed-field-clearing`, (5.9) (5487–5645) | none | `coordComputation_km` (Contrib/CloudB3RC53/ClearingComplex/CoordE1b.lean:212), `fixed_field_clearing` (Contrib/OneProof/RC/Determinant/Output.lean:139), `clearingTarget_of_G3Q2` (Contrib/OneProof/RC/Wiring/ClearingFull.lean:111); generic patterns (Contrib/CloudB3RC53/ClearingComplex/Patterns.lean:30–35) replace central specialization (uncited step) | algebra proved; only open input `OrigCoordLink3`. V |

## Second pass: decomposition still needed

calibration
- B1. Rewire to `CalPoint.CalibrationInputsP W.toRCData` through `CalibrationInputsZ.toH` (Contrib/OneProof/RC/Wiring/KmIdentPinned.lean:546). Cheap; brings in S3, so after Jack's ruling.
- B2. `theorem calPointInputs_of_actual (A : ActualPointInputs ℓ k G hcurve hdiv) (B : CalibrationBookProps) : KummerPointInputs B …` from `actualKummerPointInputs` (Contrib/CloudB3E1RingClass/CalPointActual.lean:303). Medium.
- B3. `theorem moving_of_genuine (G : GenuineFamilyMovingCharacter K ℓ F.Q) (i : ℕ) : ∃ (cE Bexp : ℕ) (χ : ℤ), (χ = 1 ∨ χ = -1) ∧ (2:ℤ)^Bexp ∣ (G.r i : ℤ) - 1 ∧ ¬ (2:ℤ)^(cE+1) ∣ apE ℓ (G.r i) - 2*χ ∧ cE + 1 ≤ Bexp`, then `rmov := G.r i`. Medium.
- B4–B6. `hmilne` over a genuine Weil restriction with Ш over K; `hA1` from a Néron-model statement (needs a source); `hDW` through Nekovář 7.8.8(ii). Big.

common_coordinate
- C1. Rewire to `CommonCoordinateInputsGenuineS W.toRCData` (Contrib/OneProof/RC/Wiring/CommonCoordinate19Leaf.lean:74). Cheap; brings in S6.
- C2. `exists_genuineFamilyMovingCharacter'` with `(hc : CompanionTarget D) (hodd : ¬ D.OddEmptyUnit)` in place of `RCSteps D` (S7). Cheap.
- C3. Pin `∃ C : TateCoef (Ecurve ℓ), Nonempty (C.K ≃ₐ[ℚ] QuadraticField D.kfin) ∧ …`. Cheap to medium.
- C4. `hstep` through the genuine pairing (`PlaceRetentionG.pairedFunctional_natural`, `NaturalStepG`). Medium.

base_zero
- D1. `theorem twoTerm_of_finiteFree {A} [CommRing A] [IsDiscreteValuationRing A] (C : CochainComplex (ModuleCat A) ℤ) (hfree) (hdim : central dimensions (1,1)) : generically acyclic ∨ ∃ m Dm, C ≃ [A^{m+1} →Dm A^{m+1}] ⊕ unit disks`. Medium.
- D2. `cz` from the conjugate transport of z, `ψ` from the comparison of Prop `ex:arith-paired-functional`. Big.
- D3. Drop or document the `HeightOneTarget` use (S10). Cheap.

eq35 and prim_regular
- R1. `prim_regular : PrimRegularityInputsILP W.toRCData`, consumed by `primRegularityInputs_of_ILP` and `heightOneTarget_of_ILP` (Contrib/OneProof/RC/Wiring/InnerLimitAddressPin.lean:626, 630). Consumers CHECKED; ILP ⇒ PRI and, under `E`, ILP ⇒ HPK CHECKED; HPK ⇒ ILP OPEN even under `E` (needs R10). At least as strong as the current field relative to `E`, so not admissible as a same-count swap as it stands; it becomes admissible once HPK ⇒ ILP is proved (PRI ⇒ ILP, R10, suffices; nothing checked makes `E` necessary). Add-only until then.
- R2. `eq35 : Eq35InputsGenuineABoundedRP W`, consumed by `eq35Target_of_inputsARP`. As R1 through RL: RP ⇒ RL CHECKED, R ⇔ RL under `E`, RL ⇒ RP OPEN. Add-only as it stands; a same-count swap once R ⇒ RP is proved (RL ⇒ RP suffices).
- R3. One (4.6) for every ring instance, `Calib46At W uprimOf C₀`, with `post.calibration` its restriction to (h_x, k) (S11). Medium; Jack's call.
- R4. `uprimOf i := (Dfin i).stage.u` from a `MovingRetainedLimit` of `AddressMovingFamily ℓ i.h W`. Medium.
- R5. Drop the unused (5.1) cap (cheap) or derive it from `residualRankCounts_genuine` (medium).
- R6. Add the full-corank-one hypothesis `SelmerCorankOneOverK ℓ D.kfin` to the x = 0 clause (S16). CHECKED weaker; base_zero closes, and `RCSteps.height_one` and `RCSteps.clearing` close once they take that premise, which the skeleton has where it uses them (Contrib/OneProof/RC/Skeleton/Skeleton.lean:152). The lead (11-28): "I've ruled R6 in, as the most faithful form (tex 4922-4923, 5196-5199); a lane will implement it." Cheap.
- R7. State `Nekovar633_634` and prove `localizationDualityInput_of_nekovar`. Medium.
- R8. `detectingPrimeExists_of_kernel` from the proved detection pieces plus the bridge to genuine cohomology. Medium to big.
- R9. Outer models from the inner limit and (5.3), with homology-level steps. Big.
- R10. Genuine realizations of the ILP pin's finite fibres at every odd height-one 𝔭. Big.

clearing_model
- K1. `theorem budgetInputsAt_of_57 (h57a : ∀ n, finrank k (HC n) = ![2,dK,dK,2] n) (hQ : ∑ n, finrank k (HQ n) ≤ 8) (hmodel …) (hcE : v₂(r+1−a_i) ≤ cE) … : BudgetInputsAt B fr dK hK cE tK` from the proved budget lemmas. Cheap; still abstract in C_K.
- K2. `theorem Identification3Q2.det_pair (M) (q) (hscal) : ∏ v over q, (M.A v).det ≡ t⁴/(1+t)² mod 2`, deriving `dq` (S18). Medium.
- K3. Pin K to the companion field and `dK hK tK cE` to Sel₂(E/K), E(K)[2^∞], H²(C_K)_tors and the moving-character constant. Big (Selmer over K undefined).
- K4. A genuine family coefficient module and local conditions (S19). Big.
- K5. `budget_of_support (h788 : NekovarProp788ii K) (hdual : NekovarSelfDuality516 K …)`, so that 3483 and 5276 enter the closure. Big.
- K6. Port the provenance of z, λ, η (`origCoordLink_of_actual_dictionary`, Contrib/RC53Assist/CoordProvenance/CohomologyLift.lean:452) from `Identification2G` to `Identification3`. Medium for the port; big for the genuine class.

## Second pass: briefs, cheapest first

**Add-only, not swaps:** R1 and R2 (the faithful-pin variants). The type-check lane found each at least as strong
as the current field relative to `E`, with equivalence OPEN, so the 11-24 fold rule rules them out as swaps at the
same count. **Cheap:** R6 (ruled in; a lane implements it); C2; C1 and B1 (after Jack on S3, S6);
K1; R5-drop; D3; C3; fix the doubled `CalibrationInputsP`/`CalibrationInputsR` names.
**Medium:** R3–R4 (one (4.6), shared u_prim); B2, B3; D1; C4; K2; K6 (port); R7; R5-derive.
**Big:** R8–R10; B4–B6; D2; K3–K5; K6 (genuine class).

The inner-limit pin recurs under eq35, prim_regular and base_zero and under both the leaf and faithful framings;
it is the robust item. No recency correction applies (all from this pass).

**For Jack (second pass):** S3 and S6 (citations the tex never prints, if the better-shaped routes are wired); S11
((4.6) asked twice, once with a free u_prim); S22 (three
Nekovář citations carry no weight in the deduction of (5.9)); S9 (Cai–Shu–Tian for an uncited step, likely
acceptable). S16 is resolved by R6 (the lead's ruling); S15's open question (does ILP force u = 0?) needs the
Λ-adic fibre cohomology, which the tree lacks.

# Fold of the scan and the type-check (11-28)

Sources: the reviewer's scan of the `RCLeaves` step fields (report at 7e0de2e0c; read in the source, no `RC/`
oleans), the integrator's two-skeptic check of its two serious claims, and the type-check lane
(docs/research/rcleaves-typecheck-1128.md as landed on main at 639e40a6b, with its two review fixups; checks with
`lake env lean` against oleans of the base tree b8f901a1d). `E` is the collapse condition of Contrib/OneProof/RC/Wiring/GenuineSwitchCollapse.lean:126: at every height-one
𝔭 ≠ (2) of Λ, 2 ≠ 0 in k(𝔭) and some genuine Selmer datum over k(𝔭) is homotopy equivalent to [k →0 k]. It is
unformalized, in neither the manuscript nor its citations, and refuted only for 2-power-torsion coefficients
(Contrib/OneProof/RC/CoefModules/Collapse.lean:38–45); every "under `E`" result is conditional on it.

## Departures 21–33

Kept from the scan where they change what a discharge must supply; the second pass's S-rows they sharpen are named.
Marks as in the update note.

| # | where | departure | kind |
|---|---|---|---|
| 21 | G.2 / G-3 | the fused even-side leaf needs `W.Partitionable = partitionCertificate …` (equality): `aux_factor` uses the forward inclusion, `even_upper` the reverse one; the forward-only draft does not elaborate (Contrib/OneProof/RC/AuxInputs/Assembly.lean:142–147; Contrib/OneProof/RC/EvenUpperCubes/Application.lean:253–260; tex 2181–2185, 2296–2297). The equality, or the reverse inclusion alone, gives `EvenUpperRC11Inputs W` (CHECKED); the forward-only draft does not elaborate, so that implication is OPEN on the `RC/` declarations | form of a planned leaf |
| 22 | G.4 | the packet premise `hlow` (old unit) follows from G.2's even source only if \|k\| is a unit of the source of its type (Contrib/OneProof/RC/KsplitHpacket/Packet.lean:152; Contrib/OneProof/RC/AuxInputs/Source.lean:61–63; tex 10303–10314). UNCHECKED | coupling |
| 23 | §7.6 / G.4 | `CompanionLeaf` omits "k is a unit of the separate even symbol" (tex 2596–2599, 10260, 10276, 10312–10314); `exists_companion`'s k comes from nonvanishing, and `address` needs the unit condition at the same k (Contrib/OneProof/RC/Wiring/CompanionLeaf.lean:25–29). The route itself is CHECKED | missing condition; for Jack |
| 24 | §9.4, (3.5) | in `Eq35InputsGenuineABoundedR`, `uprim` is existential, not the instance's primitive coordinate, and `W.jrc` is free interface data, not the index valuation of P^rc (Contrib/OneProof/RC/Wiring/GenuineEq35R.lean:92; Contrib/OneProof/RC/Skeleton/Steps.lean:94; tex 4913, 3877–3892, 2411–2416). Sharpens S11–S12 | decoupled |
| 25 | §9.4 | the regularity clauses equal Elliot's conclusion u ∈ Λ[1/2] (tex 5190–5194) only under `E` (Contrib/OneProof/RC/Wiring/GenuineSwitchPKNonVacuity.lean:265; tex 4976–5197). CHECKED; S14 | conclusion-shaped under `E` |
| 26 | §8.5, (4.6) | the Ш and torsion orders, component numbers, pullbacks and periods are free numbers, so `hEdix`, `hA1`, `hcancel` hold by definition and the Edixhoven print is not exercised; `hmilne` takes dual torsion equal to torsion (Contrib/OneProof/RC/Wiring/CalibrationLeaf3.lean:105–182; tex 4038–4046, 4091–4138). UNCHECKED; sharpens S1, S4 | conclusion-shaped |
| 27 | §8.5, (4.6) | the moving prime need not be prime, `amov` is not a_r, and c_E is chosen per model (Contrib/OneProof/RC/Wiring/CalibrationLeaf3.lean:189–205; tex 4066–4076). UNCHECKED; sharpens S2 | decoupled |
| 28 | §8.5, base | `hprimId` (Contrib/OneProof/RC/Wiring/BaseZeroText.lean:133) is an interface identification, labelled (definition) at :76–77: its regularity content is redundant (`coord_regular` ∘ `hcentral_of_selmer` on the leaf's `central`, `hu` and `SelmerCorankOneOverK`, CHECKED), and what it adds is `D.uPrim Fam 0` = the t-expansion of `uprim`, the text's "for the same coordinates" (tex 4334–4335). Not on `frozenTarget`'s route. The scan's "conclusion-shaped" is refuted | definition |
| 29 | §8.5, (4.7) | `hprim` asks u_prim regular at every address; Lemma `ex:arith-common-coordinate` does not claim it (overlap with `prim_regular`) (Contrib/OneProof/RC/Wiring/CommonCoordinate9.lean:39; tex 4153). UNCHECKED; sharpens S5 | scope |
| 30 | §9.4, (5.1) | the size cap bounds the index `nOf`, weaker than the text's total-rank cap (Contrib/OneProof/RC/Wiring/GenuineEq35Pad.lean:864; Contrib/OneProof/RC/Wiring/GenuineEq35A.lean:55; tex 4453–4460, 4936–4938). UNCHECKED; with S13 the cap is also unused | weakening of form |
| 31 | §9.4 | eq35's (4.6) conjunct takes an existential t with t_p ≤ 2 (weaker than the exact t_p) and is conditional on `uprim ∈ Λ[1/2]` (Contrib/OneProof/RC/Wiring/GenuineEq35R.lean:95–100; tex 3987–4141). UNCHECKED; sharpens S11 | weakening; asked twice |
| 32 | §§9.5–9.6 | `BudgetInputsAt` uses abstract modules, not H^i(C_K); the deduction discards the two-place data; the family-Selmer clause holds for any complex (Contrib/OneProof/RC/Wiring/ClearingFull.lean:80; tex 5394–5430, 5456–5457, 5522–5543). UNCHECKED; S18–S20 | bundle |
| 33 | App F.2 | `frobenius_sq`: the tex gets it by choosing each supersingular curve over 𝔽_{ℓ₀²} with scalar Frobenius, so the order-N cyclic subgroups are stable and the coarse moduli points are defined there (tex 8469–8473). The SamePlace branch's `frobenius_involutive` (Contrib/OneProof/RC/SamePlace/FrobeniusSquare.lean:130–137 at 9e4da0ed4, not on main) instead uses `J.classes.surjective` (J, GLUE), `O.frobenius` (ELLIOT) and the proved `uniformizer_involutive` (:71), whose docstring marks it "not printed". The lead kept the tex's direct moduli proof out of the second SamePlace lane | reroute of a step; for Jack |

## Other results

- **Departure 6** is a Lean restriction of a loosely quantified sentence, not a manuscript error (the summary row).
  The scan's verdict "false as written" holds only under the widest literal reading; both skeptics found the text
  true for the types hk′ can take (square at every place of 2Nh, root number +1, tex 10046).
- **R1, R2:** add-only as they stand; same-count swaps only once HPK ⇒ ILP and R ⇒ RP are proved (R10) (second-pass items). **R6:** ruled in by the lead; a lane implements it.
- **Type-check lane, manuscript:** no errors found. Tex 4922–4923 and 4334–4336 OK (the Lean asks more at 4922, S16);
  5196–5199 OK as a sketch; at 4368–4369 the regularity's local argument (4362–4369) is CHECKED, the vanishing not rechecked; the
  Smith/semicontinuity step (4353–4361) is not covered.
- **Scan, manuscript gaps filled:** "the Weil restriction has connected special fibre" (4128–4130) needs BLR 7.6/6,
  which the tex does not cite; (5.5) → (3.5) at 5199–5201 needs v_𝒪 to be the Gauss valuation on Λ[1/2]
  (in the tree: `valuationOfO_genuine`, Contrib/OneProof/RC/Rings/OValuation.lean:241); H⁰(D_c) = 0 is used without
  statement at 5351–5372; "Proposition 7.8.8(ii)" (3483, 4616) against the bibitem's "Theorems … 7.8.8" (11126) is
  unverified. No print was opened; every theorem number is as the manuscript cites it.
- **Scan finding on the reviewer's step table:** its rows for `CalibrationInputsP` (78) resolve to the CalPoint
  namesake (Contrib/OneProof/RC/Wiring/CalPointBlockZ.lean:398), a stronger upstream leaf; the field reduces through
  the Wiring structure (Contrib/OneProof/RC/Wiring/CalibrationPrints.lean:405). The cheap rename brief above removes the ambiguity.
- **Still open:** whether ILP forces u = 0, and H¹ ≠ 0 for ILP's own pinned L (c02d's pinned form) (S15); HPK ⇒ ILP
  and RL ⇒ RP (R10); the converse of G-2; E-9's current ⇒ pinned and its whole forms in both directions; G-3's
  forward-only form; G-1's converse (not attempted). Unchecked: the ecurve route's bullet 2; "neither form implies
  the other" (E-9); the necessity of R6's premise for `height_one` and `clearing` (read only); the x = 0 use inside
  `clearingTarget_of_inputs` (not traced). And `E` itself.
