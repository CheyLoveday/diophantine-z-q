# RC: the restricted converse (Theorem 5.3)

Theorem 5.3 of the manuscript (`diophantine_zq.tex` lines 1005–1011) is the restricted converse:
for every positive squarefree `ℓ ≡ 11 (mod 12)`, `corank_{ℤ₂} Sel_{2^∞}(E_ℓ/ℚ) = 1` implies
`ord_{s=1} L(E_ℓ, s) = 1`, where `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)`. In Lean it is
`ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`
(`ZInQKernel/Contrib/OneProof/SelmerTwoPower.lean`).
This directory collects work toward its proof, which the manuscript gives in Sections 7–9 and
Appendices E–G: the printed and textbook inputs stated as Props, constructions over the actual
objects, and the deductions between them. At a521d8c0c it has 155 top-level entries (153
directories and the umbrella modules `Assembly.lean` and `HeegnerAlgebra.lean`) with 2233 `.lean`
files; no file contains `sorry`, so what is not proved sits in hypotheses and structure fields.
Most declarations are in namespaces under `ZInQ.Manuscript.RC`. The main exceptions are
`ModelGeneric` to `ModelGeneric4`, `ModelLevels` to `ModelLevels3` and `ModelTorsion`, which use
namespaces under `WeierstrassCurve.ModelLevels` and `WeierstrassCurve.ModelTorsion`;
`ModelInvariants`, which uses `RC.ModelInvariants`; and `CalPres` and `CalLocalLengths`, which use
`ZInQ.Contrib.RC53Assist.Calibration`.

`ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) has eight hypotheses: the open
bundles `r : HDec.HSyn.OpenResearchLeaves90`, `t : HDec.HSyn.OpenTextbookLeaves18` and
`l : HDec.HSyn.OpenAddedLeaves31`; Theorem 5.3 as
`hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`; Cassels's Theorem 1.1 of 1962 as
`hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic`; and the three printed inputs
`es24`, `gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`. At 4ea9dee4f it passes the bundles
to `HDec.HSyn.sixContactMin_of_open112`, and `hRC`, `hCT` and the three printed inputs to
`ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus`
(`ZInQKernel/Contrib/OneProof/HRankV1/RouteC/FoldCplus.lean`), which proves pole completeness
(Theorem 5.2) from those five hypotheses.

Eight theorems of this directory conclude `RestrictedConverseGenuine`, all from hypotheses; they
are in `Skeleton/Skeleton.lean`, `Assembly.lean`, `Wiring/Leaves.lean`, `GlueSweep/AnaWiring.lean`
and `ClassicalEulerFactors/`. Two of them:

* `ZInQ.Manuscript.RC.restrictedConverseGenuine_of_prints_steps` (`Assembly.lean`): from the
  printed leaves `Prints`, interface data `D : ∀ ℓ : ℕ, RCData ℓ` and, for each admissible `ℓ`
  with Selmer corank one, the thirteen steps `RCSteps (D ℓ)` of `Skeleton/Steps.lean`. The
  missing-address node is proved by `ZInQ.Manuscript.RC.Boolean.missingAddressNode`, and the
  Kummer statement `KummerCorankZero` by
  `ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof`.
* `ZInQ.Manuscript.RC.Wiring.restrictedConverseGenuine_of_leaves` (`Wiring/Leaves.lean`): from
  `Prints` and the structure `RCLeaves`, which collects every hypothesis left after the entries'
  results are wired into those steps; each field carries its tex lines and kind.

## On the route of `frozenTarget`

Paths in this section are under `ZInQKernel/Contrib/OneProof/`.

At 4ea9dee4f the import closure of `ZInQKernel.OneProof.Main` contains 101 modules of this
directory, all in `Even/` (543 files). No other entry has a module in it, and none of the eight
theorems above is in it. All 101 come in through one import: `HRankV1/RouteC/Twists.lean`
imports `ZInQKernel.Contrib.OneProof.RC.Even.AppETwistCoeff`. `Main.lean` reaches `Twists.lean`
along two paths: it imports `HRankV1/RouteC/FoldCplus.lean`, which imports `Twists.lean`, and
`HRankV1/RouteC/Fold.lean`, which imports `HRankV1/RouteC/Bridge.lean`, which imports
`Twists.lean`. The import closure of `AppETwistCoeff` contains exactly these 101 modules of
`RC/`, and without that one import no module of `RC/` is in the closure of `Main`.

Twenty-four modules of the closure of `Main` outside `RC/` import `RC/Even`:

* `HRankV1/RouteC/Twists.lean` is the entry point. It reads
  `ZInQ.Manuscript.RC.Even.TwistCoeff.LFunction_qtwist_ecurve` (for `ℓD` squarefree and odd,
  `a_n(E_ℓ^D) = (D/n) a_n(E_ℓ)` for Mathlib's `WeierstrassCurve.LFunction`, proved Euler factor
  by Euler factor from point counts) and
  `ZInQ.Manuscript.RC.Even.TwistCoeff.LFunction_ecurve_even` (`a_n(E_ℓ) = 0` for even `n`) to
  prove `RouteC.LFunction_qtwist_ecurve_eq` and `RouteC.curve_one_LFunction_even`. In
  `FoldCplus.lean`, `allNNewformOfCurves_of_atkinLi` uses these two to show that the Atkin–Li
  twist of the newform of level 24 has the coefficients of `E_ℓ` at every `n > 0`, and
  `poleCompleteness_of_rows_casselsIV_cplus` reads that.
* The other twenty-three (`GaloisCentralAdapter`, `GaloisCentralEll`, `GaloisConcreteFacts`,
  `GaloisConcreteGS`, `GaloisMaxUnramified`, `IwasawaLimitConeData`, `IwasawaLimitCycFrob`, nine
  `K16*` modules and seven `Kato*` modules) are in the closure only through `AppETwistCoeff`:
  each lies in the import closure of `AppETwistCoeff`, reached from it through other modules of
  `RC/Even` and modules outside `RC/`, and each imports a module of `RC/Even` itself. For
  example, `GaloisCentralAdapter.lean` builds the Appendix E central calibration
  `CentralLengthInput` (`RC/Even/EvenSource.lean`) from the mirror `CentralLengthGalois`, which
  lacks its six held fields, and those six fields supplied as data and hypotheses
  (`CentralLengthGalois.toInput`); `GaloisMaxUnramified.lean` defines `K_S` and
  `G_S = Gal(K_S/ℚ)` and, with Milne's Proposition 8.1 in the form `MilneEC2Prop81C`
  (`RC/Even/EllMilneConstrainedDefs.lean`) as a hypothesis, puts the `2ⁿ`-torsion of `E` in
  `K_S`; and `K16KatoModular.lean` states Kato's modular representation over the 2-adic Tate
  module `ellTate` of `RC/Even/EllipticTateModule.lean`.

Being in the import closure is not the same as being read by the proof of `frozenTarget`. An
import puts every declaration of a module into the environment, and the proof reads only those
its terms reach. From `RC/Even` its terms reach the two theorems above and the declarations of
`RC/Even` their proofs use, such as `ZInQ.Manuscript.RC.Even.KatoLS.qtwist_ecurve_eq`
(`RC/Even/KatoLSBridge.lean`); the full list takes Lean to compute. The two theorems are about
the coefficients of `E_ℓ` and its twists and say nothing about Selmer groups. Theorem 5.3 stays
the hypothesis `hRC`: the proof of `frozenTarget` does not prove it, and no theorem in its import
closure concludes `RestrictedConverseGenuine`.

## Entries

| Entry | Files | Content |
|---|---|---|
| `AddressGenuine` | 14 | Builds the Theorem 5.3 address package over the actual objects: squareclass label alphabets, prime realizations `D = ∏ q*`, Chebotarev, odd stage symbols (Def `ex:sec7-symbol`, App F/G). |
| `Adelic` | 11 | Algebraic inputs to the App F supersingular stage: finite adelic units, ideal–lattice patching, level order, Hecke neighbours, finite double cosets (tex 8462–8490). |
| `AppE` | 22 | Appendix E Prop `ex:app-even-phase`: fills `EvenPhaseData` for `E_ℓ`, with the Galois comparison `a(D)/(a(D₀) z_D) ∈ ℚ` and Ramsey's model from Shimura Thm 3.52. |
| `AppE32Fixed` | 3 | Derives (3.2) `EvenScalar32` for `E_ℓ` at level `N₀ℓ` from Kato's zeta leaf, CM `j`-integrality and App E; plus a vanishing test for the central specialization of (E.4). |
| `AppEK1` | 5 | App E Kato inputs: integral weighted maps of cyclotomic group rings (K10), (E.2), the finite identity (E.1), Shapiro corestriction; the retained-class comparison is left as named GLUE. |
| `AppF` | 5 | Appendix F Prop `ex:app-theta-form`: records the weighted ternary theta sum (O.4) stage, the Brandt/neighbour counts behind (O.6), the Voight 14.6.1 print, non-vacuity. |
| `AppGCoarse` | 2 | Appendix G (tex 10171–10234): on the original odd source's filter, (F.4) and (O.8) give (F.5); the attained minimum installs depths in the skeleton data. |
| `Assembly.lean` | 1 | Theorem 5.3 (`RestrictedConverseGenuine`) from `Prints` (BCDT, Dokchitser–Dokchitser, Cai–Shu–Tian, and Kolyvagin as a cited GLUE statement) and the thirteen steps `RCSteps`, with the missing-address node proved. |
| `AtkinPin` | 6 | Pins one Atkin–Lehner newform sign through selector, theta stage and special fibre (tex 8505–8507, 9331–9341), using the scaled Eichler primitive's transform. |
| `AtkinRational` | 11 | Generic fibre of App F (O.7) (tex 8487–8489, 9101–9113): rational descent of the Atkin–Lehner relation via dominant points, reduction and base change. |
| `AtkinSign` | 2 | The actual App F (O.7) family with one choice of Atkin–Lehner signs, using the (O.3) level signs in the special-fibre quotient relation. |
| `AuxInputs` | 3 | Same-source even (O.12) handoff and the auxiliary inputs of (F.3): an even source family yields fixed-set factorization, graph rules and seed, without odd stages. |
| `BaseZeroAssembly` | 4 | Lemma `ex:arith-base-zero` (tex 4330–4376): `BaseZeroInputsCST` from smaller inputs, with the (4.5) boundary and the (4.7) coordinate at the base. |
| `BaseZeroLimit` | 7 | Replaces the fields `hlim` and `hcentral` of the base-zero leaf: the (4.5) boundaries survive the inner limit, and central dimensions (1,1) follow from full Selmer corank one (`ex:arith-base-zero`). |
| `BlocksPerU` | 9 | Per-pool (fixed `U`) realization of App F coefficient blocks as modular forms with Galois attachments at source levels, from theta laws and constituent spans. |
| `Boolean` | 9 | Proves `MissingAddressNode`: Prop `ex:limits-coefficient-transfer` (tex 5647–5739), the Boolean-degree cube argument with the choice (5.10) and the estimate (5.11) giving another address. |
| `BranchDescends` | 3 | Field of definition of the normalized CM branch (tex 2915–2916): the value form of the CM input gives scoped CM descent at every level via residue fields. |
| `CCLUnitIndex` | 1 | Shows the unit factor in the Cai–Chen–Liu norm relations equals one for Heegner discriminants, converting `NormRelationsWithUnits` into plain norm relations. |
| `CMBranch` | 20 | Proves the field `cmField` of `GenusLeaves` (`ZInQKernel/Contrib/OneProof/GenusData/Leaves.lean`) as `cmField_proved` (`CMBranch/Assembly.lean`): the finite-chart coordinates of a Heegner point of conductor `c` on the level-`N` model of `X₀(N)` lie in the ring class field of conductor `c`. Two good primes `ℓ₁`, `ℓ₂` place them in the ring class fields of conductors `cℓ₁` and `cℓ₂` (`PrimeStep.lean`, with `Separation.lean`, `HeegnerValues.lean` and `Primitivity.lean`), whose meet is the ring class field of conductor `c` (`RingClassKernel.lean`, `RingClassMeet.lean`). |
| `CMField2` | 29 | Singular moduli lie in the ring class field; hence CM points and Heegner coordinates descend on the normalized `X₀(N)` model (tex 2915–2917). |
| `CMScope` | 7 | Pointwise CM descent input and fixed-scale anchor (tex 2839–2844, 2915–2917) for rational evaluation of the parametrization; the conductor-one selector covers the odd filter. |
| `CalLocalLengths` | 3 | The calibration with its three length fields derived by local duality and central local block orders (tex 4032–4036, 4066–4080). |
| `CalPres` | 3 | Defines presentations of the central local quotient (moving blocks `Φ − 1`, active blocks `2·I`) conditional on a full local comparison; tame two-disk model (tex 3470–3481, 4066–4080). |
| `Central` | 9 | Base-zero DVR/Smith lemma (`ex:arith-base-zero`), central specialization, the (4.6) calibration and (4.7) Euler identities, producing the nodes `BaseZero` and `UpperBound`. |
| `ClassicalEulerFactors` | 4 | Theorem 5.3 receiver variants: rebuilds Euler-factor fields from one semistability criterion and derives analytic-order parity (tex 1792–1796). |
| `CoefModules` | 16 | Coefficient modules `M_i = (T₂E ⊗ A_i)(χ_h Ψ_i)` (tex 2724–2727), their Selmer complexes (4.3) and finite Selmer duality (`ex:arith-conjugate-duality`). |
| `CompanionUnit` | 1 | Chooses the final companion `k` at the attained minimum of the negative App E source (tex 2595–2603), with nonzero central value from (E.11). |
| `Determinant` | 14 | The fixed-field budget (5.7) (`ex:limits-fixed-field-budget`) and determinant clearing (5.9) (`ex:limits-fixed-field-clearing`) as coefficient identities for the top layer. |
| `DivisionJoin` | 3 | At the detecting prime, identifies the two quaternion presentations and the explicit local order, and pulls back the division weight (tex 8462–8464, 8551–8561). |
| `Eichler` | 11 | Explicit order `1, i, (1+j)/2, (i+k)/2` in `(−1, −ℓ)`, ideal class set, units as stabilizers, neighbour duality: field values for the App F `ThetaStage` (tex 8437–8611). |
| `EisForm` | 5 | Constructs weight-two Eisenstein series for a character pair (Lipschitz), proves modularity, the Euler polynomial/Hecke recursion and labeled occurrence (tex 9647–9654, 9862–9864). |
| `EisSlash` | 8 | Analytic lemmas for the weight-two Eisenstein constituents: regularized lattice sums, residue-class regrouping, Fourier normalization, cusp bounds, character cancellation (tex 9647–9654, 9862–9864). |
| `ElkikMD` | 5 | Derives `hElkikMD` for `E_ℓ`'s genus partner from Elkik's finiteness of the cuspidal subgroup (`ManinDrinfeld`, a hypothesis; tex 2937–2942) and the analytic part of Birch's central-value calculation; the cusp comparison `hAJ` is also a hypothesis. |
| `ElkikPrint` | 3 | States Elkik's torsion theorem (cuspidal degree-zero classes are torsion on `X₀(N)`), deduces the finite cuspidal subgroup and the genus partner's rationality (tex 2937–2940). |
| `Even` | 543 | Even coefficient source: Prop `ex:sec7-even-scalar` (3.2) and Appendix E (E.10)–(E.12), including the Kato/Euler-system inputs and the App E assembly for `E_ℓ`. The only entry with modules in the import closure of `Main` (101, through `AppETwistCoeff`). |
| `EvenBudget` | 7 | Exact (O.9) and (O.11) for an integral even App E source, place comparison, and the even two-fresh test (tex 9712–9717, 9741–9745). |
| `EvenExpansion` | 10 | Fixed even operator set and theta products on the App E weight-3/2 form: squareclass projection, Jacobi fourth-power law, operator Fourier calculations (tex 9497–9546). |
| `EvenJoin` | 48 | Joins the actual even form to the budget model: characteristic-zero constituent inventories, old-column independence, (O.12) readings giving rules and unit seed (tex 9649–9764). |
| `EvenMoving` | 8 | Fresh-prime comparison for the fixed even expansion: `V_p` and normalized `U_(p²)` preserve half-integral forms, theta multipliers by Poisson (tex 9497–9542). |
| `EvenPlace` | 8 | Fixes a place above 2 and threads the App E witness into the even budget and singleton records: (O.9)–(O.11) at depth zero (tex 9618–9632). |
| `EvenReading` | 4 | Builds the sign-plus-one transported source obeying (E.11) from Appendix E inputs, the period normalization (tex 10288–10314), and the even reading of the address leaf. |
| `EvenUnary` | 13 | Weighted Poisson summation for the sieved unary theta series with a linear factor, compared with ordinary theta multipliers at two dilations (tex 9548–9555, 9618–9625). |
| `EvenUpperCubes` | 3 | Supplies the source cubes for the even upper bound: stationary realization (tex 2151–2174, 2222–2238), and the least matching cusp-form level equals the genuine newform level. |
| `ExplicitSplit` | 4 | An explicit quaternion algebra ramified as in tex 8462–8463, with integral parameters and a level-one split matrix model of its order at every prime other than `ℓ`. |
| `FibreDuality` | 27 | Nekovář-style Selmer duality for the characteristic-zero fibres `V_𝔭` at height-one primes (tex 4976–5200), via the Weil pairing and the inner ultralimit (Lemma `ex:limits-inner-limit`). |
| `GaussSign` | 4 | Signed quadratic Gauss sum evaluation for the manuscript's finite additive character, and the cyclotomic sign comparison giving product-one factors (tex 8640–8642, 8731–8753, 9000–9004). |
| `GlueSweep` | 55 | Bridge files removing GLUE or restated PRINT hypotheses of other entries' Theorem 5.3 statements using theorems proved elsewhere, or recording why one cannot be removed. |
| `GoodReduction` | 3 | Integral extension of the generic map to the good group model, valuative lifting of points, and the pointwise square at the detector's place (tex 8476–8489, 9265–9291). |
| `GoodRowWire` | 3 | Assembles `PMWire.GoodRow` at every stage prime from same-place data, yielding the odd staged instance (tex 8476–8492, 9101–9113). |
| `Gz34Instance` | 7 | Equation (3.4) (tex 2404–2440) for the rough companions and at the final `k`, over the actual curve, norm character and Heegner forms, by the Cai–Shu–Tian/Kolyvagin route; `ArtinFactorization`, a root-number existence statement and `hElkikMD` are among its hypotheses. |
| `HCMV21` | 81 | Replaces the cited preprint in the tex 9265–9295 comparison: equivariant reduction of CM points to supersingular classes via the Deuring correspondence and quaternion ideals (Appendix F). |
| `HalfIntegral` | 9 | Appendix E twisting step: translation sums of the weight-3/2 form are half-integral-weight cusp forms at level `N³`, via theta multiplier compatibility (tex 8099–8103). |
| `HeegnerAlgebra` | 12 | Finite algebraic cores (H1)–(H22) of Proposition `ex:arith-finite-heegner`, Section 8 finite Heegner descent at two (tex 2834–3410); the cohomological inputs are interfaces. |
| `HeegnerAlgebra.lean` | 1 | Umbrella module: imports the twelve `HeegnerAlgebra` files for Proposition `ex:arith-finite-heegner` (Section 8, tex 2834–3410) and lists their contents. |
| `HeegnerAnchor` | 3 | The Heegner anchor: evaluating the fixed-scale rational morphism at a CM point over its ring class field commutes with the chosen complex embedding (tex 2915–2917). |
| `Height` | 19 | Néron–Tate height facts: base change, 2-isogeny functoriality, `ĥ = 0` iff torsion, index-two lines before (3.4), the regulator ratio (tex 4082–4091), and the base-zero lemma. |
| `Intertwine` | 7 | Finite-adelic Fourier analysis on rectangular lattices and common Weyl scalars that transport two Weil-representation tables to one another (tex 8640–8657, 8726–8807, 8996–9015). |
| `Intertwine2` | 5 | Compares two rectangular class-function spaces through local tensor generators, assuming Weil's global index product formula (tex 9000–9004) as a hypothesis, not a print. |
| `J0Cusps` | 32 | Cuspidal classes in the Jacobian of the modular curve map to their analytic symbols at the rational scale, giving the Elkik/Manin–Drinfeld input `hElkikMD` (tex 1785–1787, 2937–2943). |
| `KSplit` | 8 | Lemma `ex:sec7-ksplit-seed` and Appendix G's nonempty-seed part: infinitely many `K`-split primes `p ≡ 1 mod 4`, and the mod-eight `a_p ≡ p + 1` contradiction calculation. |
| `KSplitOldUnit` | 4 | Transports the lower bound to the sign-plus-one source using two instances of (E.11) on the old negative source and a positive squarefree unit class (tex 10292–10297). |
| `KSplitSeed` | 5 | Appendix G's mod-eight argument on the selected transported source: Frobenius match, Fourier sieve, valuation improvement, assembled into the App G seed implication. |
| `KappaRational` | 1 | Rational width-one Laurent expansions of the analytic coordinates force a rational scale `κ`, read from the leading cusp coefficients `κ⁻²`, `−κ⁻³` (tex 1785–1787, 1825–1828). |
| `KappaRational2` | 4 | Supplies a reference-scale witness from the weak-Weil glue and compares admissible scales, so the at-scale consumers (prepared, ring, genus values, `hElkikMD`) run at the original scale. |
| `Kato812` | 3 | Appendix E finite (E.1) for admissible binary families via a support-sensitive Kato norm relation (Kato Prop. 8.12, transcription marked UNVERIFIED). |
| `KsplitHpacket` | 5 | Characteristic-zero operator identity at the singleton and the determinant three-block identity (tex 10326–10379), assembled into packets feeding the App G `K`-split seed. |
| `KummerMaps` | 41 | Kummer conditions are exact local annihilators and transported dual conditions are orthogonal complements, for Lemmas `ex:arith-local-kummer` (tex 3413–3468) and `ex:arith-conjugate-duality` (tex 2761–2830). |
| `LambdaCoef` | 13 | Builds `Λ = ℤ₂[[t]]`, the Tate module `T₂E` (free of rank two), `𝕋 = T₂E ⊗ Λ(α)`, the finite levels `M_i`, and the characteristic-zero fibres `V_𝔭` at height-one primes (tex 4976–5200). |
| `LiftPhase` | 3 | Constructs the characteristic-zero phase of Appendix F on its actual stage from residue characters, (O.3) and (O.5), reusing it at old and common levels. |
| `Limits` | 23 | Section 9 limit lemmas: finite free models and the inner ultralimit (`ex:limits-inner-limit`), the residual bound `N(E, A, j) ≤ 56 ω(2N) + 8A + 56j + 70`, outer evaluation (tex 4391–4745). |
| `LineIndex` | 4 | Index-`p²` neighbours of a locally principal quaternion right ideal correspond to right planes in `M₂(𝔽_p)`, and are locally principal (tex 9040–9042, 9067–9071). |
| `Local` | 20 | Continuous local cochains at a tame split prime are quasi-isomorphic to the manuscript's tame free model (4.4) (tex 3470–3480), with the two-place block of (4.7). |
| `LocalDivision` | 6 | Explicit local quaternion division algebra at `p ≡ 3 mod 4` with maximal order, residue reduction and Frobenius, supplying the division-prime model (tex 8551–8566). |
| `LocalTorus` | 8 | Local quadratic torus, ambient conjugacy and orientation realizations giving the actual Picard and orbit fibres of (O.7) (tex 9136–9169). |
| `LocalWeights` | 18 | Local weights for Appendix F on split, nilpotent (`p ∣ m`), dyadic and division-prime orders, their rules, and the finite product (tex 8496–8577), including the (O.3) parities. |
| `Metaplectic` | 3 | Schwartz–Bruhat functions at a finite place, local Fourier inversion, and the two local Weil-representation generators (upper unipotent, Weyl) in the convention of tex 8646–8657, 8729–8744. |
| `Metaplectic2` | 26 | Local and restricted-product central covers of `SL₂` from Bruhat relations, Hilbert-sign relations, spherical splitting, and the product of local signs on the restricted tensor (tex 8733–9007). |
| `ModFnClassify` | 11 | Classifies modular functions via the coset orbit polynomial over `ℂ(j)`, giving rational algebraization of the parametrization at the prescribed analytic scale (tex 1785–1787, 2836–2838). |
| `ModFnField` | 12 | A complex converse theorem places the fixed-scale Weierstrass coordinates in the rational modular function field, via rational Laurent expansions at the width-one cusp (tex 1785–1787, 2836–2838). |
| `ModelGeneric` | 11 | Defines the pinned rational short-level quotient `Y0Rational` (degree-zero invariants of the exact-order cover over `ℚ`); proves normality, finiteness and reducedness over `ℚ(j)`; no manuscript locator. |
| `ModelGeneric2` | 17 | Identifies `Y0Rational` with the finite `j`-chart of the fixed `X₀` model over `ℚ` (`rationalOpenIsoOverQ`), and builds its cyclic-pair and quotient-`j` readings; this is the generic-fibre comparison stated at tex 8470–8492. |
| `ModelGeneric3` | 6 | Defines the analytic cyclic pair `(ℂ/(ℤτ + ℤ), ⟨1/N⟩)`, Atkin–Lehner coordinates, characteristic-zero point maps of the iterated Vélu quotient, and modular-equation tests on pair coordinates; no manuscript locator. |
| `ModelGeneric4` | 13 | Proves that every complex point of the finite chart is analytic and that the level and branch pair-class readings agree along `rationalOpenIsoOverQ`, using density of transcendental `j(τ)`. |
| `ModelGeneric5` | 6 | Proves the rational Atkin–Lehner involution preserves the pinned rational open and extends to an integral operator `Wint` on the `ℤ_(ℓ)` model (`GoodRow.extension`); also checks the stage-prime hypotheses at tex 8366–8368. |
| `ModelGeneric6` | 6 | At complex points, proves `W_Q` sends the class of `(E, C)` to `(E', g(E[Q] ⊔ C))` for every separable Vélu seam `g`; also builds characteristic-free Vélu seams. |
| `ModelGeneric7` | 8 | Sets the interface for the special-fibre Atkin–Lehner moduli action (`point_W` of `SamePlaceData`, tex 8479–8492): Witt-vector lifts of cover points, and Vélu formulas commuting with ring maps and reduction. |
| `ModelGeneric8` | 12 | Proves `atkinLevel_moduli_special`: over an algebraically closed `k` of characteristic `ℓ` with `#k ≤ 𝔠`, the integral Atkin–Lehner map acts on points as the Vélu quotient by `C_Q` for some separable seam; this is the moduli statement behind `point_W`, and no other file uses it. |
| `ModelInvariants` | 8 | Commutative algebra: finite-group invariants commute with base change, geometric points of an invariant quotient are orbits, and the degree-zero short-Weierstrass algebra is read by `j`. |
| `ModelLevels` | 16 | Defines the exact-order locus in affine torsion and the candidate `Y₀(N) = (S_N^H)_0` over `ℤ_(ℓ)` (exclusions per tex 8366–8368); states the open generic-fibre obligation for tex 8470–8492. |
| `ModelLevels2` | 17 | Builds the `(ℤ/N)^×` unit action on the relative exact-order cover, the cyclic-subgroup quotient over the coefficient chart and at the detector, and short representatives of cyclic pairs. |
| `ModelLevels3` | 19 | Defines the pinned integral quotient `Y0Level` over `ℤ_(ℓ)`, proving it flat, smooth and finite over the `j`-line, with geometric points equal to `(E, cyclic order-N subgroup)` classes. |
| `ModelNeron` | 5 | Supplies the pinned source, the elliptic target and the local Néron extension of the detector's fixed modular parametrization, for tex 8476–8479. |
| `ModelTarget` | 23 | Proves the projective cubic of a good Weierstrass equation at `ℓ ≥ 5` is a smooth group object and Néron model, supplying `GoodRow`'s target fields (tex 8476–8492). |
| `ModelTorsion` | 8 | Defines the universal short Weierstrass locus and its torsion abscissa algebra, proving the abscissa polynomial separable and the affine nonidentity torsion algebra finite free étale; no locator. |
| `Moving` | 5 | Proves Proposition `ex:arith-moving-character` (tex 3500–3702): one moving ring-class character for the whole active list, with trace bound `c_E = 16d + 21`, relative to printed and textbook inputs. |
| `Nonvanishing` | 8 | Proves Proposition `ex:sec7-nonvanishing` (tex 1968–2004) and `ex:app-five-prime` (App G, tex 10001–10033) from printed `L`-function leaves, and derives the genus partner, witness `D_w` and rough companion. |
| `O12` | 5 | Proves (O.12) on the characteristic-zero constituent space (tex 9754–9892) from the Casselman–Carayol character-line description, and its integral and reduced forms at coefficients 1 and `p` (tex 9891–9905). |
| `O12EisConst` | 3 | Supplies the Eisenstein branch of (O.12): the primitive weight-two Eisenstein form and level raises (tex 9647–9654), and Frobenius on its two characters (tex 9666–9668). |
| `O12Eisenstein` | 3 | Computes the Eisenstein part of the (O.12) local comparison (tex 9754–9771, 9858–9873): normalized character pair and weight-two divisor-sum coefficients at a ramified prime (tex 9862–9864). |
| `O12Formwise` | 5 | Gives per-form (not common-level) inputs for (O.12): good attachment, good Fourier/Hecke formula with diamond translate, formwise level bounds (tex 9497–9555, 9647–9797), fed to the window model. |
| `O12Local` | 9 | Local computation for (O.12): convention change, newvector and finite Whittaker comparison, the conductor-one argument, and Carayol's Galois comparison, giving the local direct sum (tex 9754–9873). |
| `O12Realize` | 3 | Realizes readings at one odd stage on a common space, descends them to the coefficient dictionary (tex 9919–9945, 9947–9948), and handles window seeds by zero extension. |
| `O12StageVal` | 3 | Applies App G's stage choice for the integer representatives of (O.7) to theta divisions and symbol, matching integral and finite-precision weighted sums with `P_M` (tex 8476–8494, 9059–9093). |
| `O12Theta` | 10 | Supplies the actual odd-stage theta inputs to the (O.12) consumer: exact integral expansions, the (O.6) sign and precision, first-shell omission, and the coefficient-one functional (tex 9486–9918). |
| `O7Actual` | 11 | Builds (O.7) on the actual level order: stabilizers (tex 9308–9311), split Eichler projectors (tex 9136–9146), the norm character on conductor-one classes (tex 9178–9194), torus weights and orbits. |
| `O7Assemble` | 12 | Assembles the actual-stage (O.7) theta comparison rows, with character agreement (tex 9180–9194), Schwartz product (tex 8495–8578) and ideles, into `PreLeaves.odd_staged`. |
| `O7Character` | 3 | Gives the integral basis for the optimal-embedding test (tex 9121–9131) and the conductor-one descent of the ideal-norm Jacobi symbol (tex 8215–8217, 9182–9193). |
| `O7Normalizers` | 6 | Computes the two local normalizers and their signs (tex 9329–9364), unramified norm factors and Schwartz/norm multipliers, running Appendix F on the actual level weights with `PMAdelic` geometry. |
| `O7Orbits` | 8 | Local conjugacy tests for the maximal quadratic generator (tex 9136–9148), specialized to the admissible filter, giving the support bridge equivalent to optimal embedding (tex 9140–9148). |
| `O7Residual` | 7 | Constructs the actual (O.7) row at each admissible index: Picard-label representatives (tex 9155–9169) and the norm character via Artin reciprocity (tex 9180–9194), conditionally discharging `PreLeaves.odd_staged`. |
| `Odd` | 13 | Appendix F odd part: (O.7) `H_M(mD) ≡ c₀ 2^{ω(N)} ζ_M(D) λ_M(\overline{L P_D}) (mod 2^M)` (`ex:app-theta-comparison`), plus (O.2), (O.5), (O.6), visibility (O.8), (O.9), (O.11). |
| `OldStageLaw` | 7 | The weight-3/2 modular law of weighted diagonal ternary theta series from the hypothesis `RelativeFiniteAction` (the finite Weil action on the coset vector, tex 8893–9015), via finite Poisson/Fourier and `SL₂(ℤ)` words; it supplies the first input of `realize_of_stage`. |
| `PM` | 3 | Defines the supersingular function `π_ℓ₀` on ideal classes at one stage (tex 8462–8494), using the detector's finite row (tex 8452–8456); the Jetchev–Kane identification is GLUE. |
| `PMAdelic` | 2 | Adelic comparison on coarse supersingular points of `X₀(N)` (tex 8462–8490, 9331–9358) from Jetchev–Kane (GLUE) and the manuscript's operator comparison; gives the Appendix F geometry, Atkin–Lehner on double cosets. |
| `PMGeometry` | 4 | Gives the modular special fibre for the supersingular function (tex 8462–8492), the detector row at the chosen place (tex 8370–8393), and Heegner reduction there (tex 9265–9291). |
| `PMQuotient` | 5 | Glues the (O.7) family of the total selector (tex 9101–9113, 9283–9291) from one good-reduction diagram, CM lift, cusps and Hecke identities (tex 8476–8492, 9331–9355). |
| `PMWire` | 8 | Assembles the (O.7) total-selector family (tex 9101–9113, 9283–9291) from a smooth source and Néron extension (tex 8476–8492), integral-involution uniqueness, cusps and Hecke specialization. |
| `ParamAtScale` | 6 | Algebraizes the function-field map of the modular parametrization (tex 1785–1787) into a morphism, computes cusp values, and wires it to the prepared/Heegner interfaces (tex 2411–2416, 8213–8217). |
| `ParamJoin` | 4 | Equation (3.4) for the rough companions: values of the rough companion form at its conductor via the fixed-scale modular parametrization and stage selectors (tex 2404–2439). |
| `PicardFibers` | 11 | Identifies orbit fibres of the actual torus support with class-group quotients via finite ideles and local integral conjugacy classes, App F tex 9136–9169. |
| `PoolCharacter` | 2 | Shows the extraction-prime quadratic unit factors cancel from the (O.5) phase and identifies the empty moving-sieve character with the (O.5) local product (App F). |
| `PreparedParam` | 4 | Evaluation `y = π(x)` of the rational modular parametrization (tex 1781–1788, 2915–2917, 8213–8217), defining the `X0Model` interface and installing the conductor-one value theorem. |
| `PrintsAnalytic` | 15 | Analytic prints (Hoffstein–Luo, BFH, Desjardins, Waldspurger, Milne/BCDT modularity) as leaves, with proved parity, twisted functional equation, Kronecker character, and the forms the manuscript uses. |
| `PrintsArith` | 8 | Arithmetic prints stated over the actual objects: Serre open image, Kato, Heegner/CM (Cai–Chen–Liu, Elkik, Cornut–Jetchev Thm 3.1), Edixhoven, Lang, Silverman; those over genuine definitions are bundled as `ArithPrints`. |
| `RelativeAction` | 6 | Finite Fourier inversion, relative unipotent word actions, a dyadic reference check and the unit-cell local comparison for the App F transformation law (tex 8627–9015), applied to stage grids. |
| `Rings` | 11 | Builds the rings `Λ = ℤ₂[[t]]`, `Λ_(2)`, its completion `𝒪` (a DVR, uniformizer 2), `Λ_(t)`, `Λ_𝔭`, `Λ[1/2]`, `𝒪[G]`, with valuations for (5.3), (5.5). |
| `SamePlace` | 5 | Supersingular locus, point form, Frobenius twist, Atkin–Lehner `σ_Q` and `frobenius_sq` on the coarse special fibre: fields of the same-place input `SamePlaceData` (tex 8479–8492). |
| `SelectorTotal` | 1 | Shows the conductor-one selector covers the full odd filter (tex 8209–8217, 9439–9443), assembling `oddStagedOfParamValues` from parametrization values. |
| `SelmerComplex` | 30 | Nekovář Selmer complexes (4.3) over continuous cochains, with cup products, Shapiro, Mackey (K7), change of conditions, support change and Selmer/switch duality prints. |
| `Skeleton` | 3 | Proves the blueprint node `BranchPackageNode` (Sections 7–9, Appendices E–G) from `Prints`, `KummerCorankZero` and the finer steps `RCSteps`, each stated as one Prop, and with `MissingAddressNode` also `RestrictedConverseGenuine` (`restrictedConverseGenuine_of_steps`). |
| `StageIdent` | 3 | Identifies the App F detector as the finite row at the selected Frobenius place and applies the finite-precision consumer at the selected App F/G stage. |
| `StageJoin` | 3 | Applies the late Fourier sieve (tex 8427–8428, 9477–9479) to the actual theta stage and the lift of (O.4), feeding it to the App F consumers. |
| `StageKummer` | 6 | Contracts the detector's place to the conductor-one field, reduces reference CM data (tex 9265–9291), and assembles the odd wiring with the actual stage map. |
| `StageMap` | 2 | Geometric side of the App F stage evaluation (tex 8378–8398, 9205–9291): one absolute Frobenius place and torsion identification per stage, read at the consumer types. |
| `StageSelector` | 3 | Constructs the field, conductor-one form and genus character of (O.1) (tex 8209–8217, 8261–8266) and the reference genus points for the stage comparison. |
| `Stages` | 21 | App F stage recursion (tex 8246–8405): uniform multiplier, Chebotarev primes, division cocycle, the finite-field Kummer map `κ_M` with Frobenius sign, and the witness stage sequence. |
| `Symbols` | 22 | Typed graphs and coefficient symbols (Section 7, tex 2006–2341) and the App G address constructions, degree count (G.1a), the matrix-tree theorem mod 2, stabilization. |
| `TateWiring` | 4 | The 2-adic Tate image and Kummer layer for Proposition `ex:arith-moving-character` (tex 3500–3702) and step 1 of `ex:arith-finite-heegner`; det = cyclotomic character. |
| `ThetaClose` | 5 | App F on the explicit level order: finite level characters (O.3), neighbour-lattice transport, the mod-`p²` matrix test, exceptional-place support, assembling the actual theta stage. |
| `ThetaCoeff` | 6 | Theta coefficient data: theta blocks at common level, the characteristic-zero lift of (O.4), integer divisions (O.9)–(O.11), Hecke operators and Eisenstein series. |
| `ThetaJoin` | 15 | Assembles the App F theta input for (O.4): level-order coordinates, adelic reduced norm, norm character, Schwartz factors, phase, ternary lattice and neighbour transport. |
| `TorusWeights` | 2 | Weights on individual orbits of the actual (O.7) stage, with local reduced norms and the ideal-norm reading of the finite quadratic character. |
| `TraceLimits` | 13 | App F trace limits (tex 9638–9797): compact trace module, Frobenius density, determinant calculation on Fourier coefficients, quadratic-character separation via radicals, constituent model. |
| `TwistDictionary` | 10 | Proves `ZInQ.Manuscript.RC.PrintsAnalytic.TwistDictionary` (stated in `PrintsAnalytic` as a GLUE statement): for the newform of `E/ℚ` and a fundamental discriminant `D` prime to its level, `a_n(E^(D)) = χ_D(n) a_n(E)` for Mathlib's `L`-function, via local polynomials of twists. |
| `TwoFresh` | 2 | Reduced two-trace vanishing (tex 9741–9745): odd-stage divisibility at a two-fresh index using (O.9), (O.11), with two good Frobenius primes per index. |
| `TypeCoverage` | 2 | Fixed coefficient support of one odd theta stage (tex 9471–9483) and its type (tex 2016–2029), giving arithmetic input to the stage consumers. |
| `Uniform` | 11 | Proposition `ex:limits-uniform-lower-bound`, the uniform lower bound (5.5) with height-one regularity, kernel detection (5.4), derivative switch, and (5.5) + (4.6) ⇒ (3.5). |
| `Visibility` | 9 | App F visibility (O.8) inputs: theta sum (O.4), comparison (O.7), Weil-index relations, Hilbert symbols of (O.5), native-index and torsion bounds, fixed witness. |
| `WeilIndex` | 10 | Explicit local Weil factors and Gauss sums for the extracted form's signed residue character (tex 8646–9004), with real Fresnel normalization and the rational Weil product formula. |
| `Wiring` | 225 | Proves `RestrictedConverseGenuine` from `Prints` and `RCLeaves` (`restrictedConverseGenuine_of_leaves`), wiring the other entries' results into the thirteen skeleton steps (genus partner, (3.5), (O.8), and the rest). |
| `WitnessSpec` | 18 | Finite specialization formula (tex 8392–8398) at the selected conductor-one witness: good reduction at the chosen place, residue fields, Frobenius, twist matching, and (O.2). |
| `X0Branch` | 4 | Constructs the smooth proper rational model of `X₀(N)` at every level `N`, with `Γ₀(N)`-orbit complex points (tex 2836–2844, 2915–2919), via valuative branch comparison. |
| `X0Model` | 6 | Defines the rational model curve of `X₀(N)`, its normalized complex chart, Laurent expansions at infinity, and the rational cusp via specialization (tex 1781–1787, 2915–2919). |
| `X0Model2` | 9 | Analytic inputs for the `X₀(N)` model (tex 2915–2919): `j`-orbit separation, lattice rigidity, Laurent convergence, chart reparametrization, section expansions, and the level-one model. |
| `X0Model3` | 5 | A copy of `X0Branch`'s `X₀(N)` model in its own namespace, plus `Specialize`: pointwise reduction and uniqueness of specialization of the parametrization (tex 2915–2917, 8476–8479, 9265–9291). |

## Notes in `docs/research/`

The section "Pole completeness: the Restricted Converse (`hRC`) and Theorem 5.2" of
[`docs/research/README.md`](../../../../docs/research/README.md) lists the research notes about
Theorem 5.3 and about Theorem 5.2 from it, one line each. Many entries here have a note named
after them, such as [`rc-adelic.md`](../../../../docs/research/rc-adelic.md) for `Adelic/` and
[`rc-o7-actual.md`](../../../../docs/research/rc-o7-actual.md) for `O7Actual/`.
[`pc-from-rc.md`](../../../../docs/research/pc-from-rc.md) and
[`pc-s12.md`](../../../../docs/research/pc-s12.md) record Lean derivations of Theorem 5.2 from
Theorem 5.3 and further hypotheses, and
[`rcleaves-typecheck-1128.md`](../../../../docs/research/rcleaves-typecheck-1128.md) type-checks
statements about fields of `RCLeaves`. The entry for `hRC` in
[`docs/one-proof/OPEN.md`](../../../../docs/one-proof/OPEN.md) gives its Lean statement.
