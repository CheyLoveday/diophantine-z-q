import ZInQKernel.Contrib.OneProof.ThetaSide.Actual
import ZInQKernel.Contrib.OneProof.GenusData.BirchManin

/-!
# The faithful theta-side input

`ThetaSideFaithful I s` collects, for a genus instance `I` and a witness/detector setup `s`, the
inputs from which the theta side of (O.7) is built at the actual stages of `s`. It contains no
theta stage, no comparison core and no coefficient congruence: these are produced
(`ThetaSideFaithful.theta`, `ThetaSideFaithful.core`), with

* the stage `T.S θ := (O7Assemble.actualFamily …).visibility` by definition (`theta_S`);
* the comparison core from the actual rows (`AtkinSign.actualRowFamily`) at every admissible row;
* `aθ := c₀ · 2^{ω(N)} · λ` set after staging, for the level `N` of `E_ℓ` (`theta_aθ`);
* every admissible row carrying the selected Heegner datum (`sel`, through `selectedRow`);
* the phase relation used by the recurrence consumer, for the coefficients of the same stage and
  the same phase (`downstream_phase`).

Fields and their kinds (as recorded in the repository and in the design):

* `hr` (rational scale) and `sel` (row-total selection): consequences of the genus leaves; both
  are discharged for the genus instance from the printed leaves (`hr_genusData`,
  `sel_genusData`).
* `F`: the consumer's newform (`AtkinPin.consumerNewform` from modularity in newform form).
* `m`, `H`, `hm`, `hcop`, `hN`: the arithmetic of the discriminant and the stage primes.
* `J`: the Jetchev–Kane class-set comparison (§§1.1–1.2, 2.5; journal pages to be checked).
* `O`: the operator comparison over `J` (`hecke`, `atkin` and `frobenius`: the manuscript's Hecke
  behaviour of `P_M`, tex 8480–8492 and 9331–9358; asserted in the manuscript, not derived here).
* `G`, `relations`: the good integral rows and the Hecke packets (moduli model, Néron model,
  Hecke behaviour of `P_M`; manuscript and glue).
* `elkik`: Elkik's theorem (Astérisque 183, p. 59). `kills`: the multiplier kills the cusp
  translation.
* `refs`: per admissible row, the embedding of the selected field (Voight, Prop. 14.6.7, p. 224),
  the reference orientation, the CM reductions and their orbit identification (Cornut–Jetchev,
  Cor. 4.1 and §3.6; journal pages to be checked), and the integral CM diagram (Cornut–Jetchev
  §4.10 and the manuscript's CM reduction data).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.ThetaBound

open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin

/-- **The faithful theta-side input** at a setup `s`: the geometric and arithmetic inputs of
the actual (O.7) chain, at the rational parametrization of the scale of `I`. -/
structure ThetaSideFaithful {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ}
    (s : StageKummer.Setup I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic] : Type 1 where
  /-- The scale of `I` is rational. -/
  hr : ∃ c : ℚ, (c : ℂ) = I.κ
  /-- The genus selection has a value at every prepared parameter. -/
  sel : ∀ D, W.prepared D → (I.selG D).isSome
  /-- The consumer's newform. -/
  F : ConsumerNewform I
  /-- `m = -h_*` as a natural number. -/
  m : ℕ
  hm : (m : ℤ) = -W.hstar
  hN : 0 < StageKummer.level ℓ
  hcop : ∀ i, (StageKummer.level ℓ).Coprime (s.q.stage i).p
  /-- The discriminant data at every stage prime. -/
  H : ∀ i, DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p
  /-- The eigenvalues of the Hecke packets. -/
  ap : ℕ → ℤ
  /-- The coarse special fibres. -/
  X : ℕ → PMAdelic.CoarseFibre
  /-- Jetchev–Kane at every stage prime. -/
  J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i)
  /-- The operator comparison over `J` at every stage prime (Hecke, Atkin–Lehner, Frobenius). -/
  O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i)
  /-- The base rings of the integral rows. -/
  R : ℕ → Type
  [ring : ∀ i, CommRing (R i)]
  [alg : ∀ i, Algebra (R i) ℚ]
  /-- The good integral rows over the rational parametrization at the scale of `I`. -/
  G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) (scaleπ I hr) (scaleQ I hr))
  /-- The Hecke packets of the rows. -/
  relations : ∀ i, (G i).Relations ap
  /-- Elkik's theorem at the level. -/
  elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
    (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))
  /-- The multiplier kills the cusp translation at every row. -/
  kills : ∀ i, (G i).KillsTranslation L
  /-- The selected-row inputs at every admissible row. -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReference I s F hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr) hN hcop H hm J O G relations
      sel i D hD

attribute [instance] ThetaSideFaithful.ring ThetaSideFaithful.alg

namespace ThetaSideFaithful

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- The coefficient ring of the actual stages. -/
abbrev Coeff : Type := Coefficients Φ.hN (Φ.H 0) Φ.F.signs

/-- **The actual theta stage at `θ`** (definition). -/
abbrev stage (i : ℕ) :
    StageAt Φ.Coeff (StageKummer.level ℓ) (W.Mθ i) Φ.hN (-W.hstar) :=
  actualStages I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H
    Φ.hm Φ.J Φ.O Φ.G Φ.relations i

/-- **The theta side** (definition), on the data with `aθ` bound after staging. -/
def theta : ThetaSide (boundData s (StageKummer.level ℓ)).toRCData Φ.Coeff :=
  rowTheta I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm
    Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ Φ.sel Φ.refs

/-- **Faithfulness guard**: `T.S θ` is the repository's actual stage, by definition (PROVED,
`rfl`). -/
theorem theta_S (i : ℕ) :
    Φ.theta.S i = (actualFamily s Φ.hN Φ.hcop Φ.H Φ.F.signs Φ.hm
      (fun i => adaptComparison (Φ.J i)) (fun i => adaptOperators (Φ.O i))
      (fibreRow I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr) Φ.G Φ.relations)
      i).visibility :=
  rfl

/-- The stage of the theta side is `Φ.stage θ` (PROVED, `rfl`). -/
theorem theta_S' (i : ℕ) : Φ.theta.S i = (Φ.stage i).visibility := rfl

omit [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] in
/-- The bound coefficient (PROVED, `rfl`). -/
theorem theta_aθ (i : ℕ) (D : ℤ) :
    (boundData s (StageKummer.level ℓ)).aθ i D =
      (Odd.c0 : ℤ) * 2 ^ (StageKummer.level ℓ).primeFactors.card *
        lamOf W.Mθ L I.selG s.ev i D :=
  rfl

/-- The actual rows (definition). -/
abbrev rows (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    DatumAt (Φ.stage i) D (lamOf W.Mθ L I.selG s.ev i D) :=
  actualRowsAt I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H
    Φ.hm Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ Φ.sel Φ.refs i D hD

/-- The phase of the theta side is the reference phase of the actual row (PROVED). -/
theorem theta_ζ (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    Φ.theta.ζ i D = (Φ.rows i D hD).weights.phase (Φ.rows i D hD).reference :=
  boundThetaSide_ζ s _ _ _ i D hD

variable (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
  (hsign : AdmissibleOddSign W.toRCData)

/-- **The comparison core at the actual stage** (definition), for every admissible row. -/
def core (θ : ℕ) (D : ℤ) (hD : W.admissible θ D) :
    ComparisonCore (Φ.theta.S θ) (W.Mθ θ) (-W.hstar) D (StageKummer.level ℓ).primeFactors.card
      (lamOf W.Mθ L I.selG s.ev θ D) (Φ.theta.ζ θ D) :=
  rowCore I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm
    Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ Φ.sel Φ.refs hL hsign θ D hD

/-- **The odd staged instance** with the theta side `Φ.theta` (definition). -/
def odd : OddStagedInstance (boundData s (StageKummer.level ℓ)) :=
  rowOdd I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm
    Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ Φ.sel Φ.refs hL hsign

/-- The instance carries `Φ.theta` (PROVED, `rfl`). -/
theorem odd_T : (Φ.odd hL hsign).T = Φ.theta := rfl

/-- **The phase relation of the recurrence consumer, for the same stage and phase** (PROVED): the
coefficient of the actual stage at `mD`, reduced modulo `2^M`, is the reduction of
`ζ · aθ` for the phase `ζ` of the theta side and the bound `aθ`. This is the `hphase` premise of
`Wiring.oddStageSource_of_leaves` for the coefficients of `Φ.stage`. -/
theorem downstream_phase (θ : ℕ) (D : ℤ) (hD : W.admissible θ D) :
    Ideal.Quotient.mk (Ideal.span {(2 : Φ.Coeff) ^ W.Mθ θ})
        (thetaCoeff (Φ.theta.S θ) ((-W.hstar * D : ℤ) : ℚ)) =
      Ideal.Quotient.mk (Ideal.span {(2 : Φ.Coeff) ^ W.Mθ θ})
        (Φ.theta.ζ θ D * ((boundData s (StageKummer.level ℓ)).aθ θ D : Φ.Coeff)) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have h := Φ.theta.coeff θ D hD
  rw [← dvd_neg, neg_sub]
  exact h

end ThetaSideFaithful

/-! ## The genus instance from the printed leaves -/

section GenusData

open GenusData OddStagedLeaf

/-- The genus instance from the leaves has a rational scale (PROVED). -/
theorem hr_genusData (Lv : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) :
    ∃ c : ℚ, (c : ℂ) = (genusOddInstance_of_leaves Lv hℓ W hW N).κ :=
  (paramInputs Lv hℓ W hW N).hr

/-- The genus instance from the leaves selects a datum at every prepared parameter, without a
rank condition (PROVED). -/
theorem sel_genusData (Lv : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) :
    ∀ D, (genusData Lv hℓ W hW N).prepared D →
      ((genusOddInstance_of_leaves Lv hℓ W hW N).selG D).isSome := fun D hD =>
  Gz34Instance.selectGenus_isSome _ _ (CMScope.genusValues (paramInputs Lv hℓ W hW N))
    ((genusOddInstance_of_leaves Lv hℓ W hW N).hprep D hD)

/-- Both carry over to the data built at a stage sequence (PROVED). -/
theorem sel_restage {ℓ : ℕ} {V : WData ℓ} (I : GenusOddInstance V)
    (sel : ∀ D, V.prepared D → (I.selG D).isSome) {At : ℕ → ℕ → Prop} {cw : ℕ}
    {B : Finset ℕ} (q : StageSequence At cw B) :
    ∀ D, (withStages V q V.prepared).prepared D → ((restageInstance I q).selG D).isSome :=
  sel

theorem hr_restage {ℓ : ℕ} {V : WData ℓ} (I : GenusOddInstance V)
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) {At : ℕ → ℕ → Prop} {cw : ℕ}
    {B : Finset ℕ} (q : StageSequence At cw B) :
    ∃ c : ℚ, (c : ℂ) = (restageInstance I q).κ :=
  hr

end GenusData

/-! ## The odd leaf at the built staged setup from the faithful input -/

open OddStagedLeaf in
/-- **The odd staged instance from the printed inputs and the faithful theta-side input**
(PROVED): at the built staged setup, the faithful input gives the odd staged instance on the data
whose `aθ` is set after staging (`aθ := c₀ · 2^{ω(N)} · λ`, `N` the level of `E_ℓ`), with theta
side `Φ.theta`: its stages are the actual ones by definition, its coefficient congruence and its
comparison cores come from the actual rows. -/
theorem nonempty_oddStagedInstance_of_faithful (P : Prints) (hBFH : PrintsAnalytic.BFHTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (hSerre : SerreThm3) (hCM : CMjInteger)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    {V : WData ℓ} (I : GenusOddInstance V) {Sunit : Finset ℕ}
    (hprepV : V.prepared = preparedSeparated Sunit V.S) (hSp : ∀ p ∈ V.S, p.Prime)
    (hunit : Sunit ⊆ V.S) (hbase : S0 ℓ ⊆ Sunit)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (Φ : ThetaSideFaithful (restageInstance I (builtSetup P hBFH shim car fal hSerre hCM hadm
      hSel I hprepV hSp hunit hbase hpq hp hq L₀ hL₀).q)
      (builtSetup P hBFH shim car fal hSerre hCM hadm hSel I hprepV hSp hunit hbase hpq hp hq
        L₀ hL₀).setup) :
    Nonempty (OddStagedInstance (boundData (builtSetup P hBFH shim car fal hSerre hCM hadm hSel
      I hprepV hSp hunit hbase hpq hp hq L₀ hL₀).setup (StageKummer.level ℓ))) :=
  ⟨Φ.odd (multiplierKillsNativeTorsion_Ecurve I.f I.Lat I.κ V.hstar hpq hp hq L₀ hL₀)
    (admissibleOddSign_withStages (bfhTwistSign_of_fields P shim car fal) P.bcdt hadm.1
      (rootNumberNode_proof P ℓ hadm hSel) hprepV hbase _)⟩

end ZInQ.Manuscript.RC.ThetaBound
