import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Rows

/-!
# The theta-side leaves with constructed rows and packets

`ThetaRowLeaves` is `MsThetaCM.ThetaLeavesEC` with the coarse fibres, the Jetchev–Kane comparison,
the base rings, the good integral rows and their Hecke packets no longer free:

* the coarse fibre at stage `i` is the coarse special fibre of the pinned model
  (`modelFibre`), whose points are the quadratic points of the special fibre;
* the Jetchev–Kane comparison is assembled from Ribet 1990, Prop. 3.3 (`classes`, `heckeCompat`,
  `atkinCompat`) and Gross 1987 / Cornut–Jetchev §4.8 (`frobeniusCompat`) (`StageRowLeaves`);
* the base ring is `ℤ_(p)` and the row is `GoodRowWire.stageRow` (`rowAt`), with reading the
  Weierstrass reduction (`rowAt_read`);
* the Hecke packets are the extended Hecke correspondences, with generic chart the Hecke
  correspondence; their eigenvalue is `a_q(E_ℓ)`, and the Hecke identity of every packet is proved
  (`relationsAt`), from the analytic Hecke relation (`analyticHecke_E`, PROVED at the primes of good
  reduction) and detection by complex points.

What remains as inputs:

* `tame` (`TameExclusion`): the hypothesis of the repository's pinned model, `ℓ ∤ N φ(N)`;
* `stage`: the printed leaves at each stage (`StageRowLeaves`);
* `goodOff`: `E_ℓ` has good reduction at every prime not dividing the level (statement; it is used to
  apply the Hecke relation of `L(E_ℓ, s)` at every prime `q ∤ N`);
* `detect`: detection by complex points on the generic chart of each packet (statement; reduced to
  one dominant complex point by `complexPointsDetect_of_dominantPoint`);
* `elkik`, `kills`, `refs`: unchanged from `ThetaLeavesEC`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.Ms2ThetaRows

open PMWire PMGeometry PreparedParam ThetaBound MsThetaCM O7Actual O7Assemble O7Orbits O7Residual
  ThetaClose AtkinPin PicardFibers Eichler Adelic ThetaJoin
open ZInQ.Manuscript.RC.GoodReduction (generic)

/-- **Good reduction away from the level** (statement): `E_ℓ` has good reduction at the place of
every prime not dividing the newform level `N`. Printed form: the newform level is the conductor
(Carayol, *Sur les représentations ℓ-adiques associées aux formes modulaires de Hilbert*, Ann. Sci.
ÉNS 19 (1986), Théorème A), and the conductor exponent vanishes exactly at the primes of good
reduction (Serre–Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968); Ogg's formula)
(all UNREAD here). The manuscript uses it implicitly when it writes `a_p(E)` as the eigenvalue at
every `p ∤ N ℓ₀`. -/
def GoodReductionOffLevel (ℓ : ℕ) [NeZero (StageKummer.level ℓ)] : Prop :=
  ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
    ¬ Rat.HeightOneSpectrum.natGenerator v ∣ StageKummer.level ℓ →
    HasGoodReduction (v.adicCompletionIntegers ℚ) ((Ecurve ℓ).baseChange (v.adicCompletion ℚ))

section Leaves

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] {hr : ∃ c : ℚ, (c : ℂ) = I.κ}

/-- The origin of the parametrization at the scale of `I`: the image of the cusp at infinity has
value zero (PROVED, `ThetaBound.stageZero'`). -/
theorem scaleOrigin (hr : ∃ c : ℚ, (c : ℂ) = I.κ) :
    ∃ o : Spec (.of ℚ) ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading, projectiveValue o = 0 :=
  ⟨_, stageZero' I hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr)⟩

/-- The analytic Hecke relation at every good prime of a stage, from `GoodReductionOffLevel`
(PROVED). -/
theorem analyticHecke_stage (hgood : GoodReductionOffLevel ℓ) (i : ℕ) (q : ℕ) (hq : q.Prime)
    (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) :
    AnalyticHecke q (phiAn ((EcurveZ ℓ)⁄ℚ)
      (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ) (aqE ℓ q) :=
  analyticHecke_E I hq fun v hv => hgood v (hv ▸ fun h => hg (dvd_mul_of_dvd_left h _))

variable (s hr)

/-- The rows from the stage leaves (definition). -/
abbrev rows (hB : TameExclusion s) (Λ : ∀ i, StageLeavesAt s hB i) (i : ℕ) :=
  rowAt s hB (scaleπ I hr) (scaleQ I hr) (Λ i)

/-- The Hecke packets of the rows from the stage leaves (definition). -/
abbrev relations (hB : TameExclusion s) (Λ : ∀ i, StageLeavesAt s hB i)
    (hgood : GoodReductionOffLevel ℓ)
    (detect : ∀ i q (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) x
      (hx : x ∈ (modelFibre (Λ i).hecke).ss),
      ComplexPointsDetect ((generic _ ℚ).obj ((Λ i).hecke.packet q hq hg x hx).B)
        (rows s hr hB Λ i).genericE) (i : ℕ) :
    (rows s hr hB Λ i).Relations (aqE ℓ) :=
  relationsAt s hB (scaleπ I hr) (scaleQ I hr) (Λ i) (scale_an I hr) (scaleOrigin hr)
    (analyticHecke_stage hgood i) (detect i)

end Leaves

/-- **The theta-side leaves with constructed rows and Hecke packets** (LEAVES). -/
structure ThetaRowLeaves (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome) : Type 1 where
  /-- The hypothesis of the pinned model: the stages avoid the primes of `N φ(N)`. -/
  tame : TameExclusion s
  /-- The printed leaves at each stage: supersingular locus and extended Hecke correspondences
  (Deligne–Rapoport, Katz–Mazur, Shimura), Ribet 1990 Prop. 3.3, Gross 1987. -/
  stage : ∀ i, StageLeavesAt s tame i
  /-- Good reduction of `E_ℓ` at every prime not dividing the level. -/
  goodOff : GoodReductionOffLevel ℓ
  /-- Detection by complex points on the generic chart of each packet. -/
  detect : ∀ i q (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) x
    (hx : x ∈ (modelFibre (stage i).hecke).ss),
    ComplexPointsDetect ((generic _ ℚ).obj ((stage i).hecke.packet q hq hg x hx).B)
      (rows s hr tame stage i).genericE
  /-- Elkik's theorem at the level. -/
  elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
    (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))
  /-- The multiplier kills the cusp translation at every row. -/
  kills : ∀ i, (rows s hr tame stage i).KillsTranslation L
  /-- The selected-row inputs, with the diagram core, at every admissible row. -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReferenceCore I s (consumerNewform I hM) hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr)
      (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ) (discAt s) (hmAt I)
      (fun i => (stage i).jetchevKane) (fun i => (stage i).operatorComparison)
      (rows s hr tame stage)
      (relations s hr tame stage goodOff detect) sel i D hD

namespace ThetaRowLeaves

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform} {ℓ : ℕ} {hℓ : 0 < ℓ}
  {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
  (Λ : ThetaRowLeaves P hM hℓ I s hr sel)

/-- **The leaves `ThetaLeavesEC` from the constructed rows and packets** (definition). -/
def toThetaLeavesEC : ThetaLeavesEC P hM hℓ I s hr sel where
  X i := modelFibre (Λ.stage i).hecke
  J i := (Λ.stage i).jetchevKane
  O i := (Λ.stage i).operatorComparison
  R i := LocalIntegers (s.q.stage i).p
  G := rows s hr Λ.tame Λ.stage
  relations := relations s hr Λ.tame Λ.stage Λ.goodOff Λ.detect
  elkik := Λ.elkik
  kills := Λ.kills
  refs := Λ.refs

/-- **Faithfulness guards** (PROVED, `rfl`): the rows of the theta side are the constructed rows,
their reading is the Weierstrass reduction, and the eigenvalue is `a_q(E_ℓ)`. -/
theorem toThetaLeavesEC_G (i : ℕ) :
    Λ.toThetaLeavesEC.G i = rowAt s Λ.tame (scaleπ I hr) (scaleQ I hr) (Λ.stage i) := rfl

theorem toThetaLeavesEC_read (i : ℕ) :
    (Λ.toThetaLeavesEC.G i).read =
      ModelTarget.read (s.q.stage i).p (EcurveZ ℓ) (ResidueAt (StageKummer.place s i))
        (ModelGeneric5.stagePrime_five_le s i) (StageKummer.goodAt s i) := rfl

theorem toThetaLeavesEC_ap :
    Λ.toThetaLeavesEC.toThetaLeavesE.toThetaLeaves.toFaithful.ap = aqE ℓ := rfl

end ThetaRowLeaves

open GenusData OddStagedLeaf in
/-- **The odd staged instance of `E_ℓ` from the constructed rows and packets** (PROVED). -/
theorem nonempty_oddStagedInstance_of_thetaRowLeaves (Lv : GenusLeaves)
    (hBFH : PrintsAnalytic.BFHTheorem) (hSerre : SerreThm3)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hBM : BirchManinRational (Ecurve ℓ)) (W : WData ℓ) (hW : GenusConventions W)
    {Sunit : Finset ℕ} (hprepV : W.prepared = preparedSeparated Sunit W.S)
    (hunit : Sunit ⊆ W.S) (hbase : S0 ℓ ⊆ Sunit)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (Λ : ThetaRowLeaves Lv.P Lv.modularNewform hadm.1
      (leafInstance Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)
      (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).setup
      (leafHr Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)
      (leafSel Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)) :
    Nonempty (OddStagedInstance (boundData
      (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).setup
      (StageKummer.level ℓ))) :=
  nonempty_oddStagedInstance_of_thetaLeavesEC Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit
    hbase hpq hp hq L₀ hL₀ Λ.toThetaLeavesEC

end ZInQ.Manuscript.RC.Ms2ThetaRows
