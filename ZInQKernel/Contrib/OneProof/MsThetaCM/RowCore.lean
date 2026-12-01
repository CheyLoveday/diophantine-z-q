import ZInQKernel.Contrib.OneProof.MsThetaCM.DiagramCore

/-!
# Selected-row inputs and theta-side leaves with the diagram core

`RowReferenceCore` is `ThetaBound.RowReference` with the integral CM diagram replaced by its core
(`CMDiagramCore`: the diagram without `base` and `targetOver`, which are proved).
`ThetaLeavesEC` is `ThetaLeavesE` (eigenvalue `a_q(E_ℓ)`) with these selected-row inputs; it gives
`ThetaLeavesE` and hence the odd staged instance.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.MsThetaCM

open ThetaBound PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin

section Core

variable {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (F : ConsumerNewform I) (hr : ∃ c : ℚ, (c : ℂ) = I.κ)
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  (han : ∀ τ : UpperHalfPlane, projectiveValue
    (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp π hQ).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ τ)
  {R : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, Algebra (R i) ℚ]
  {m : ℕ} (hN : 0 < StageKummer.level ℓ)
  (hcop : ∀ i, (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : ∀ i, DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p)
  (hm : (m : ℤ) = -W.hstar) {ap : ℕ → ℤ} {X : ℕ → PMAdelic.CoarseFibre}
  (J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i))
  (O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i))
  (G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) π hQ))
  (relations : ∀ i, (G i).Relations ap)
  (sel : ∀ D, W.prepared D → (I.selG D).isSome)
  (i : ℕ) (D : ℤ) (hD : W.admissible i D)

/-- **The selected-row inputs with the diagram core**: as `RowReference`, with `CMDiagramCore` in
place of `CMDiagram`. -/
structure RowReferenceCore where
  /-- The selected field inside the quaternion algebra at this stage. -/
  embedding :
    let t := StageKummer.chosenDatum (I := I) (D := (D.toNat : ℤ))
      (selectedRow s sel i D hD).val
    let := t.field
    let := t.nf
    t.K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ))
  /-- The orientation of the reference reduction. -/
  ref : Orientations (StageKummer.level ℓ).primeFactors.card
  /-- The coarse CM reductions. -/
  r : let t := (selectedRow s sel i D hD).val
    let A := admissibleNatAt s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations) i D hD
    (supportAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations i) A t).classGroup → (X i).Point
  /-- Geometric conductor-one reduction compared with the reference orbit. -/
  hCM : let t := (selectedRow s sel i D hD).val
    let S := fibreRow I s F hr π hQ han G relations i
    let A := admissibleNatAt s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations) i D hD
    ∀ c, r c = ((J i).idealClasses (Visibility.ThetaStage.zc
      (orbitsAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i)) S
          A t embedding
        (chartAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i)) S
            A t embedding)
        (realizationsAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators
            (O i)) S A t
          embedding)).param (ref, c))).val
  /-- The core of the integral CM diagram. -/
  diagramCore : let t := (selectedRow s sel i D hD).val
    let S := fibreRow I s F hr π hQ han G relations i
    let A := admissibleNatAt s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations) i D hD
    CMDiagramCore (C := EcurveZ ℓ) (StageKummer.chosenDatum (I := I) (D := (D.toNat : ℤ)) t)
      (StageKummer.place s i)
      (StageKummer.chosenDatumPlace s i t
        (show stageTest s.q i (D.toNat : ℤ) from A.detecting))
      (StageKummer.goodAt s i) π hQ (G i) r
      (artinLabelAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O
          i)) S A t)

/-- The selected-row inputs from their core (definition). -/
def RowReferenceCore.toRowReference
    (P : RowReferenceCore I s F hr π hQ han hN hcop H hm J O G relations sel i D hD) :
    RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD where
  embedding := P.embedding
  ref := P.ref
  r := P.r
  hCM := P.hCM
  diagram := P.diagramCore.toCMDiagram

end Core

/-! ## The leaves with eigenvalue `a_q(E_ℓ)` and the diagram core -/

/-- **The theta-side leaves with the eigenvalue of `E_ℓ` and the diagram core**. -/
structure ThetaLeavesEC (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome) : Type 1 where
  /-- The coarse special fibres. -/
  X : ℕ → PMAdelic.CoarseFibre
  /-- Jetchev–Kane at every stage prime. -/
  J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ i) (X i)
  /-- The operator comparison over `J` at every stage prime (Hecke, Atkin–Lehner, Frobenius). -/
  O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ i) (X i) (J i)
  /-- The base rings of the integral rows. -/
  R : ℕ → Type
  [ring : ∀ i, CommRing (R i)]
  [alg : ∀ i, Algebra (R i) ℚ]
  /-- The good integral rows over the rational parametrization at the scale of `I`. -/
  G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) (scaleπ I hr) (scaleQ I hr))
  /-- The Hecke packets of the rows, with the eigenvalue `a_q(E_ℓ)`. -/
  relations : ∀ i, (G i).Relations (aqE ℓ)
  /-- Elkik's theorem at the level. -/
  elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
    (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))
  /-- The multiplier kills the cusp translation at every row. -/
  kills : ∀ i, (G i).KillsTranslation L
  /-- The selected-row inputs, with the diagram core, at every admissible row. -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReferenceCore I s (consumerNewform I hM) hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr)
      (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ) (discAt s) (hmAt I) J O G relations sel i D hD

attribute [instance] ThetaLeavesEC.ring ThetaLeavesEC.alg

/-- The leaves with the diagram core give `ThetaLeavesE` (definition). -/
def ThetaLeavesEC.toThetaLeavesE {P : Prints} {hM : PrintsAnalytic.ModularNewform} {ℓ : ℕ}
    {hℓ : 0 < ℓ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (Λ : ThetaLeavesEC P hM hℓ I s hr sel) : ThetaLeavesE P hM hℓ I s hr sel where
  X := Λ.X
  J := Λ.J
  O := Λ.O
  R := Λ.R
  G := Λ.G
  relations := Λ.relations
  elkik := Λ.elkik
  kills := Λ.kills
  refs i D hD := (Λ.refs i D hD).toRowReference

/-- The eigenvalue of the theta side from `ThetaLeavesEC` is `a_q(E_ℓ)` (PROVED, `rfl`). -/
theorem ThetaLeavesEC.toFaithful_ap {P : Prints} {hM : PrintsAnalytic.ModularNewform} {ℓ : ℕ}
    {hℓ : 0 < ℓ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (Λ : ThetaLeavesEC P hM hℓ I s hr sel) :
    Λ.toThetaLeavesE.toThetaLeaves.toFaithful.ap = aqE ℓ := rfl

open GenusData OddStagedLeaf in
/-- **The odd staged instance of `E_ℓ` from `ThetaLeavesEC`** (PROVED). -/
theorem nonempty_oddStagedInstance_of_thetaLeavesEC (Lv : GenusLeaves)
    (hBFH : PrintsAnalytic.BFHTheorem) (hSerre : SerreThm3)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hBM : BirchManinRational (Ecurve ℓ)) (W : WData ℓ) (hW : GenusConventions W)
    {Sunit : Finset ℕ} (hprepV : W.prepared = preparedSeparated Sunit W.S)
    (hunit : Sunit ⊆ W.S) (hbase : S0 ℓ ⊆ Sunit)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (Λ : ThetaLeavesEC Lv.P Lv.modularNewform hadm.1
      (leafInstance Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)
      (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).setup
      (leafHr Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)
      (leafSel Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)) :
    Nonempty (OddStagedInstance (boundData
      (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).setup
      (StageKummer.level ℓ))) :=
  nonempty_oddStagedInstance_of_thetaLeavesE Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase
    hpq hp hq L₀ hL₀ Λ.toThetaLeavesE

end ZInQ.Manuscript.RC.MsThetaCM
