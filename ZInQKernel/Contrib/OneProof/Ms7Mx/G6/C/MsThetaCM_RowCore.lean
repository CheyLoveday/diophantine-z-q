import ZInQKernel.Contrib.OneProof.MsThetaCM.RowCore
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_StageCore
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_Arithmetic

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsThetaCM.RowCore` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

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

variable {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W) {L : ℕ} (s : StageKummer.SetupNC I L)
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (F : ConsumerNewformNC I) (hr : ∃ c : ℚ, (c : ℂ) = I.κ)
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
  (J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i))
  (O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i))
  (G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) π hQ))
  (relations : ∀ i, (G i).Relations ap)
  (sel : ∀ D, W.prepared D → (I.selG D).isSome)
  (i : ℕ) (D : ℤ) (hD : W.admissible i D)
/-- **The selected-row inputs with the diagram core**: as `RowReferenceNC`, with `CMDiagramCore` in
place of `CMDiagram`. -/
structure RowReferenceCoreNC where
  /-- The selected field inside the quaternion algebra at this stage. -/
  embedding :
    let t := StageKummer.chosenDatumNC (I := I) (D := (D.toNat : ℤ))
      (selectedRowNC s sel i D hD).val
    let := t.field
    let := t.nf
    t.K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ))
  /-- The orientation of the reference reduction. -/
  ref : Orientations (StageKummer.level ℓ).primeFactors.card
  /-- The coarse CM reductions. -/
  r : let t := (selectedRowNC s sel i D hD).val
    let A := admissibleNatAtNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations) i D hD
    (supportAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations i) A t).classGroup → (X i).Point
  /-- Geometric conductor-one reduction compared with the reference orbit. -/
  hCM : let t := (selectedRowNC s sel i D hD).val
    let S := fibreRowNC I s F hr π hQ han G relations i
    let A := admissibleNatAtNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations) i D hD
    ∀ c, r c = ((J i).idealClasses (Visibility.ThetaStage.zc
      (orbitsAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i)) S
          A t embedding
        (chartAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i)) S
            A t embedding)
        (realizationsAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators
            (O i)) S A t
          embedding)).param (ref, c))).val
  /-- The core of the integral CM diagram. -/
  diagramCore : let t := (selectedRowNC s sel i D hD).val
    let S := fibreRowNC I s F hr π hQ han G relations i
    let A := admissibleNatAtNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations) i D hD
    CMDiagramCore (C := EcurveZ ℓ) (StageKummer.chosenDatumNC (I := I) (D := (D.toNat : ℤ)) t)
      (StageKummer.placeNC s i)
      (StageKummer.chosenDatumPlaceNC s i t
        (show stageTest s.q i (D.toNat : ℤ) from A.detecting))
      (StageKummer.goodAtNC s i) π hQ (G i) r
      (artinLabelAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O
          i)) S A t)

/-- The selected-row inputs from their core (definition). -/
def RowReferenceCoreNC.toRowReference
    (P : RowReferenceCoreNC I s F hr π hQ han hN hcop H hm J O G relations sel i D hD) :
    RowReferenceNC I s F hr π hQ han hN hcop H hm J O G relations sel i D hD where
  embedding := P.embedding
  ref := P.ref
  r := P.r
  hCM := P.hCM
  diagram := P.diagramCore.toCMDiagram

end Core

end ZInQ.Manuscript.RC.MsThetaCM
