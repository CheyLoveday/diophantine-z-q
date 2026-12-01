import ZInQKernel.Contrib.OneProof.OddDensity.Assembly
import ZInQKernel.Contrib.OneProof.ThetaSide.Actual

/-!
# The odd density models at the actual theta stages

The odd staged instance `rowOdd …` of the actual theta stages lives on the data
`boundData s (level ℓ)`, whose `a_θ` is set after staging (`rowTheta_aθ`, `rfl`); its theta side
is `rowTheta …` (`rowOdd_T`, `rfl`), whose stage is the visibility of the actual family
(`rowTheta_S`, `rfl`). For the coordinated label data of this instance:

* `oddDensityModels_actual` (PROVED): `OddDensityModels` from the odd inputs at the theta side
  `rowTheta …` itself; the stage models then read the theta series of
  `(O7Assemble.actualFamily …).visibility` (`stageModel_actual_hH`, by definition of the field
  `hH` at that stage).
* `postAddress_actual` (PROVED): `post.address` on the bound data, with the odd density models at
  the actual stages and the even inputs.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Manuscript.RC.OddDensity

open ZInQ.Manuscript.RC.ThetaBound
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin
open ZInQ.Manuscript ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.AddressLeaf
open ZInQ.Manuscript.RC.EvenReading PrintsAnalytic AppE ZInQ.Manuscript.RC.Even

attribute [local irreducible] StageKummer.datumOnModel ringClassArtinEquiv GoodRow.specialFibre

section Actual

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
  (cusps : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ)) ∧ ∀ i, (G i).KillsTranslation L)
  (sel : ∀ D, W.prepared D → (I.selG D).isSome)
  (refs : ∀ i D (hD : W.admissible i D),
    RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD)
  (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
  (hsign : AdmissibleOddSign W.toRCData)

/-- The odd staged instance of the actual theta stages carries the theta side of the actual
stages (PROVED, `rfl`). -/
theorem rowOdd_T' :
    (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign).T =
      rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs :=
  rfl

/-- **The theta series read by a stage model at the actual stages** (PROVED, the field `hH`):
it is the theta series of the visibility of the actual family, by definition of the theta side. -/
theorem stageModel_actual_hH {D : LabelData (boundData s (StageKummer.level ℓ))} {Wc θ : ℕ}
    (P : StageModel (boundData s (StageKummer.level ℓ)) D
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) Wc θ) (x : ℕ) :
    P.E.H x = P.ι (thetaCoeff (actualFamily s hN hcop H F.signs hm
      (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i)) (fibreRow I s F hr π hQ han G relations) θ).visibility
        (x : ℚ)) :=
  P.hH x

variable {I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign}

/-- **The odd density models at the actual theta stages** (PROVED), for the coordinated label
data of the odd staged instance of the actual stages. -/
theorem oddDensityModels_actual (hℓ : 0 < ℓ)
    (hS : StageSupport (boundData s (StageKummer.level ℓ)))
    (hcomp : CompanionLeaf (boundData s (StageKummer.level ℓ)))
    (hU : ¬ (boundData s (StageKummer.level ℓ)).OddEmptyUnit)
    (hJB : (boundData s (StageKummer.level ℓ)).S ⊆
      (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign).B)
    (h : OddInputs (boundData s (StageKummer.level ℓ))
      (CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
        hJB).labelData
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs)) :
    OddDensityModels (boundData s (StageKummer.level ℓ))
      (CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
        hJB).labelData :=
  oddDensityModels_coord hℓ hS hcomp hU _ hJB h

/-- **`post.address` at the actual theta stages** (PROVED): on the data with `a_θ` set after
staging, from the inputs of `postAddress_of_models`, with the odd density models from stage
models at the theta side of the actual stages. -/
theorem postAddress_actual (hWN : WaldspurgerNonvanishing)
    (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) (hLS : Nonvanishing.FromRC8.LevelSupport) (hℓ : 0 < ℓ)
    (hS : StageSupport (boundData s (StageKummer.level ℓ)))
    (hcomp : CompanionLeaf (boundData s (StageKummer.level ℓ)))
    (hJB : (boundData s (StageKummer.level ℓ)).S ⊆
      (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign).B)
    (hNorm : LstarNormalized (boundData s (StageKummer.level ℓ)).toRCData)
    (hodd : ∀ hU : ¬ (boundData s (StageKummer.level ℓ)).OddEmptyUnit,
      OddInputs (boundData s (StageKummer.level ℓ))
        (CoordInputs.ofStaged hℓ hS hcomp hU
          (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
          hJB).labelData
        (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs))
    (heven : ∀ hU : ¬ (boundData s (StageKummer.level ℓ)).OddEmptyUnit,
      EvenInputs (CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign) hJB)) :
    ¬ (boundData s (StageKummer.level ℓ)).OddEmptyUnit →
      AddressDensityLeaf (boundData s (StageKummer.level ℓ)) :=
  postAddress_of_stageModels hWN hW hR hB hH hLS hℓ hS hcomp _ hJB hNorm hodd heven

end Actual

end ZInQ.Manuscript.RC.OddDensity
