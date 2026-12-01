import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.LeafData

/-!
# Lane N4-ODD: the odd constituent package from the shared printed leaves

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976; 9524–9548, 9600–9873) at the actual theta
stage of App G.

* `oddConstituentInputs_of_leaves`, `constituentPackage_of_leaves` (definitions): the corrected
  package `OddPackage` at an odd stage whose character ring is `𝒪_v`, from the printed leaves
  `ModularGaloisLeaves`, a coefficient field `CoeffRealization V` (INFRA, reused from the even
  lane) and the manuscript inputs `OddBUForm`, `OddThetaJForm`. The representations of the
  constituents are those of the leaves (`Even.eigenSystem`), the coordinates of `θ B_U`, `θ Θ_J`
  come from `Even.exists_globalDecomp`, `TwoFreshEven` and the radical detection are PROVED.
* `actualPlace` : the coefficient place of the actual stages (`ThetaClose.coefficientPlace`,
  above two by `ThetaClose.coefficientPlace_over_two`).
* `oddDensityModels_of_leaves` (PROVED): `OddDensityModels` at the actual stages from the leaves,
  one coefficient field at the coefficient place of the actual stages, the stage-side inputs,
  and `OddBUForm`, `OddThetaJForm` at the actual stages, eventually on the ultrafilter for
  every cutoff.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Symbols
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12 ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.OddDensity ZInQ.Manuscript.RC.MsOddModel
open ZInQ.Manuscript.RC.Ms2Constituents.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary Filter

section Generic

variable {ℓ : ℕ} {W : WData ℓ} {D : LabelData W} {F : IntermediateField ℚ ℂ} [NumberField F]
  {V : Place F} {N : ℕ} {hN : 0 < N} {Wc θ : ℕ}
  {st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N (W.Mθ θ) hN (-W.hstar)}

/-- **The constituent inputs at the stage from the leaves** (definition). -/
def oddConstituentInputs_of_leaves (h : ModularGaloisLeaves) (R : CoeffRealization V)
    (hB : OddBUForm (D.T₁ θ) st W.δo Wc) (hJ : OddThetaJForm (D.T₁ θ) st)
    (hgood : ∀ r, (D.T₁ θ).Good r → (actualS (ιR R) st).Good r) :
    OddConstituentInputs W D Wc θ st where
  Oc := R.R
  ι := ιR R
  coords := oddCoordData_of_leaves R h _ hB hJ hgood
  localData := oddLocalData_of_leaves R h _ hB hJ hgood

/-- **The corrected odd constituent package from the leaves** (definition). -/
def constituentPackage_of_leaves (h : ModularGaloisLeaves) (R : CoeffRealization V)
    (hB : OddBUForm (D.T₁ θ) st W.δo Wc) (hJ : OddThetaJForm (D.T₁ θ) st)
    (hgood : ∀ r, (D.T₁ θ).Good r → (actualS (ιR R) st).Good r) : OddPackage W D Wc θ st :=
  oddPackage_of_coords (oddConstituentInputs_of_leaves h R hB hJ hgood)

end Generic

/-- **The coefficient place of the actual stages** (above two). -/
def actualPlace {m N ell : ℕ} [Fact ell.Prime] (hN : 0 < N)
    (H : ThetaClose.DiscriminantData m N ell) (w : ℕ → ℤˣ) :
    Place (ThetaClose.CharacterField hN H w) :=
  ⟨ThetaClose.coefficientPlace hN H w, ThetaClose.coefficientPlace_over_two hN H w⟩

section Actual

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.RC.ThetaBound ZInQ.Manuscript.RC.AddressLeaf
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  {F : ConsumerNewform I} {hr : ∃ c : ℚ, (c : ℂ) = I.κ}
  {π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading}
  {hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ}
  {han : ∀ τ : UpperHalfPlane, projectiveValue
    (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp π hQ).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ τ}
  {R : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, Algebra (R i) ℚ]
  {m : ℕ} {hN : 0 < StageKummer.level ℓ}
  {hcop : ∀ i, (StageKummer.level ℓ).Coprime (s.q.stage i).p}
  {H : ∀ i, DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p}
  {hm : (m : ℤ) = -W.hstar} {ap : ℕ → ℤ} {X : ℕ → PMAdelic.CoarseFibre}
  {J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i)}
  {O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i)}
  {G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) π hQ)}
  {relations : ∀ i, (G i).Relations ap}
  {cusps : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ)) ∧ ∀ i, (G i).KillsTranslation L}
  {sel : ∀ D, W.prepared D → (I.selG D).isSome}
  {refs : ∀ i D (hD : W.admissible i D),
    RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD}

/-- **The odd density models at the actual theta stages from the shared printed leaves**
(PROVED): from the leaves, a coefficient field at the coefficient place of the actual stages
(INFRA), and, eventually on the ultrafilter for every cutoff, the stage-side inputs and the
manuscript inputs `OddBUForm`, `OddThetaJForm` at the actual stage. -/
theorem oddDensityModels_of_leaves (h : ModularGaloisLeaves)
    (R : CoeffRealization (actualPlace hN (H 0) F.signs))
    (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
    (hsign : AdmissibleOddSign W.toRCData) (hℓ : 0 < ℓ)
    (hS : StageSupport (boundData s (StageKummer.level ℓ)))
    (hcomp : CompanionLeaf (boundData s (StageKummer.level ℓ)))
    (hU : ¬ (boundData s (StageKummer.level ℓ)).OddEmptyUnit)
    (hJB : (boundData s (StageKummer.level ℓ)).S ⊆
      (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign).B) (C : ℚ)
    (hF5 : ∀ j (n : ℤ), (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
        hJB).labelData.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min ((boundData s (StageKummer.level ℓ)).Mθ j : ℚ)
          (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet
      (boundData s (StageKummer.level ℓ)).stages (boundData s (StageKummer.level ℓ)).Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n))
      (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
        hJB).labelData.oddAdmissible) (boundData s (StageKummer.level ℓ)).δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in ((boundData s (StageKummer.level ℓ)).stages : Filter ℕ),
      StageSideInputs (boundData s (StageKummer.level ℓ))
        (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
          (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
          hJB).labelData
        (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ
        (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ) ∧
      OddBUForm (V := actualPlace hN (H 0) F.signs)
        ((AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
          (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
          hJB).labelData.T₁ θ)
        (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ)
        (boundData s (StageKummer.level ℓ)).δo Wc ∧
      OddThetaJForm (V := actualPlace hN (H 0) F.signs)
        ((AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
          (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
          hJB).labelData.T₁ θ)
        (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ)) :
    OddDensityModels (boundData s (StageKummer.level ℓ))
      (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
        hJB).labelData :=
  oddDensityModels_actual_of_oddPackages hL hsign hℓ hS hcomp hU hJB C hF5 hmin fun Wc =>
    (hdata Wc).mono fun _ ⟨Si, hB, hJ⟩ =>
      ⟨Si, ⟨constituentPackage_of_leaves (W := boundData s (StageKummer.level ℓ))
        (D := (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
          (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
          hJB).labelData) (V := actualPlace hN (H 0) F.signs)
        (st := actualStages I s F hr π hQ han hN hcop H hm J O G relations _) h R hB hJ
        fun p hp => Si.hgood p hp⟩⟩

end Actual

end ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
