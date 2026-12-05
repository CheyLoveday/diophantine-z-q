import ZInQKernel.Contrib.OneProof.ThetaSide.Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_Actual

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.ThetaSide.Faithful` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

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
structure ThetaSideFaithfulNC {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W) {L : ℕ}
    (s : StageKummer.SetupNC I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic] : Type 1 where
  /-- The scale of `I` is rational. -/
  hr : ∃ c : ℚ, (c : ℂ) = I.κ
  /-- The genus selection has a value at every prepared parameter. -/
  sel : ∀ D, W.prepared D → (I.selG D).isSome
  /-- The consumer's newform. -/
  F : ConsumerNewformNC I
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
  J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i)
  /-- The operator comparison over `J` at every stage prime (Hecke, Atkin–Lehner, Frobenius). -/
  O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i)
  /-- The base rings of the integral rows. -/
  R : ℕ → Type
  [ring : ∀ i, CommRing (R i)]
  [alg : ∀ i, Algebra (R i) ℚ]
  /-- The good integral rows over the rational parametrization at the scale of `I`. -/
  G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) (scaleπNC I hr) (scaleQNC I hr))
  /-- The Hecke packets of the rows. -/
  relations : ∀ i, (G i).Relations ap
  /-- Elkik's theorem at the level. -/
  elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
    (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))
  /-- The multiplier kills the cusp translation at every row. -/
  kills : ∀ i, (G i).KillsTranslation L
  /-- The selected-row inputs at every admissible row. -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReferenceNC I s F hr (scaleπNC I hr) (scaleQNC I hr) (scale_anNC I hr) hN hcop H hm J O G relations
      sel i D hD

attribute [local instance] ThetaSideFaithfulNC.ring ThetaSideFaithfulNC.alg
namespace ThetaSideFaithfulNC

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithfulNC I s)
/-- The coefficient ring of the actual stages. -/
abbrev Coeff : Type := Coefficients Φ.hN (Φ.H 0) Φ.F.signs

/-- **The actual theta stage at `θ`** (definition). -/
abbrev stage (i : ℕ) :
    StageAt Φ.Coeff (StageKummer.level ℓ) (W.Mθ i) Φ.hN (-W.hstar) :=
  actualStagesNC I s Φ.F Φ.hr (scaleπNC I Φ.hr) (scaleQNC I Φ.hr) (scale_anNC I Φ.hr) Φ.hN Φ.hcop Φ.H
    Φ.hm Φ.J Φ.O Φ.G Φ.relations i

/-- **The theta side** (definition), on the data with `aθ` bound after staging. -/
def theta : ThetaSide (boundDataNC s (StageKummer.level ℓ)).toRCData Φ.Coeff :=
  rowThetaNC I s Φ.F Φ.hr (scaleπNC I Φ.hr) (scaleQNC I Φ.hr) (scale_anNC I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm
    Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ Φ.sel Φ.refs

/-- The actual rows (definition). -/
abbrev rows (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    DatumAt (Φ.stage i) D (lamOf W.Mθ L I.selG s.ev i D) :=
  actualRowsAtNC I s Φ.F Φ.hr (scaleπNC I Φ.hr) (scaleQNC I Φ.hr) (scale_anNC I Φ.hr) Φ.hN Φ.hcop Φ.H
    Φ.hm Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ Φ.sel Φ.refs i D hD

variable (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
  (hsign : AdmissibleOddSign W.toRCData)
/-- **The odd staged instance** with the theta side `Φ.theta` (definition). -/
def odd : OddStagedInstanceNC (boundDataNC s (StageKummer.level ℓ)) :=
  rowOddNC I s Φ.F Φ.hr (scaleπNC I Φ.hr) (scaleQNC I Φ.hr) (scale_anNC I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm
    Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ Φ.sel Φ.refs hL hsign

end ThetaSideFaithfulNC

end ZInQ.Manuscript.RC.ThetaBound
