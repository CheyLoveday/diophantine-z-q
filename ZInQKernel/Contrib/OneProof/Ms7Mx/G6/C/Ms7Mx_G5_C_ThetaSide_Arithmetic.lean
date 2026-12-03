import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.ThetaSide_Arithmetic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_ThetaSide_Faithful

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.ThetaSide_Arithmetic` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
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
section Setup

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
/-- **The level is prime to every detecting prime** (PROVED): the detecting primes are good
primes of `E_ℓ`. -/
theorem hcopAtNBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (i : ℕ) :
    (StageKummer.level ℓ).Coprime (s.q.stage i).p := by
  obtain ⟨hp, _, _, hgood, _⟩ := (s.q.stage i).arithmetic
  rw [AtkinPin.stageLevel_eq]
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
    (fun h => not_goodAt_of_dvd_levelNB P hM hℓ _ hp h hgood))

end Setup

/-- **The theta-side leaves** at a setup `s` of a genus instance with rational scale and
row-total selection: Jetchev–Kane, the good integral rows and their Hecke packets, Elkik's
theorem, the cusp multiplier and the selected-row data. The consumer's newform is
`consumerNewformNBNC I hM`; the level positivity, coprimality and discriminant data are proved. -/
structure ThetaLeavesNBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    {W : WData ℓ} (I : GenusOddInstanceNC W) {L : ℕ} (s : StageKummer.SetupNC I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome) : Type 1 where
  /-- The eigenvalues of the Hecke packets. -/
  ap : ℕ → ℤ
  /-- The coarse special fibres. -/
  X : ℕ → PMAdelic.CoarseFibre
  /-- Jetchev–Kane at every stage prime. -/
  J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAtNBNC s P hM hℓ i) (X i)
  /-- The operator comparison over `J` at every stage prime (Hecke, Atkin–Lehner, Frobenius). -/
  O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAtNBNC s P hM hℓ i) (X i) (J i)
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
    RowReferenceNC I s (consumerNewformNBNC I hM) hr (scaleπNC I hr) (scaleQNC I hr) (scale_anNC I hr)
      (levelPos (ℓ := ℓ)) (hcopAtNBNC s P hM hℓ) (discAtNC s) (hmAtNC I) J O G relations sel i D hD

attribute [local instance] ThetaLeavesNBNC.ring ThetaLeavesNBNC.alg
/-- The leaves give the faithful theta-side input (definition). -/
def ThetaLeavesNBNC.toFaithful {P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd} {ℓ : ℕ}
    {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (Λ : ThetaLeavesNBNC P hM hℓ I s hr sel) : ThetaSideFaithfulNC I s where
  hr := hr
  sel := sel
  F := consumerNewformNBNC I hM
  m := W.hstar.natAbs
  hm := hmAtNC I
  hN := levelPos (ℓ := ℓ)
  hcop := hcopAtNBNC s P hM hℓ
  H := discAtNC s
  ap := Λ.ap
  X := Λ.X
  J := Λ.J
  O := Λ.O
  R := Λ.R
  G := Λ.G
  relations := Λ.relations
  elkik := Λ.elkik
  kills := Λ.kills
  refs := Λ.refs

end ZInQ.Manuscript.RC.ThetaBound
