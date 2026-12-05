import ZInQKernel.Contrib.OneProof.RC.O7Assemble.ActualFamily
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Assemble_Family
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Assemble_Stage

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.O7Assemble.ActualFamily` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.Stages
open scoped WeierstrassCurve Classical
namespace ZInQ.Manuscript.RC.O7Assemble

open O7Actual PMGeometry ThetaClose Visibility.ThetaStage
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
  (s : StageKummer.SetupNC I L)
theorem stagePrimeNC (i : ℕ) : Fact (s.q.stage i).p.Prime := ⟨(s.q.stage i).prime⟩
attribute [local instance] stagePrimeNC

theorem stageEllipticNC (i : ℕ) : (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p).IsElliptic := by
  letI := s.eE; letI := s.eA
  exact StageIdent.selectedCurveOn_elliptic (EcurveZ ℓ) (EcurveZ_baseChange ℓ)
    rfl rfl s.dat s.w s.hQw s.q i
attribute [local instance] stageEllipticNC

variable {m : ℕ} (hN : 0 < StageKummer.level ℓ)
  (hcop : ∀ i, (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : ∀ i, DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p) (w : ℕ → ℤˣ)
  (hm : (m : ℤ) = -W.hstar) {ap : ℕ → ℤ} {X : ℕ → PMAdelic.CoarseFibre}
  (J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i))
  (O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i))
  (G : ∀ i, PMAdelic.SpecialFibre (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) ap (X i))
/-- The coefficient ring is fixed while the theta order and point detector
vary with the detecting prime. -/
abbrev actualFamilyNC (i : ℕ) :
    StageAt (Coefficients hN (H 0) w) (StageKummer.level ℓ) (W.Mθ i) hN (-W.hstar) :=
  actualStageNC s i hN (hcop i) (H i) w hm (J i) (O i) (G i)

variable (rows : ∀ i D, W.admissible i D →
  DatumAt (actualFamilyNC s hN hcop H w hm J O G i) (D.toNat : ℤ)
    (lamOf W.Mθ L I.selG s.ev i (D.toNat : ℤ)))
/-- Transport the positive natural index of each actual row to the wiring index. -/
abbrev actualRowsNC (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    DatumAt (actualFamilyNC s hN hcop H w hm J O G i) D (lamOf W.Mθ L I.selG s.ev i D) :=
  datumAtIntNC s (actualFamilyNC s hN hcop H w hm J O G) i D
    (admissibleAtNC s i hN (hcop i) (H i) w hm (J i) (O i) (G i) hD).positive (rows i D hD)

end ZInQ.Manuscript.RC.O7Assemble
