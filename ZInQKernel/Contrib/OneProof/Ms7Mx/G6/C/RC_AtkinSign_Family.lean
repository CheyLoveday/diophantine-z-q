import ZInQKernel.Contrib.OneProof.RC.AtkinSign.Family
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Residual_Family

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.AtkinSign.Family` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open scoped NumberField WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.AtkinSign

open O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
  (s : StageKummer.SetupNC I L)
variable {m : ℕ} (hN : 0 < StageKummer.level ℓ)
  (hcop : ∀ i, (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : ∀ i, DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p) (w : ℕ → ℤˣ)
  (hm : (m : ℤ) = -W.hstar) {ap : ℕ → ℤ} {X : ℕ → PMAdelic.CoarseFibre}
  (J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i))
  (O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i))
  (S : ∀ i, SpecialFibreAtSigns (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) ap (X i) w)
variable
  (hCusp : ∀ i (j : Fin (StageKummer.level ℓ).primeFactors.card),
    L • (PMAdelic.geometry (J i) (O i) (S i).toSpecialFibre).cusp
      (levelPrime (StageKummer.level ℓ) j).val = 0)
  (points : ∀ i D (hD : W.admissible i D),
    PointInputsNC s i hN (hcop i) (H i) w hm (J i) (O i) (S i).toSpecialFibre
      (admissibleNatAtNC s hN hcop H w hm J O (fun i => (S i).toSpecialFibre) i D hD))
set_option maxHeartbeats 450000 in
set_option maxRecDepth 1600 in
/-- On-the-spot (c): the existing actual row at each admissible index.
The sign equality follows by definition for the geometry built from `S`. -/
def actualRowFamilyNC (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    DatumAt (actualFamilyNC s hN hcop H w hm J O (fun i => (S i).toSpecialFibre) i) (D.toNat : ℤ)
      (lamOf W.Mθ L I.selG s.ev i (D.toNat : ℤ)) :=
  O7Residual.actualRowFamilyNC s hN hcop H w hm J O (fun i => (S i).toSpecialFibre)
    (fun _ _ => rfl) hCusp points i D hD

end ZInQ.Manuscript.RC.AtkinSign
