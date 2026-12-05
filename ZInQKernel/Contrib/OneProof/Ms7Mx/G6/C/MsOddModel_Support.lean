import ZInQKernel.Contrib.OneProof.MsOddModel.Support
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsOddModel_Phases
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsOddModel_SupportLocal

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsOddModel.Support` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.MsOddModel

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.TraceLimits ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.O12Theta ZInQ.Manuscript.RC.OddDensity Filter
open ZInQ.Manuscript.RC.Symbols ZInQ.Manuscript.RC.O12StageVal
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped MatrixGroups

section Actual

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.RC.ThetaBound
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin
variable {ℓ : ℕ}
  {W : WData ℓ}
  (I : GenusOddInstanceNC W)
  {L : ℕ}
  (s : StageKummer.SetupNC I L)
  [NeZero (CST.newformLevel (Ecurve ℓ))]
  [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (F : ConsumerNewformNC I)
  (hr : ∃ c : ℚ, (c : ℂ) = I.κ)
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  (han : ∀ τ : UpperHalfPlane, projectiveValue
    (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp π hQ).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ τ)
  {R : ℕ → Type}
  [∀ i, CommRing (R i)]
  [∀ i, Algebra (R i) ℚ]
  {m : ℕ}
  (hN : 0 < StageKummer.level ℓ)
  (hcop : ∀ i, (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : ∀ i, DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p)
  (hm : (m : ℤ) = -W.hstar)
  {ap : ℕ → ℤ}
  {X : ℕ → PMAdelic.CoarseFibre}
  (J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i))
  (O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i))
  (G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) π hQ))
  (relations : ∀ i, (G i).Relations ap)
  (sel : ∀ D, W.prepared D → (I.selG D).isSome)
/-- The support of the local data at the actual stage `actualStagesNC … θ` is the set of primes of
`2 · |h_*| · N · ℓ₀` (PROVED). -/
theorem actualStages_mem_supportNC (θ p : ℕ) (hp : p.Prime) :
    p ∈ (actualStagesNC I s F hr π hQ han hN hcop H hm J O G relations θ).weights.support ↔
      p ∣ 2 * m * StageKummer.level ℓ * (s.q.stage θ).p :=
  actualStage_mem_supportNC s θ hN (hcop θ) (H θ) F.signs hm _ _ _ p hp

/-- **(a) `SupportVanish` at the actual stage** (PROVED; tex 9474–9477, 8495–8560). -/
theorem actualStages_supportVanishNC (θ : ℕ) :
    SupportVanish (actualStagesNC I s F hr π hQ han hN hcop H hm J O G relations θ) :=
  actualStage_supportVanishNC s θ hN (hcop θ) (H θ) F.signs hm _ _ _

/-- **(b) from the level of `E_ℓ`** (PROVED): `hbad` at the actual stage holds as soon as every
prime of `3ℓ` divides the level `N` of the stages. -/
theorem actualStages_hbad_of_levelNC
    (hlev : ∀ p : ℕ, p.Prime → p ∣ 3 * ℓ → p ∣ StageKummer.level ℓ) (θ : ℕ) :
    ∀ p, p.Prime →
      p ∉ (actualStagesNC I s F hr π hQ han hN hcop H hm J O G relations θ).weights.support →
        ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ) := by
  intro p hp hs hd
  apply hs
  rw [actualStages_mem_supportNC I s F hr π hQ han hN hcop H hm J O G relations θ p hp]
  have h6 : p ∣ 6 * ℓ := by exact_mod_cast hd
  have hd' : p ∣ 2 * (3 * ℓ) := by rw [← mul_assoc]; exact h6
  rcases hp.dvd_mul.mp hd' with h2 | h3
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 m) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hlev p hp h3) _) _

end Actual

end ZInQ.Manuscript.RC.MsOddModel
