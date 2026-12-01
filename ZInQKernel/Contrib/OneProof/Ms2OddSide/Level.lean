import ZInQKernel.Contrib.OneProof.MsOddModel.Support
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.ConductorPrimes

/-!
# The level of `E_ℓ` and the field `hbad` of the odd stage

Manuscript `diophantine_zq.tex`, the support of the odd source (tex 9471–9481): the actual
coefficient support of an odd stage is the set of primes of `2 · |h_*| · N · ℓ₀`, `N` the level
of `E_ℓ`. The stage-side field `hbad` asks that every prime outside this support avoid `6ℓ`.
At the coordinated actual stage this is equivalent to "every prime of `6ℓ` divides
`2 · |h_*| · N`" (`MsOddModel.coord_hbad_iff`). Here it is proved for admissible `ℓ` from the
printed leaf `ModularNewform`, through the calibration lemma that every prime of `3ℓ` divides
the newform level (`CalibrationLeaf.prime_dvd_newformLevel`: the integral model of `E_ℓ` is
minimal at the primes of `3ℓ` and has bad reduction there).

* `newformLevel_eq_level` (PROVED): the newform level of `E_ℓ` is the level of the stages.
* `three_ell_dvd_level` (PROVED): every prime of `3ℓ` divides the level of the stages.
* `six_ell_dvd_two_m_level` (PROVED): every prime of `6ℓ` divides `2 · m · N`, the right side of
  `MsOddModel.coord_hbad_iff`.
* `actualStages_hbad` (PROVED): the field `hbad` at every actual stage.

Kinds: PROVED, from `ModularNewform` and `Adm ℓ`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2OddSide

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)

/-- **The newform level of `E_ℓ` is the level of the stages** (PROVED). -/
theorem newformLevel_eq_level (ℓ : ℕ) :
    CST.newformLevel (Ecurve ℓ) = StageKummer.level ℓ := by
  rw [StageKummer.level, Wiring.EcurveZ_baseChange]

/-- **Every prime of `3ℓ` divides the level of the stages** (PROVED, `ℓ` admissible, from
`ModularNewform`). -/
theorem three_ell_dvd_level (hMN : ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) :
    ∀ p : ℕ, p.Prime → p ∣ 3 * ℓ → p ∣ StageKummer.level ℓ := fun p hp h => by
  rw [← newformLevel_eq_level]
  exact CalibrationLeaf.prime_dvd_newformLevel hMN hadm hp h

/-- **Every prime of `6ℓ` divides `2 · m · N`** (PROVED, `ℓ` admissible, from
`ModularNewform`): `2` divides `2`, and every prime of `3ℓ` divides `N`. -/
theorem six_ell_dvd_two_m_level (hMN : ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) (m : ℕ) :
    ∀ p : ℕ, p.Prime → p ∣ 6 * ℓ → p ∣ 2 * m * StageKummer.level ℓ := by
  intro p hp hd
  have hd' : p ∣ 2 * (3 * ℓ) := by rw [← mul_assoc]; exact hd
  rcases hp.dvd_mul.mp hd' with h2 | h3
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 m) _
  · exact dvd_mul_of_dvd_right (three_ell_dvd_level hMN hadm p hp h3) _

section Actual

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.RC.ThetaBound
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin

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

/-- **The field `hbad` at every actual stage** (PROVED, `ℓ` admissible, from `ModularNewform`):
a prime outside the support of the actual local data does not divide `6ℓ`. -/
theorem actualStages_hbad (hMN : ModularNewform) (hadm : Adm ℓ) (θ : ℕ) :
    ∀ p, p.Prime →
      p ∉ (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ).weights.support →
        ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ) :=
  MsOddModel.actualStages_hbad_of_level I s F hr π hQ han hN hcop H hm J O G relations
    (three_ell_dvd_level hMN hadm) θ

/-- **The support of an actual stage contains the primes of `6ℓ`** (PROVED, `ℓ` admissible, from
`ModularNewform`). -/
theorem six_ell_mem_support (hMN : ModularNewform) (hadm : Adm ℓ) (θ p : ℕ) (hp : p.Prime)
    (hd : p ∣ 6 * ℓ) :
    p ∈ (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ).weights.support := by
  rw [MsOddModel.actualStages_mem_support I s F hr π hQ han hN hcop H hm J O G relations θ p hp]
  exact dvd_mul_of_dvd_left (six_ell_dvd_two_m_level hMN hadm m p hp hd) _

end Actual

end ZInQ.Manuscript.RC.Ms2OddSide
