import ZInQKernel.Contrib.OneProof.RC.O7Residual.Family
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Residual_At
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Assemble_ActualFamily

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.O7Residual.Family` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open scoped NumberField WeierstrassCurve Classical
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.O7Residual

open O7Assemble O7Actual O7Orbits PicardFibers Eichler Adelic ThetaJoin ThetaClose PMGeometry
section Row

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
  (i : ℕ) [Fact (s.q.stage i).p.Prime]
  [(ReducedEquation (EcurveZ ℓ) (s.q.stage i).p).IsElliptic]
variable {m : ℕ} (hN : 0 < StageKummer.level ℓ)
  (hcop : (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p) (w : ℕ → ℤˣ)
  (hm : (m : ℤ) = -W.hstar) {ap : ℕ → ℤ} {X : PMAdelic.CoarseFibre}
  (J : PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN hcop X)
  (O : PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN hcop X J)
  (G : PMAdelic.SpecialFibre (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) ap X)
variable {n : ℕ}
  (A : AdmissibleD (actualStageNC s i hN hcop H w hm J O G) (n : ℤ))
  (t : HeegnerDatum (Ecurve ℓ) I.f I.Lat I.κ ((n : ℤ) * W.hstar) 1 W.hstar)
/-- The reference embedding, the actual selector value and the two
pointwise comparisons at the reference orientation and chosen place. -/
structure PointInputsNC where
  t : HeegnerDatum (Ecurve ℓ) I.f I.Lat I.κ ((n : ℤ) * W.hstar) 1 W.hstar
  embedding : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
    (StageKummer.chosenDatumNC t).K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ))
  ref : Orientations (StageKummer.level ℓ).primeFactors.card
  r : (supportAtNC s i hN hcop H w hm J O G A t).classGroup → X.Point
  ht : I.selG (n : ℤ) = some t
  hCM : ∀ c, r c =
    (J.idealClasses (Visibility.ThetaStage.zc
      (orbitsAtNC s i hN hcop H w hm J O G A t embedding
        (chartAtNC s i hN hcop H w hm J O G A t embedding)
        (realizationsAtNC s i hN hcop H w hm J O G A t embedding)).param (ref, c))).val
  hπ : ∀ c, (PMAdelic.geometricInput J O G).specialize (r c) =
    StageKummer.reduceDatumNC s i t (show stageTest s.q i (n : ℤ) from A.detecting)
      (conjugate (StageKummer.chosenDatumNC t) (artinLabelAtNC s i hN hcop H w hm J O G A t c))

end Row

section Family

attribute [local irreducible] StageKummer.datumOnModel ringClassArtinEquiv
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
  (G : ∀ i, PMAdelic.SpecialFibre (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) ap (X i))
/-- The admissible integer index is positive and has the same odd filter
when read as a natural index. -/
theorem admissibleNatAtNC (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    AdmissibleD (actualStageNC s i hN (hcop i) (H i) w hm (J i) (O i) (G i)) (D.toNat : ℤ) := by
  have h := admissibleAtNC s i hN (hcop i) (H i) w hm (J i) (O i) (G i) hD
  rw [Int.toNat_of_nonneg h.positive.le]
  exact h

variable
  (hSign : ∀ i (j : Fin (StageKummer.level ℓ).primeFactors.card),
    (w (levelPrime (StageKummer.level ℓ) j).val : ℤ) =
      (G i).atkinSign (levelPrime (StageKummer.level ℓ) j).val)
  (hCusp : ∀ i (j : Fin (StageKummer.level ℓ).primeFactors.card),
    L • (PMAdelic.geometry (J i) (O i) (G i)).cusp (levelPrime (StageKummer.level ℓ) j).val = 0)
  (points : ∀ i D (hD : W.admissible i D),
    PointInputsNC s i hN (hcop i) (H i) w hm (J i) (O i) (G i)
      (admissibleNatAtNC s hN hcop H w hm J O G i D hD))
set_option maxHeartbeats 450000 in
set_option maxRecDepth 1600 in
/-- Actual comparison rows at every admissible index, with no
coefficient reading. `actualRowsNC` transports the result back to D. -/
def actualRowFamilyNC (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    DatumAt (actualFamilyNC s hN hcop H w hm J O G i) (D.toNat : ℤ)
      (lamOf W.Mθ L I.selG s.ev i (D.toNat : ℤ)) := by
  change DatumAt (actualStageNC s i hN (hcop i) (H i) w hm (J i) (O i) (G i)) _ _
  obtain ⟨t, ι, ref, r, ht, hCM, hπ⟩ := points i D hD
  exact datumAtActualNC s i hN (hcop i) (H i) w hm (J i) (O i) (G i)
    (admissibleNatAtNC s hN hcop H w hm J O G i D hD)
    t ι (hSign i) (hCusp i) ref r ht hCM hπ

end Family

end ZInQ.Manuscript.RC.O7Residual
