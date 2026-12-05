import ZInQKernel.Contrib.OneProof.RC.O7Residual.Artin
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Assemble_Join

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.O7Residual.Artin` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open scoped NumberField WeierstrassCurve Classical
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.O7Residual

open O7Assemble O7Actual O7Orbits PicardFibers Eichler Adelic ThetaJoin ThetaClose PMGeometry
open TauCeti.GlobalNumberFields.NumberFieldOrder
section Row

attribute [local irreducible] StageKummer.datumOnModel ringClassArtinEquiv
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
variable
    (ι : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf; (StageKummer.chosenDatumNC t).K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ)))
    (T : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      ∀ p, Nonempty (LocalTorusChart (O7Orbits.ActualOrder (actualStageNC s i hN hcop H w hm J O G)) ι
        (referenceUnit _ A (selectedBasisNC s i hN hcop H w hm J O G A t) ι)
        (referenceAffine _ (selectedBasisNC s i hN hcop H w hm J O G A t) ι) p))
    (R : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      ∀ b, HasLocalRealizations (actualStageNC s i hN hcop H w hm J O G)
        (referenceAffine _ (selectedBasisNC s i hN hcop H w hm J O G A t) ι) b)
variable
    (P : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      TorusWeights.TorusParametrization (actualStageNC s i hN hcop H w hm J O G) (n : ℤ)
        (selectedBasisNC s i hN hcop H w hm J O G A t) (orbitsAtNC s i hN hcop H w hm J O G A t ι T R))
    (J' : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      TorusWeights.TorusIdealRead P)
/-- Compute the character projection before any change of class label. -/
theorem actual_character_projectionNC :
    letI := (StageKummer.chosenDatumNC t).field
    letI := (StageKummer.chosenDatumNC t).nf
    ∀ c : ClassGroup (𝓞 (StageKummer.chosenDatumNC t).K),
      (weightsAtNC s i hN hcop H w hm J O G A t ι T R P J').character c =
        (((descentAtNC s i hN hcop H w hm J O G A t).choose (J'.pic c) : ℤ) : Coefficients hN H w) :=
  fun _ => rfl

set_option maxHeartbeats 300000 in
set_option linter.style.haveILetI false in
/-- The inverse Artin symbol recovers the same Picard class. -/
theorem actual_artin_projectionNC :
    letI := (StageKummer.chosenDatumNC t).field
    letI := (StageKummer.chosenDatumNC t).nf
    letI := (StageKummer.chosenDatumNC t).nz
    ∀ c : ClassGroup (𝓞 (StageKummer.chosenDatumNC t).K),
      (ringClassArtinEquiv (CST.conductorOrder (StageKummer.chosenDatumNC t).K 1)).symm
        (artinAtNC s i hN hcop H w hm J O G A t ι T R P J' c) = J'.pic c := by
  letI := (StageKummer.chosenDatumNC t).field
  letI := (StageKummer.chosenDatumNC t).nf
  letI := (StageKummer.chosenDatumNC t).nz
  intro c
  simp only [artinAtNC]
  let e := ringClassArtinEquiv (CST.conductorOrder (StageKummer.chosenDatumNC t).K 1)
  have h := inverse_after_trans J'.pic.toEquiv e c
  exact h

set_option maxHeartbeats 450000 in
set_option linter.style.haveILetI false in
/-- Match the actual weight character with the selected datum's character
under the actual Artin labelling. -/
theorem artinMatchAtNC :
    StageKummer.ArtinMatch (StageKummer.chosenDatumNC t)
      (artinAtNC s i hN hcop H w hm J O G A t ι T R P J')
      (weightsAtNC s i hN hcop H w hm J O G A t ι T R P J').character := by
  letI := (StageKummer.chosenDatumNC t).field
  letI := (StageKummer.chosenDatumNC t).nf
  letI := (StageKummer.chosenDatumNC t).nz
  let F := (StageKummer.chosenDatumNC t).K
  let χ := (StageKummer.chosenDatumNC t).χ
  let C := descentAtNC s i hN hcop H w hm J O G A t
  have hχ : IsQuadRingClassChar F 1 (-(m : ℤ)) χ := by
    rw [hm, neg_neg]
    exact (StageKummer.chosenDatumNC t).quad
  intro c
  have hcopJ : (Ideal.absNorm (J'.ideal c).val).Coprime m := J'.coprime c
  have hc : (C.choose (J'.pic c) : ℤ) = chiSign χ (J'.pic c) :=
    character_eq_on_class C hχ J'.pic c (J'.ideal c)
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hcopJ) (J'.pic_eq c)
  rw [actual_character_projectionNC s i hN hcop H w hm J O G A t ι T R P J' c,
    actual_artin_projectionNC s i hN hcop H w hm J O G A t ι T R P J' c]
  exact congrArg (fun x : ℤ => (x : Coefficients hN H w)) hc

end Row

end ZInQ.Manuscript.RC.O7Residual
