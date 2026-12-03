import ZInQKernel.Contrib.OneProof.RC.O7Assemble.Stage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_StageKummer_Reference

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.O7Assemble.Stage` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open scoped NumberField WeierstrassCurve Classical
open NumberField
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.O7Assemble

open O7Actual O7Orbits PicardFibers Eichler Adelic ThetaJoin ThetaClose PMGeometry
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
abbrev actualStageNC : StageAt (Coefficients hN H w) (StageKummer.level ℓ) (W.Mθ i) hN (-W.hstar) :=
  StageKummer.referenceStageNC s i (PMAdelic.geometricInput J O G)
    (actualPmLocal (StageKummer.stage_mod_fourNC s i) hN hcop H w) hm

/-- The admissibility predicate on the wiring gives the full support
filter on the actual stage, using the same prime and genus partner. -/
theorem admissibleAtNC {D : ℤ} (hD : W.admissible i D) :
    AdmissibleD (actualStageNC s i hN hcop H w hm J O G) D := by
  have hprep : W.prepared D := (show W.prepared D ∧ stageTest s.q i D from
    (congrArg (fun V : WData ℓ => V.admissible i D) s.hstages.withStages_eq).mpr hD).1
  have hp := I.hprep D hprep
  have hg := I.hgp
  have hs := s.stageTest_of_admissible hD
  have hN_eq : CST.newformLevel (Ecurve ℓ) = StageKummer.level ℓ := by
    rw [StageKummer.level, EcurveZ_baseChange]
  have hm' : -((actualStageNC s i hN hcop H w hm J O G).weights.m : ℤ) = W.hstar := by
    change -(m : ℤ) = W.hstar
    rw [hm, neg_neg]
  exact admissible_of_prepared hN_eq (hm'.symm ▸ hp) (hm'.symm ▸ hg) hs

variable {n : ℕ}
  (A : AdmissibleD (actualStageNC s i hN hcop H w hm J O G) (n : ℤ))
  (t : HeegnerDatum (Ecurve ℓ) I.f I.Lat I.κ ((n : ℤ) * W.hstar) 1 W.hstar)
include A in
/-- Read the support from the finished theta constructor on the full filter. -/
theorem supportBridgeAtNC : SupportBridge (actualStageNC s i hN hcop H w hm J O G) (n : ℤ) := by
  intro z x hx hn
  refine actualFilteredSupport (StageKummer.stage_mod_fourNC s i) hN H w z n _
    (requestedIndices A) (levelFilter A) x hx ?_
  exact_mod_cast hn

theorem discAtNC :
    letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
    discr (StageKummer.chosenDatumNC t).K = disc (actualStageNC s i hN hcop H w hm J O G) (n : ℤ) := by
  letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  change discr (StageKummer.chosenDatumNC t).K = (n : ℤ) * -(m : ℤ)
  rw [hm, neg_neg]
  exact (StageKummer.chosenDatumNC t).disc

/-- The integral basis of the same field used by the selected datum. -/
abbrev selectedBasisNC :
    letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
    QuadraticBasis (StageKummer.chosenDatumNC t).K (disc (actualStageNC s i hN hcop H w hm J O G) (n : ℤ)) :=
  letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  O7Character.quadraticBasis (StageKummer.chosenDatumNC t).finrank_two (discAtNC s i hN hcop H w hm J O G t)
    (PicardFibers.AdmissibleD.disc_neg A) (by
      have h8 : ((n : ℤ) * -(m : ℤ)) % 8 = 1 := A.mod_eight
      change ((n : ℤ) * -(m : ℤ)) % 4 = 1
      omega)

include A in
/-- The conventional trivial genus character at one and the proved
conductor-one norm descent elsewhere, for the actual selected datum. -/
theorem descentAtNC :
    letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
    NormCharacterDescent (StageKummer.chosenDatumNC t).K (-(m : ℤ)) := by
  letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  exact TorusWeights.descent_of_filter (oddFilter A) (StageKummer.chosenDatumNC t).finrank_two
    (discAtNC s i hN hcop H w hm J O G t)
    (fun _ => O7Character.normCharacterDescent (StageKummer.chosenDatumNC t).finrank_two
      (discAtNC s i hN hcop H w hm J O G t) (PicardFibers.AdmissibleD.disc_neg A) A.mod_eight)

include H in
theorem partnerSymbolNC :
    legendreSym (s.q.stage i).p (-(m : ℤ)) = -1 := by
  rw [jacobiSym.legendreSym.to_jacobiSym]
  exact H.inert

/-- The selected row determines the quadratic field of the integral support. -/
def supportAtNC : IntegralSupport (actualStageNC s i hN hcop H w hm J O G) (n : ℤ) :=
  letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  O7Orbits.integralSupport _ (supportBridgeAtNC s i hN hcop H w hm J O G A) (StageKummer.chosenDatumNC t).K
    (selectedBasisNC s i hN hcop H w hm J O G A t) (PicardFibers.AdmissibleD.disc_neg A) A.mod_eight

end Row

end ZInQ.Manuscript.RC.O7Assemble
