import ZInQKernel.Contrib.OneProof.RC.StageKummer.Reference
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_StageKummer_Wiring

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.StageKummer.Reference` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.WitnessSpec
open scoped WeierstrassCurve Classical
set_option linter.style.haveILetI false
namespace ZInQ.Manuscript.RC.StageKummer

open Eichler PMGeometry O7Actual O12StageVal Visibility.ThetaStage
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : SetupNC I L)
  (i : ℕ) [Fact (s.q.stage i).p.Prime]
  [(ReducedEquation (EcurveZ ℓ) (s.q.stage i).p).IsElliptic]
abbrev placeNC :=
  letI := s.eE; letI := s.eA
  FrobeniusPlace.ofIsFrobAt (selectedFrobenius s.q i).property.1

abbrev detectorNC :=
  letI := s.eE; letI := s.eA
  StageIdent.selectedEvaluationOn (EcurveZ ℓ) (EcurveZ_baseChange ℓ) rfl rfl s.dat s.w
    s.hQw s.q s.hσ s.b s.hb s.hstages.Mθ_eq i

variable {D : ℤ} (t : HeegnerDatum (Ecurve ℓ) I.f I.Lat I.κ (D * W.hstar) 1 W.hstar)
abbrev chosenDatumNC := datumOnModel (EcurveZ_baseChange ℓ) t

abbrev chosenDatumPlaceNC (hs : stageTest s.q i D) :
    DatumPlace (chosenDatumNC t) (placeNC s i) :=
  letI := s.eE; letI := s.eA
  datumPlaceOn (EcurveZ_baseChange ℓ) rfl rfl s.dat s.w s.hQw s.q
    s.embeddings i t hs

abbrev goodAtNC :
    ¬ ((s.q.stage i).p : ℤ) ∣ (EcurveZ ℓ).Δ :=
  letI := s.eE; letI := s.eA
  stageGood (EcurveZ_baseChange ℓ) rfl rfl s.dat s.w s.hQw s.q i

abbrev reduceDatumNC (hs : stageTest s.q i D) :=
  datumReduction (chosenDatumNC t) (placeNC s i) (chosenDatumPlaceNC s i t hs)
    (goodAtNC s i)

set_option maxHeartbeats 600000 in
/-- The exact stage agreement used in the reference reduction, with the
detectorNC of the skeleton stage and the same datum placeNC. -/
theorem hev_atNC (hs : stageTest s.q i D) :
    evOnModel (EcurveZ_baseChange ℓ) s.ev i D (chosenDatumNC t) =
      datumComposite (chosenDatumNC t) (placeNC s i) (chosenDatumPlaceNC s i t hs)
        (goodAtNC s i) (detectorNC s i) := by
  letI := s.eE; letI := s.eA
  have he := evActual_eq_comp (EcurveZ_baseChange ℓ) rfl rfl s.dat s.w s.hQw s.q s.hσ
    s.embeddings s.b s.hb s.hstages.Mθ_eq i (D := D) t hs
  dsimp +instances only [chosenDatumNC, placeNC, goodAtNC, chosenDatumPlaceNC, detectorNC, SetupNC.ev] at he ⊢
  exact he

variable {a b : ℚ} {R : Order a b}
  {A : PMGeometry.Adelic (ell := (s.q.stage i).p)
    (N := CST.newformLevel ((EcurveZ ℓ)⁄ℚ)) R}
  {ap : ℕ → ℤ}
  (J : GeometricInput A (ResidueAt (placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) ap)
  {O : Type} [CommRing O] {Cl : Type} [Fintype Cl]
  (e : Cl ≃ DatumGalois (chosenDatumNC t)) (z : Cl → ClassSet R) (χF : Cl → O)
  (hs : stageTest s.q i D)
  (r : Cl → J.Point)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3200 in
/-- The reference reduction required by DatumAt.reduce. The specialization
premises use the same coarse model and the exact chosen placeNC. -/
theorem reference_reductionNC
    (ht : I.selG D = some t)
    (hχF : ArtinMatch (chosenDatumNC t) e χF)
    (hCM : ∀ c, r c = (J.classes (z c)).val)
    (hπ : ∀ c, J.specialize (r c) = reduceDatumNC s i t hs (conjugate (chosenDatumNC t) (e c)))
    {u : ClassSet R → ℤ} (hu : PM.IsLift J.geometry (detectorNC s i) L u) :
    (2 : O) ^ W.Mθ i ∣ ∑ c, χF c * (u (z c) : O) - (lamOf W.Mθ L I.selG s.ev i D : O) := by
  letI := Classical.decEq (DatumField (chosenDatumNC t))
  let cmInputs : InputsAtDatum A ap (reduceDatumNC s i t hs) (conjugate (chosenDatumNC t) ∘ e) z :=
    ⟨J, r, hCM, hπ⟩
  rw [← lamOf_onModel (EcurveZ_baseChange ℓ) W.Mθ L I.selG s.ev i D]
  exact lamOf_reduction_at (chosenDatumNC t) (placeNC s i) (chosenDatumPlaceNC s i t hs)
    (goodAtNC s i)
    W.Mθ i L (detectorNC s i) (selectorOnModel (EcurveZ_baseChange ℓ) I.selG)
    (evOnModel (EcurveZ_baseChange ℓ) s.ev)
    (selectorOnModel_some (EcurveZ_baseChange ℓ) ht)
    (hev_atNC s i t hs)
    e z χF hχF cmInputs hu

omit [Fact (s.q.stage i).p.Prime] [(ReducedEquation (EcurveZ ℓ) (s.q.stage i).p).IsElliptic] in
/-- The actual Chebotarev congruence at precision at least two gives the
prime needed by the explicit level order. -/
theorem stage_mod_fourNC : (s.q.stage i).p % 4 = 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hcast, _, _⟩ := (s.q.stage i).arithmetic
  exact Odd.mod_four_of_neg_one (by omega) hcast

section DatumAt

variable {hN : 0 < level ℓ} {m : ℤ}
  {A' : PMGeometry.Adelic (ell := (s.q.stage i).p) (N := level ℓ)
    (Adelic.levelOrder (s.q.stage i).p (stage_mod_fourNC s i) (level ℓ) hN)}
  (J' : GeometricInput A' (ResidueAt (placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) ap)
  (F : PMLocal O (Adelic.levelOrder (s.q.stage i).p (stage_mod_fourNC s i) (level ℓ) hN) (W.Mθ i) (level ℓ) (s.q.stage i).p)
  (hm : (F.m : ℤ) = m)
/-- Build the reference stage with the chosen detectorNC and the least lifts
of its actual weights. Its geometry comes from the same coarse model. -/
def referenceStageNC : StageAt O (level ℓ) (W.Mθ i) hN m where
  ell := (s.q.stage i).p
  prime := inferInstance
  mod_four := stage_mod_fourNC s i
  K := ResidueAt (placeNC s i)
  field := inferInstance
  alg := inferInstance
  dec := inferInstance
  closed := inferInstance
  Ebar := ReducedEquation (EcurveZ ℓ) (s.q.stage i).p
  elliptic := inferInstance
  ap := ap
  G := J'.geometry
  d := detectorNC s i
  L := L
  weights := F
  m_eq := hm
  u := PM.valLift J'.geometry (detectorNC s i) L
  hu := PM.isLift_valLift J'.geometry (detectorNC s i) L

variable (Q : IntegralSupport (referenceStageNC s i J' F hm) D)
  (orbits : OrbitFibers (referenceStageNC s i J' F hm).visibility
    (((F.m : ℤ) * D : ℤ) : ℚ) (level ℓ).primeFactors.card Q.classGroup)
  (weights : TorusWeights _ orbits)
  (moves : Normalizers J'.geometry (detectorNC s i) L F
    (referenceStageNC s i J' F hm).u (referenceStageNC s i J' F hm).hu orbits)
  (ref : Orientations (level ℓ).primeFactors.card)
  (artin : Q.classGroup ≃ DatumGalois (chosenDatumNC t))
  (r' : Q.classGroup → J'.Point)
  (hCM : ∀ c, r' c = (J'.classes (zc orbits.param (ref, c))).val)
  (hπ : ∀ c, J'.specialize (r' c) = reduceDatumNC s i t hs (conjugate (chosenDatumNC t) (artin c)))
set_option maxHeartbeats 1600000 in
/-- Fill DatumAt.reduce on the constructed stage and the same selector's
lambda. The other record fields are the separate orbit data. -/
def datumAtNC
    (ht : I.selG D = some t) (hχF : ArtinMatch (chosenDatumNC t) artin weights.character) :
    DatumAt (referenceStageNC s i J' F hm) D (lamOf W.Mθ L I.selG s.ev i D) where
  support := Q
  orbits := orbits
  weights := weights
  moves := moves
  reference := ref
  reduce := by
    exact reference_reductionNC s i t J' artin (fun c => zc orbits.param (ref, c))
      weights.character hs r' ht hχF hCM hπ (referenceStageNC s i J' F hm).hu

end DatumAt

end ZInQ.Manuscript.RC.StageKummer
