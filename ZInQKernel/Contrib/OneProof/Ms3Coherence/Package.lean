import ZInQKernel.Contrib.OneProof.Ms3Coherence.Inputs
import ZInQKernel.Contrib.OneProof.Ms3Interface.HeegnerCoh

/-!
# `rep.hcoh` on the package: the trace coherence from the pins of the stage inputs

Manuscript `diophantine_zq.tex`, tex 2914–2936 and 3912–3916, at the retained stages `t + 1` of
the address `0` of a final family of the package.

The field `hcoh` of `Ms2Final.W6hInputsRep` asks `E2TraceCoherence` at every retained stage
against the anchored split-norm stage `anchorStage … print …` of the moving prime `r_{t+1}`. Here
it is DERIVED from:

* `E2AnchorPin` (the stage inputs use `d = r_{t+1}` and the anchor's parametrization, embedding
  and identification; pins on the package's data);
* the orientation pin: the stage's datum has, at conductor one, the orientation of the anchored
  datum (`printOrient`, the orientation of `printDatum`, which exists by `exists_orientedAtOne`);
* the printed orientation leaf `GrossHeegnerOrbitOrientation` (Gross 1984, UNREAD) for the
  anchor's parametrization;
* `(N, D_K) = 1`, PROVED from the companion conjuncts (`pkg_coprime_level_discr`).

* `pkg_coprime_level_discr` (PROVED); `printOrient`, `printOrient_spec` (definition, PROVED);
* `E2OrientationPins` (definition, `Prop`);
* **`hcoh_of_pins`** (PROVED): `hcoh` from the pins and the printed leaf;
* **`e2AnchorPin_of_stageInputs`** (PROVED): the package's stage inputs built from a pinned
  anchor (`stageInputsOfAnchor`, `d = r_{t+1}`) satisfy `E2AnchorPin` by definition;
* **`hcoh_of_stageE2Coherent`** (PROVED): `hcoh` from the tree's `StageE2Coherent` (no printed
  leaf); **`pins_of_stageE2Coherent`** (PROVED): the pins are weaker than `StageE2Coherent`.

What stays open, precisely: the orientation clause `E2OrientationPins.orient` is a statement about
the tree's `Classical.choose` of the stage datum (`E2ChainInputsS.datum`) and of the anchored
datum (`printDatum`). It is the text's choice (tex 2915–2917) but no input of the tree controls
these choices, so it can be neither derived nor arranged add-only. The structural repair is to let
the stage classes be built from `E2ChainInputsS'.H` (`E2ChainInputsS'.actualPtH`), for which the
coherence is PROVED outright (`E2ChainInputsS'.traceCoherenceH`, `stageInputsOfAnchor_coherent`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Coherence

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.MsHeegnerStages
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.PrintsArith (Qbar HeegnerPointData CCLThm2_15AppliedWithUnits
  cclUnitFactor)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms2Heegner (E2TraceCoherence GrossHeegnerOrbitOrientation
  pkg_unitFactor_eq_one pkg_hr6 pkg_hrs retainedI StageE2Coherent InputsOverCompanion)
open ZInQ.Contrib.OneProof.Ms3Interface (E2AnchorPin)

open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **`(N, D_K) = 1` over the package's field** (PROVED: `D_K = k` for `K = ℚ(√k)`, and every
prime of `2N` is a unit square, in particular prime to `k`, by the companion conjuncts;
tex 2595–2603, 2720–2722). -/
theorem pkg_coprime_level_discr (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hcomp : CompanionFactSeven W.toRCData) :
    Nat.Coprime (newformLevel (Ecurve ℓ)) (discr pkg.C.K).natAbs := by
  have hd : discr pkg.C.K = W.toRCData.kfin :=
    discr_of_sqrt (pkg.toGenuineSelmerPackage.at_ hF 0).P.hr
      (pkg.toGenuineSelmerPackage.at_ hF 0).P.hgen (retainedI pkg hF).hk0
      (retainedI pkg hF).hksq (retainedI pkg hF).hk4
  rw [hd]
  refine Nat.coprime_of_dvd fun q hq hqN hqk => ?_
  have hsq := hcomp.2.2.2.2.2.2 q hq (Dvd.dvd.mul_left hqN 2)
  exact hsq.1 (Int.natCast_dvd.2 hqk)

/-- **The orientation of the anchored datum** `printDatum print hu` at conductor one
(definition: a choice from `exists_orientedAtOne`). -/
def printOrient {K : Type} [Field K] [NumberField K] {cp : CSTParam (Ecurve ℓ)}
    {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K}
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) K (FullAnchor (Ecurve ℓ) K cp emb κ))
    (hu : cclUnitFactor K 1 = 1) : ℤ :=
  Classical.choose (exists_orientedAtOne (printDatum_anchor print hu))

omit [(Ecurve ℓ).IsElliptic] in
theorem printOrient_spec {K : Type} [Field K] [NumberField K] {cp : CSTParam (Ecurve ℓ)}
    {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K}
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) K (FullAnchor (Ecurve ℓ) K cp emb κ))
    (hu : cclUnitFactor K 1 = 1) :
    OrientedAtOne K cp emb (printOrient print hu) (printDatum print hu) :=
  Classical.choose_spec (exists_orientedAtOne (printDatum_anchor print hu))

/-- **The pins of the stage Heegner inputs** (tex 2914–2921, 3912–3916): at every retained stage
`t + 1` of the address `0`, the stage uses `d = r_{t+1}` and the anchor's `(cp, emb, κ)`
(`E2AnchorPin`), and the stage's datum has at conductor one the orientation at `N` of the anchored
datum (tex 2915–2917: one fixed orientation for all CM points). Kind: definition (`Prop`). -/
structure E2OrientationPins (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)) :
    Prop where
  /-- `d = r_{t+1}` and the anchor's parametrization, embedding and identification -/
  pin : E2AnchorPin pkg hF cp emb κ
  /-- the stage's datum has the anchored orientation at conductor one -/
  orient : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    OrientedAtOne pkg.C.K cp emb (printOrient print (pkg_unitFactor_eq_one pkg hF))
      ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).datum

/-- **`rep.hcoh` from the pins** (tex 2914–2936, 3912–3916): `E2TraceCoherence` at every retained
stage of the address `0` against the anchored split-norm stage of `r_{t+1}`. Kind: PROVED from the
trace bridge, the norm relations of both data, the printed orientation leaf and
`pkg_coprime_level_discr`. -/
theorem hcoh_of_pins {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOverCompanion pkg hF) {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K}
    {print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)}
    (gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ)
    (pins : E2OrientationPins pkg hF cp emb κ print) :
    ∀ t (hs : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
      E2TraceCoherence t ((pkg.toGenuineSelmerPackage.at_ hF 0).I t hs)
        (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
          (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM) (t + 1)).W := by
  intro t hs
  have := movingPrime_neZero (pkg.fam Co Ce F hF).Ψ (t + 1)
  exact e2TraceCoherence_of_oriented ((pkg.toGenuineSelmerPackage.at_ hF 0).I t hs)
    (pins.pin.cp_eq t hs) (pins.pin.emb_eq t hs) (pins.pin.κ_eq t hs)
    (printDatum_normRelations print _) (printDatum_anchor print _) gross
    (pkg_coprime_level_discr pkg hF hcomp) (pins.orient t hs) (printOrient_spec print _)
    (pins.pin.d_eq t hs) ((pkg.fam Co Ce F hF).Ψ.r_prime (t + 1)) (pkg_hr6 hcomp hM (t + 1))
    (pkg_hrs hcomp hM (t + 1))

/-- **`rep.hcoh` from the tree's `StageE2Coherent`** (PROVED; no printed leaf: the clause `y_eq`
at `n = 1` identifies the base points). -/
theorem hcoh_of_stageE2Coherent {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOverCompanion pkg hF) {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K}
    {print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)}
    (hc : StageE2Coherent pkg hF cp emb κ print) :
    ∀ t (hs : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
      E2TraceCoherence t ((pkg.toGenuineSelmerPackage.at_ hF 0).I t hs)
        (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
          (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM) (t + 1)).W := by
  intro t hs
  have := movingPrime_neZero (pkg.fam Co Ce F hF).Ψ (t + 1)
  exact e2TraceCoherence_of_y1 ((pkg.toGenuineSelmerPackage.at_ hF 0).I t hs)
    (hc.cp_eq t hs) (hc.emb_eq t hs) (hc.κ_eq t hs)
    (printDatum_normRelations print _) (printDatum_anchor print _) (hc.y_eq t hs 1)
    (hc.d_eq t hs) ((pkg.fam Co Ce F hF).Ψ.r_prime (t + 1)) (pkg_hr6 hcomp hM (t + 1))
    (pkg_hrs hcomp hM (t + 1))

/-- **The pins are weaker than `StageE2Coherent`** (PROVED: equal conductor-one points have the
same orientation). -/
theorem pins_of_stageE2Coherent {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K}
    {print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)}
    (hc : StageE2Coherent pkg hF cp emb κ print) : E2OrientationPins pkg hF cp emb κ print where
  pin := ⟨hc.d_eq, hc.cp_eq, hc.emb_eq, hc.κ_eq⟩
  orient t hs := orientedAtOne_of_y1_eq (hc.y_eq t hs 1) (printOrient_spec print _)

/-- **The package's stage inputs built from a pinned anchor satisfy `E2AnchorPin`** (PROVED, by
definition): if at every retained stage of the address `0` the package's inputs are
`stageInputsOfAnchor 𝒜 …` (base conductor `r_{t+1}`, the anchor's data; at the address `0` the
conductor of the character divides `r_{t+1}`, `thetaCond_zero_dvd_self`), the pins `d = r_{t+1}`,
`cp`, `emb`, `κ` hold. -/
theorem e2AnchorPin_of_stageInputs {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} (𝒜 : PinnedHeegnerAnchor (Ecurve ℓ) pkg.C.K)
    (hr6 : ∀ s, ¬ (pkg.fam Co Ce F hF).Ψ.r s ∣
      6 * newformLevel (Ecurve ℓ) * (discr pkg.C.K).natAbs)
    (Fs : ∀ t, t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs →
      E2StageFacts (pkg.toGenuineSelmerPackage.at_ hF 0).P t)
    (hI : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
      (pkg.toGenuineSelmerPackage.at_ hF 0).I t h =
        (stageInputsOfAnchor 𝒜 (hr6 (t + 1))
          (ZInQ.Contrib.OneProof.Ms2Heegner.thetaCond_zero_dvd_self F _) (Fs t h)).toE2ChainInputsS) :
    E2AnchorPin pkg hF 𝒜.cp 𝒜.emb 𝒜.κ where
  d_eq t h := by rw [hI t h]; rfl
  cp_eq t h := by rw [hI t h]; rfl
  emb_eq t h := by rw [hI t h]; rfl
  κ_eq t h := by rw [hI t h]; rfl

end ZInQ.Contrib.OneProof.Ms3Coherence
