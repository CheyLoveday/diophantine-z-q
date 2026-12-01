import ZInQKernel.Contrib.OneProof.Ms2Final.Final

/-!
# The stage coherence of the Heegner inputs: the pin and what it gives

Manuscript `diophantine_zq.tex`, tex 2914–2936 ("Choose the CM points `x_d ∈ X₀(N)(H_d)` by
compatible proper ideal lattices and the fixed orientations at `N` … Take their old conductor to be
any `d` currently in use"), 3912–3916 and 4005–4018.

The field `hcoh : E2TraceCoherence …` of `W6hInputsRep` asks, at every retained stage `t + 1` of the
address `0`, that the trace of lane E2's actual point of the stage be the weighted point
`W = Tr_{F_r/K} y_r` of the anchored split-norm stage (`anchorStage … print …`).

* `E2AnchorPin pkg hF cp emb κ` (definition, `Prop`): the identifications the package's data can
  carry at the retained stages of the address `0`: the base conductor is the moving prime
  `r_{t+1}`, and the parametrization, the complex embedding and the identification `ℚ̄ ≃ K̄` are the
  anchor's.
* **`E2AnchorPin.stage_fullAnchor`** (PROVED): under the pin, the Heegner datum that lane E2
  attaches to the stage (`E2ChainInputsS.datum`) is anchored by the anchor's triple
  `(cp, emb, κ)`, as is the datum `printDatum print hu` of the anchored stage.
* **`E2AnchorPin.stage_conductor`** (PROVED): under the pin, the conductor of lane E2's actual point
  `actualPt 0` is `r_{t+1}`.
* **`anchor_fullAnchor`** (PROVED): the datum of the anchored stage is anchored by the same triple.
  (The tree's `splitNormStageOfPrint_weightedPoint` gives `W = (a_r − 2) P` for it.)

What the pin does NOT give, and why `hcoh` is not derived here: lane E2's datum is a
`Classical.choose` (`E2ChainInputsS.datum`, through `gx_step_heegner_at`), and the datum of the
anchored stage is another one (`printDatum`, through `exists_normRelations`). Both are anchored by
the same `(cp, emb, κ)`, but `FullAnchor` (through `GenuineHeegnerAnchor`) only asks that
`ι(y_d) = φ(τ)` for SOME Heegner form of level `N` and discriminant `D_K d²` (an existential over the
forms `(A, B, C)`); it does not fix the orientation at `N` of tex 2915–2917. So the two data may
carry different CM points (another orientation, or another class), and the traces
`Tr_{H_r/K} y_r` of the two may differ (for another orientation, by the Atkin–Lehner sign and a
cuspidal torsion term). No statement about the stage inputs `I` (which only choose `cp`, `emb`,
`κ`, `d`, …) can force the two choices to agree.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Interface

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.BaseZeroAssembly ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3E2.NormCochain
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner (pkg_unitFactor_eq_one)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The pin of the stage Heegner inputs to the anchor** (tex 2914–2921, 3912–3916): at every
retained stage `t + 1` of the address `0` of the family, lane E2's inputs use the base conductor
`d = r_{t+1}` and the anchor's parametrization, complex embedding and identification `ℚ̄ ≃ K̄`.
Kind: definition (`Prop`). -/
structure E2AnchorPin (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K) : Prop where
  /-- the base conductor of the stage `t + 1` is the moving prime `r_{t+1}` -/
  d_eq : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).d = (pkg.fam Co Ce F hF).Ψ.r (t + 1)
  /-- the stage's parametrization is the anchor's -/
  cp_eq : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).cp = cp
  /-- the stage's complex embedding is the anchor's -/
  emb_eq : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).emb = emb
  /-- the stage's identification of the algebraic closures is the anchor's -/
  κ_eq : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).κ = κ

namespace E2AnchorPin

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K}

/-- **Under the pin, lane E2's datum of the stage is anchored by the anchor's triple**
(tex 2914–2917). Kind: PROVED. -/
theorem stage_fullAnchor (hP : E2AnchorPin pkg hF cp emb κ) (t : ℕ)
    (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs) :
    FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).datum := by
  have hA := ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).anchor
  rw [hP.cp_eq t h, hP.emb_eq t h, hP.κ_eq t h] at hA
  exact hA

/-- **Under the pin, the conductor of lane E2's actual point `actualPt 0` is `r_{t+1}`**
(`chainCond d ps 0 = d`; tex 2914–2921). Kind: PROVED. -/
theorem stage_conductor (hP : E2AnchorPin pkg hF cp emb κ) (t : ℕ)
    (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs) :
    chainCond ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).d
        (pkg.toGenuineSelmerPackage.at_ hF 0).P.ps 0 =
      (pkg.fam Co Ce F hF).Ψ.r (t + 1) := by
  rw [← hP.d_eq t h]
  rfl

end E2AnchorPin

/-- **The datum of the anchored stage is anchored by the same triple** (tex 2914–2917).
Kind: PROVED. -/
theorem anchor_fullAnchor {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K}
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)) :
    FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ (printDatum print (pkg_unitFactor_eq_one pkg hF)) :=
  printDatum_anchor print (pkg_unitFactor_eq_one pkg hF)

end ZInQ.Contrib.OneProof.Ms3Interface
