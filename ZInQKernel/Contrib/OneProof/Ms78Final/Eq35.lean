import ZInQKernel.Contrib.OneProof.Ms75Final.Eq35
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.Base77

/-!
# The reduced (3.5) inputs of edition MS7.7: the base on Route B

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), the vanishing of `H³` of the stage
complexes (tex 4774–4777), the calibration and the regularity inputs (tex 4022–4141).

The inputs `Ms75Final.Eq35InputsMS75` of edition MS7.5 carry the narrowed base `E6BaseN`, with
the conjugate duality `H3DualAt` and the inertia row `NOSInertiaTwoPower ℓ` as fields. Their only
consumer reads the stagewise leaf `Eq35LeafS3V` (`Eq35InputsMS75.toLeaf`). Here the base is
`E6BaseN77` (Route B: no duality), the derived package is `E6BaseN77.Q`, over the global
dimension row `hcd`, the Poitou–Tate tail `hPT` and the inertia row `hNOS`, and the other inputs
are those of edition MS7.5 over that package.

* `Eq35InputsMS77` (definition, data): the fields of `Eq35InputsMS75` with `base : E6BaseN77`;
* **`Eq35InputsMS77.toLeaf`**, **`Eq35InputsMS77.toTarget`** (PROVED): the stagewise leaf
  `Eq35LeafS3V` and (3.5), the argument of `Eq35InputsMS75.toLeaf` on the package of Route B;
* **`Eq35InputsMS75.toMS77`** (definition): the inputs of edition MS7.5 give the new ones, for
  every choice of the rows (`E6BaseN.to77`; the derived packages agree, `E6BaseN.to77_Q`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring Filter
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Contrib.OneProof.Ms74Final (OuterValLarge Eq35LeafS3V)
open ZInQ.Contrib.OneProof.Ms75Final (Eq35InputsMS75)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (E6BaseN77 PoitouTateH2Tail)
open ZInQ.Contrib.RC53Assist.CalibrationShape (MilneGlobalDimensionTwo)

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs of edition MS7.7** (definition, data): the fields of
`Ms75Final.Eq35InputsMS75`, with the base on Route B `E6BaseN77` in place of `E6BaseN`, over the
global dimension row `hcd`, the Poitou–Tate tail `hPT` and the inertia row `hNOS`. -/
structure Eq35InputsMS77 (hℓ : 0 < ℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) : Type 1 where
  /-- the base on Route B (Lemma 8.8 on the claim-free core and the central fibre facts, the
  stage prints) -/
  base : E6BaseN77 W pr hN
  /-- the moving constant -/
  cE : ℕ
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the moving inputs -/
  hmov : ZInQ.Contrib.OneProof.Ms3Eq35.RIMovingInputsT (base.Q hcd hPT hNOS) cE
  /-- the ring-instance calibration on the genuine invariants, at `h ≠ 0` (tex 4022–4141) -/
  hinGM : ∀ r : RingInstance W, ∀ hne : r.h ≠ 0,
    Nonempty (Ms7E5.RingInstance.CalRIInputsGM W hℓ vL r.h r.k hne
      ((base.Q hcd hPT hNOS).toRetained.toPackage.uprim r))
  /-- the regularity identification up to units of `Λ_𝔭` (unit split) -/
  IRU : ∀ r : RingInstance W, (base.Q hcd hPT hNOS).toRetained.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} →
        ∃ M : CoordModelUR (base.Q hcd hPT hNOS).toRetained r P, Nonempty (GaloisUR M)
  /-- the outer input, at the starting valuations -/
  houtV : ∀ A, OuterValLarge (base.Q hcd hPT hNOS).toRetained.toPackage A

/-- **The stagewise leaf from the inputs of edition MS7.7** (PROVED): the argument of
`Ms75Final.Eq35InputsMS75.toLeaf`, on the package of Route B, with the central comparison
`E6BaseN77.central3`. -/
theorem Eq35InputsMS77.toLeaf {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77 W pr hN hℓ hcd hPT hNOS) : Eq35LeafS3V ℓ W := by
  obtain ⟨vL, G₀, hvL, hcal⟩ := ZInQ.Contrib.OneProof.Ms3Eq35.cal_of_inputs
    (I.base.Q hcd hPT hNOS).toRetained I.cE I.vL 8 I.hvL I.hmov.toMoving
    (Ms7E13.hin_of_inputsG_elem hℓ hMW
      (fun r => (I.base.Q hcd hPT hNOS).toRetained.toPackage.uprim r)
      (fun r hne => ⟨(I.hinGM r hne).some.toG⟩)
      (Ms7Final.SweepA.ringInstance_h_zero_branch _))
  exact ⟨inferInstance, (I.base.Q hcd hPT hNOS).toRetained.toPackage,
    ⟨fun r => (I.base.central3 hcd hPT hNOS r).toRep.toComparison,
      ⟨2 * vL + 2 * G₀ + 5, fun r =>
        Eq35Leaf.eq46_of_calibrationModelRI hvL (hcal r).some.model.toRI⟩,
      fun r => regularityInputsILPUnit_of_unitSplit (I.base.Q hcd hPT hNOS).toRetained r (I.IRU r),
      I.houtV⟩⟩

/-- **(3.5) from the inputs of edition MS7.7** (PROVED). -/
theorem Eq35InputsMS77.toTarget {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77 W pr hN hℓ hcd hPT hNOS) : Eq35Target W :=
  (I.toLeaf hMW).toTarget

/-- **The inputs of edition MS7.5 give the new ones** (definition), for every choice of the rows:
the base through `E6BaseN.to77`, every other field passed through (the derived packages agree,
`E6BaseN.to77_Q`). -/
def _root_.ZInQ.Contrib.OneProof.Ms75Final.Eq35InputsMS75.toMS77 {hℓ : 0 < ℓ}
    (I : Eq35InputsMS75 W pr hN hℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) : Eq35InputsMS77 W pr hN hℓ hcd hPT hNOS where
  base := Ms7Mx.E6.E6BaseN.to77 I.base
  cE := I.cE
  vL := I.vL
  hvL := I.hvL
  hmov := I.hmov
  hinGM := I.hinGM
  IRU := I.IRU
  houtV := I.houtV

end Inputs

end ZInQ.Contrib.OneProof.Ms78Final
