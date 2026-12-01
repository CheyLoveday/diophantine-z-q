import ZInQKernel.Contrib.OneProof.Ms78Final.Eq35M
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalN.Milne

/-!
# The reduced (3.5) inputs over `RIPrintsM`, with the ring-instance calibration read through its
fields

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), the calibration (tex 3987–4141).

`Eq35InputsMS77M` asks at every ring instance with `h ≠ 0` the inputs
`Ms7E5.RingInstance.CalRIInputsGM` (field `hinGM`), read by `Eq35InputsMS77M.toLeaf` through
`CalRIInputsGM.toG` only. Here the same (3.5) inputs ask `Ms7Mx.CalN.CalRIInputsGMN` (Milne's
identity at the structure's pair, the Kummer side with the fields it is read through):

* `Eq35InputsMS77MN` (definition, data): the fields of `Eq35InputsMS77M`, with `hinGM` asking
  `CalRIInputsGMN`;
* **`Eq35InputsMS77MN.toLeaf`**, **`Eq35InputsMS77MN.toTarget`** (PROVED): the stagewise leaf
  `Eq35LeafS3V` and (3.5), by the proof of `Eq35InputsMS77M.toLeaf` with `CalRIInputsGMN.toG`;
* `Eq35InputsMS77M.toN` (definition): the old inputs give the new ones (`hinGM` through
  `CalRIInputsGM.toN`, every other field copied).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring Filter
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Contrib.OneProof.Ms74Final (OuterValLarge Eq35LeafS3V)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (E6BaseN77M PoitouTateH2Tail)
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM RIMovingInputsTM CoordModelURM GaloisURM)
open ZInQ.Contrib.RC53Assist.CalibrationShape (MilneGlobalDimensionTwo)

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs over `RIPrintsM`, with the ring-instance calibration read through
its fields** (definition, data): the fields of `Eq35InputsMS77M`, with the ring-instance
calibration `hinGM` asking `Ms7Mx.CalN.CalRIInputsGMN`. -/
structure Eq35InputsMS77MN (hℓ : 0 < ℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) : Type 1 where
  /-- the base on Route B (Lemma 8.8 on the claim-free core and the central fibre facts, the
  stage prints) -/
  base : E6BaseN77M W pr hN
  /-- the moving constant -/
  cE : ℕ
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the moving inputs -/
  hmov : RIMovingInputsTM (base.Q hcd hPT hNOS) cE
  /-- the ring-instance calibration on the genuine invariants, at `h ≠ 0` (tex 4022–4141), with
  Milne's identity at the structure's pair and the Kummer side read through its fields -/
  hinGM : ∀ r : RingInstance W, ∀ hne : r.h ≠ 0,
    Nonempty (Ms7Mx.CalN.CalRIInputsGMN W hℓ vL r.h r.k hne
      ((base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r))
  /-- the regularity identification up to units of `Λ_𝔭` (unit split) -/
  IRU : ∀ r : RingInstance W, (base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} →
        ∃ M : CoordModelURM (base.Q hcd hPT hNOS).toRetainedM r P, Nonempty (GaloisURM M)
  /-- the outer input, at the starting valuations -/
  houtV : ∀ A, OuterValLarge (base.Q hcd hPT hNOS).toRetainedM.toPackage A

/-- **The stagewise leaf from the new inputs** (PROVED): the proof of `Eq35InputsMS77M.toLeaf`,
the ring-instance calibration read through `Ms7Mx.CalN.CalRIInputsGMN.toG`. -/
theorem Eq35InputsMS77MN.toLeaf {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77MN W pr hN hℓ hcd hPT hNOS) : Eq35LeafS3V ℓ W := by
  obtain ⟨vL, G₀, hvL, hcal⟩ := ZInQ.Contrib.OneProof.Ms7Mx.RSV.cal_of_inputsM
    (I.base.Q hcd hPT hNOS).toRetainedM I.cE I.vL 8 I.hvL I.hmov.toMovingM
    (Ms7E13.hin_of_inputsG_elem hℓ hMW
      (fun r => (I.base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r)
      (fun r hne => ⟨(I.hinGM r hne).some.toG⟩)
      (Ms7Final.SweepA.ringInstance_h_zero_branch _))
  exact ⟨inferInstance, (I.base.Q hcd hPT hNOS).toRetainedM.toPackage,
    ⟨fun r => (I.base.central3 hcd hPT hNOS r).toRep.toComparison,
      ⟨2 * vL + 2 * G₀ + 5, fun r =>
        Eq35Leaf.eq46_of_calibrationModelRI hvL (hcal r).some.model.toRI⟩,
      fun r => ZInQ.Contrib.OneProof.Ms7Mx.RSV.regularityInputsILPUnit_of_unitSplitM
        (I.base.Q hcd hPT hNOS).toRetainedM r (I.IRU r),
      I.houtV⟩⟩

/-- **(3.5) from the new inputs** (PROVED). -/
theorem Eq35InputsMS77MN.toTarget {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77MN W pr hN hℓ hcd hPT hNOS) : Eq35Target W :=
  (I.toLeaf hMW).toTarget

/-- **The old inputs give the new ones** (definition): the ring-instance calibration through
`Ms7E5.RingInstance.CalRIInputsGM.toN`, every other field copied. -/
def Eq35InputsMS77M.toN {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo} {hPT : PoitouTateH2Tail}
    {hNOS : NOSInertiaTwoPower ℓ} (I : Eq35InputsMS77M W pr hN hℓ hcd hPT hNOS) :
    Eq35InputsMS77MN W pr hN hℓ hcd hPT hNOS where
  base := I.base
  cE := I.cE
  vL := I.vL
  hvL := I.hvL
  hmov := I.hmov
  hinGM r hne := (I.hinGM r hne).map Ms7E5.RingInstance.CalRIInputsGM.toN
  IRU := I.IRU
  houtV := I.houtV

end Inputs

end ZInQ.Contrib.OneProof.Ms78Final
