import ZInQKernel.Contrib.OneProof.Ms74Final.Eq35
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.Base

/-!
# Theorem 5.3, edition MS7.5: the reduced (3.5) inputs on the narrowed base

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), Lemma `ex:arith-conjugate-duality`
(tex 2761–2777), Lemma 8.8 (tex 3895–3986), the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4909–5202).

The inputs `Ms74Final.Eq35InputsMS74` of edition MS7.4 carry the base `Ms7E6.E6Base` (the duality
`ConjDualityAt` and the central comparison `CentralComparisonPre`). Here the base is the narrowed
`Ms7Mx.E6.E6BaseN`: the duality only in degrees `3` and `0` (`H3DualAt`, split into the two rows
`DualCondSplit0` and `H3DualCore`), the central comparison split into the comparison on the core
and the three central fibre facts (`centralComparisonPre_iff`).

* `Eq35InputsMS75` (definition, data): the fields of `Eq35InputsMS74` with `base : E6BaseN`;
* `Eq35InputsMS75.toLeaf`, `Eq35InputsMS75.toTarget` (PROVED): the stagewise leaf `Eq35LeafS3V` and
  (3.5), by the argument of `Eq35InputsMS74.toLeaf` on the derived package `E6BaseN.Q`;
* `Eq35InputsMS74.toMS75` (definition): the inputs of edition MS7.4 give the new ones
  (`E6Base.toN`; the derived packages agree by `E6Base.toN_Q`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Final

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring Filter
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Contrib.OneProof.Ms74Final (OuterValLarge Eq35LeafS3V Eq35InputsMS74)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (E6BaseN)

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs of edition MS7.5** (definition, data): the fields of
`Ms74Final.Eq35InputsMS74`, with the narrowed base `E6BaseN` in place of `Ms7E6.E6Base`. -/
structure Eq35InputsMS75 (hℓ : 0 < ℓ) : Type 1 where
  /-- the narrowed base (the duality in degrees `3` and `0`, Lemma 8.8 on the claim-free core and
  the central fibre facts, the stage prints) -/
  base : E6BaseN W pr hN
  /-- the moving constant -/
  cE : ℕ
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the moving inputs -/
  hmov : ZInQ.Contrib.OneProof.Ms3Eq35.RIMovingInputsT base.Q cE
  /-- the ring-instance calibration on the genuine invariants, at `h ≠ 0` (tex 4022–4141) -/
  hinGM : ∀ r : RingInstance W, ∀ hne : r.h ≠ 0,
    Nonempty (Ms7E5.RingInstance.CalRIInputsGM W hℓ vL r.h r.k hne
      (base.Q.toRetained.toPackage.uprim r))
  /-- the regularity identification up to units of `Λ_𝔭` (unit split) -/
  IRU : ∀ r : RingInstance W, base.Q.toRetained.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} → ∃ M : CoordModelUR base.Q.toRetained r P, Nonempty (GaloisUR M)
  /-- the outer input, at the starting valuations -/
  houtV : ∀ A, OuterValLarge base.Q.toRetained.toPackage A

/-- **The stagewise leaf from the inputs of edition MS7.5** (PROVED): the argument of
`Ms74Final.Eq35InputsMS74.toLeaf`, on the package derived from the narrowed base, with the central
comparison `E6BaseN.central3`. -/
theorem Eq35InputsMS75.toLeaf {hℓ : 0 < ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS75 W pr hN hℓ) : Eq35LeafS3V ℓ W := by
  obtain ⟨vL, G₀, hvL, hcal⟩ := ZInQ.Contrib.OneProof.Ms3Eq35.cal_of_inputs I.base.Q.toRetained
    I.cE I.vL 8 I.hvL I.hmov.toMoving
    (Ms7E13.hin_of_inputsG_elem hℓ hMW
      (fun r => I.base.Q.toRetained.toPackage.uprim r) (fun r hne => ⟨(I.hinGM r hne).some.toG⟩)
      (Ms7Final.SweepA.ringInstance_h_zero_branch _))
  exact ⟨inferInstance, I.base.Q.toRetained.toPackage,
    ⟨fun r => (I.base.central3 r).toRep.toComparison,
      ⟨2 * vL + 2 * G₀ + 5, fun r =>
        Eq35Leaf.eq46_of_calibrationModelRI hvL (hcal r).some.model.toRI⟩,
      fun r => regularityInputsILPUnit_of_unitSplit I.base.Q.toRetained r (I.IRU r), I.houtV⟩⟩

/-- **(3.5) from the inputs of edition MS7.5** (PROVED). -/
theorem Eq35InputsMS75.toTarget {hℓ : 0 < ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS75 W pr hN hℓ) : Eq35Target W :=
  (I.toLeaf hMW).toTarget

/-- **The inputs of edition MS7.4 give the new ones** (definition): the base through
`E6Base.toN`, every other field passed through (the derived packages agree, `E6Base.toN_Q`). -/
def _root_.ZInQ.Contrib.OneProof.Ms74Final.Eq35InputsMS74.toMS75 {hℓ : 0 < ℓ}
    (I : Eq35InputsMS74 W pr hN hℓ) :
    Eq35InputsMS75 W pr hN hℓ where
  base := Ms7Mx.E6.E6Base.toN I.base
  cE := I.cE
  vL := I.vL
  hvL := I.hvL
  hmov := I.hmov
  hinGM := I.hinGM
  IRU := I.IRU
  houtV := I.houtV

end Inputs

end ZInQ.Contrib.OneProof.Ms75Final
