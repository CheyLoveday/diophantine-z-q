import ZInQKernel.Contrib.OneProof.Ms78Final.Eq35
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.Base77M

/-!
# The reduced (3.5) inputs of edition MS7.7 over `RIPrintsM`

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), the vanishing of `H³` of the stage
complexes (tex 4774–4777), the calibration and the regularity inputs (tex 4022–4141).

The inputs `Eq35InputsMS77` (base on Route B) are stated over the printed inputs `pr : RIPrints`,
whose retained models are chosen through Silverman VII.6.3. Here the same inputs are stated over
`pr : RSV.RIPrintsM` (no Silverman VII.6.3): the base is `E6BaseN77M`, the derived package is
`E6BaseN77M.Q`, and the moving inputs and the regularity models are those of `RIPrintsM`
(`RSV.RIMovingInputsTM`, `RSV.CoordModelURM`, `RSV.GaloisURM`). The value read by the consumer
is the same.

* `Eq35InputsMS77M` (definition, data): the fields of `Eq35InputsMS77` with `base : E6BaseN77M`;
* **`Eq35InputsMS77M.toLeaf`**, **`Eq35InputsMS77M.toTarget`** (PROVED): the stagewise leaf
  `Eq35LeafS3V` and (3.5), the argument of `Eq35InputsMS77.toLeaf` on the package over
  `RIPrintsM`;
* **`Eq35InputsMS77.toM`**, **`Eq35InputsMS75.toMS77M`** (definitions): the inputs over
  `pr : RIPrints` (of this edition and of edition MS7.5) give the new ones at
  `RSV.riPrintsM_of_riPrints pr`, for every choice of the rows (`E6BaseN77.toM`; the packages
  agree, `E6BaseN77.toM_Q`; the fields are read on `RIPrintsM` by `RSV.riMovingInputsTM_of`,
  `RSV.coordModelURM_of`, `RSV.galoisURM_of`).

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
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (E6BaseN77M PoitouTateH2Tail)
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM riPrintsM_of_riPrints RIMovingInputsTM
  CoordModelURM GaloisURM)
open ZInQ.Contrib.RC53Assist.CalibrationShape (MilneGlobalDimensionTwo)

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs of edition MS7.7 over `RIPrintsM`** (definition, data): the fields
of `Eq35InputsMS77`, at the printed inputs `pr : RIPrintsM`, with the base `E6BaseN77M`, over the
global dimension row `hcd`, the Poitou–Tate tail `hPT` and the inertia row `hNOS`. -/
structure Eq35InputsMS77M (hℓ : 0 < ℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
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
  /-- the ring-instance calibration on the genuine invariants, at `h ≠ 0` (tex 4022–4141) -/
  hinGM : ∀ r : RingInstance W, ∀ hne : r.h ≠ 0,
    Nonempty (Ms7E5.RingInstance.CalRIInputsGM W hℓ vL r.h r.k hne
      ((base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r))
  /-- the regularity identification up to units of `Λ_𝔭` (unit split) -/
  IRU : ∀ r : RingInstance W, (base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} →
        ∃ M : CoordModelURM (base.Q hcd hPT hNOS).toRetainedM r P, Nonempty (GaloisURM M)
  /-- the outer input, at the starting valuations -/
  houtV : ∀ A, OuterValLarge (base.Q hcd hPT hNOS).toRetainedM.toPackage A

/-- **The stagewise leaf from the inputs over `RIPrintsM`** (PROVED): the argument of
`Eq35InputsMS77.toLeaf`, on the package of Route B over `RIPrintsM`, with the central comparison
`E6BaseN77M.central3`. -/
theorem Eq35InputsMS77M.toLeaf {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77M W pr hN hℓ hcd hPT hNOS) : Eq35LeafS3V ℓ W := by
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

/-- **(3.5) from the inputs over `RIPrintsM`** (PROVED). -/
theorem Eq35InputsMS77M.toTarget {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77M W pr hN hℓ hcd hPT hNOS) : Eq35Target W :=
  (I.toLeaf hMW).toTarget

end Inputs

section Old

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

/-- **The inputs over `RIPrints` give the inputs over `RIPrintsM`** (definition) at
`RSV.riPrintsM_of_riPrints pr`, for every choice of the rows: the base through `E6BaseN77.toM`,
the moving inputs and the regularity models read on `RIPrintsM`, every other field passed through
(the packages agree, `E6BaseN77.toM_Q`). -/
def Eq35InputsMS77.toM {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo} {hPT : PoitouTateH2Tail}
    {hNOS : NOSInertiaTwoPower ℓ} (I : Eq35InputsMS77 W pr hN hℓ hcd hPT hNOS) :
    Eq35InputsMS77M W (riPrintsM_of_riPrints pr) hN hℓ hcd hPT hNOS where
  base := Ms7Mx.E6.E6BaseN77.toM I.base
  cE := I.cE
  vL := I.vL
  hvL := I.hvL
  hmov := ZInQ.Contrib.OneProof.Ms7Mx.RSV.riMovingInputsTM_of I.hmov
  hinGM := I.hinGM
  IRU r h P _ h1 h2 := by
    obtain ⟨M, ⟨G⟩⟩ := I.IRU r h P h1 h2
    exact ⟨ZInQ.Contrib.OneProof.Ms7Mx.RSV.coordModelURM_of M,
      ⟨ZInQ.Contrib.OneProof.Ms7Mx.RSV.galoisURM_of G⟩⟩
  houtV := I.houtV

/-- **The inputs of edition MS7.5 give the inputs over `RIPrintsM`** (definition), for every
choice of the rows: `Eq35InputsMS75.toMS77` followed by `Eq35InputsMS77.toM`. -/
def _root_.ZInQ.Contrib.OneProof.Ms75Final.Eq35InputsMS75.toMS77M {hℓ : 0 < ℓ}
    (I : Eq35InputsMS75 W pr hN hℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) :
    Eq35InputsMS77M W (riPrintsM_of_riPrints pr) hN hℓ hcd hPT hNOS :=
  (I.toMS77 hcd hPT hNOS).toM

end Old

end ZInQ.Contrib.OneProof.Ms78Final
