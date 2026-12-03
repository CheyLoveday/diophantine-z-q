import ZInQKernel.Contrib.OneProof.Ms77Final.Book
import ZInQKernel.Contrib.OneProof.Ms7Mx.MLDLevel.Uniform
import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.MovingCong
import ZInQKernel.Contrib.OneProof.Ms78Final.Eq35MF
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.Eq35Q

/-!
# Two narrowings threaded into the leaves: the moving congruence, the level-wise local duality

Manuscript `diophantine_zq.tex`: the moving-character Proposition (tex 3500–3702) as used at
tex 4066–4075; the calibration's local duality (Milne, ADT, 2nd ed., I.3.4 with Remark I.3.5).

* **The moving inputs with the congruence** (R16's `MovingCong`): `Eq35InputsMS77MC` is
  `Eq35InputsMS77MF` with `hmov` asking `R16.MovingCong.RIMovingInputsTMC` (the congruence
  `r_s ≡ 1 (mod 2^{2s})` and the trace bound) instead of `RSV.RIMovingInputsTM` (tame inertia and
  degree one, read only to derive that congruence). **`Eq35InputsMS77MC.toLeaf`** (PROVED): the
  stagewise leaf, by the proof of `Eq35InputsMS77MN.toLeaf` with `cal_of_inputsMC` and the
  finiteness of Ш at every ring instance from the prints; `Eq35InputsMS77MF.toC` (definition): the
  inputs of G2″ give the new ones (`RIMovingInputsTM.toC`).
* **The moving constant fixed by the leaf** (lane (d)'s `MQ.Eq35Q`): `Eq35InputsMS77MCQ … cE` is
  `Eq35InputsMS77MC` with `cE` a parameter (the leaf fixes it to the constant of the fixed Tate
  image, tex 3507–3512); `toMC` (definition), `toLeaf` (PROVED); `MQ.Eq35InputsMS77MFQ.toCQ`
  (definition): lane (d)'s inputs at a fixed constant give the new ones.
* **Local duality with a sign at each level** (lane (e)'s `MLDLevel`): `CalibrationBookPropsU4L`
  is `CalibrationBookPropsU4` with `milneLocalDuality` asking
  `MLDLevel.MilneLocalDualityPrintLevelwiseSign` (Remark I.3.5's sign allowed to depend on the
  level) instead of the uniform-sign `MilneLocalDualityPrintUpToSign`; `toU4` (PROVED, through
  `milneLocalDualityPrintUpToSign_of_levelwiseSign`); `levelwiseSign_of_upToSign` and
  `CalibrationBookPropsU4.toL` (PROVED): the uniform sign gives a sign at each level.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3a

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
open ZInQ.Contrib.OneProof.Ms78Final (Eq35InputsMS77MF)
open ZInQKernel.OneProof.R16.MovingCong (RIMovingInputsTMC cal_of_inputsMC)

/-! ## The moving inputs with the congruence -/

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs with the moving congruence** (definition, data): the fields of
`Eq35InputsMS77MF`, with `hmov` asking `R16.MovingCong.RIMovingInputsTMC`. -/
structure Eq35InputsMS77MC (hℓ : 0 < ℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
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
  /-- the moving inputs: the congruence `r_s ≡ 1 (mod 2^{2s})` and the trace bound -/
  hmov : RIMovingInputsTMC (base.Q hcd hPT hNOS) cE
  /-- the ring-instance calibration on the genuine invariants, at `h ≠ 0` (tex 4022–4141), with
  Milne's identity at the structure's pair under the finiteness of Ш and the Kummer side read
  through its fields -/
  hinGM : ∀ r : RingInstance W, ∀ hne : r.h ≠ 0,
    Nonempty (Ms7Mx.CalN.CalRIInputsGMF W hℓ vL r.h r.k hne
      ((base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r))
  /-- the regularity identification up to units of `Λ_𝔭` (unit split) -/
  IRU : ∀ r : RingInstance W, (base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} →
        ∃ M : CoordModelURM (base.Q hcd hPT hNOS).toRetainedM r P, Nonempty (GaloisURM M)
  /-- the outer input, at the starting valuations -/
  houtV : ∀ A, OuterValLarge (base.Q hcd hPT hNOS).toRetainedM.toPackage A

/-- **The stagewise leaf from the inputs with the congruence** (PROVED): the proof of
`Eq35InputsMS77MN.toLeaf`, the calibration by `R16.MovingCong.cal_of_inputsMC` and the ring-instance
inputs through `CalRIInputsGMF.toGMN` (the finiteness of Ш from the prints `Pr`,
`R17.ShaFin.finite_shaTwo_pair_of_ringInstance`) and `CalRIInputsGMN.toG`. -/
theorem Eq35InputsMS77MC.toLeaf {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} (Pr : Prints)
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77MC W pr hN hℓ hcd hPT hNOS) : Eq35LeafS3V ℓ W := by
  obtain ⟨vL, G₀, hvL, hcal⟩ := cal_of_inputsMC
    (I.base.Q hcd hPT hNOS).toRetainedM I.cE I.vL 8 I.hvL I.hmov.toMovingMC
    (Ms7E13.hin_of_inputsG_elem hℓ hMW
      (fun r => (I.base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r)
      (fun r hne => ⟨((I.hinGM r hne).some.toGMN
        (Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ringInstance Pr hℓ r hne)).toG⟩)
      (Ms7Final.SweepA.ringInstance_h_zero_branch _))
  exact ⟨inferInstance, (I.base.Q hcd hPT hNOS).toRetainedM.toPackage,
    ⟨fun r => (I.base.central3 hcd hPT hNOS r).toRep.toComparison,
      ⟨2 * vL + 2 * G₀ + 5, fun r =>
        Eq35Leaf.eq46_of_calibrationModelRI hvL (hcal r).some.model.toRI⟩,
      fun r => ZInQ.Contrib.OneProof.Ms7Mx.RSV.regularityInputsILPUnit_of_unitSplitM
        (I.base.Q hcd hPT hNOS).toRetainedM r (I.IRU r),
      I.houtV⟩⟩

/-- **The inputs of G2″ give the new ones** (definition): `hmov` through
`R16.MovingCong.RIMovingInputsTM.toC`, every other field copied. -/
def _root_.ZInQ.Contrib.OneProof.Ms78Final.Eq35InputsMS77MF.toC {hℓ : 0 < ℓ}
    {hcd : MilneGlobalDimensionTwo} {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    (I : Eq35InputsMS77MF W pr hN hℓ hcd hPT hNOS) : Eq35InputsMS77MC W pr hN hℓ hcd hPT hNOS where
  base := I.base
  cE := I.cE
  vL := I.vL
  hvL := I.hvL
  hmov := ZInQKernel.OneProof.R16.MovingCong.RIMovingInputsTM.toC I.hmov
  hinGM := I.hinGM
  IRU := I.IRU
  houtV := I.houtV

variable (W pr hN) in
/-- **The reduced (3.5) inputs with the moving congruence, the moving constant a parameter**
(definition, data): the fields of `Eq35InputsMS77MC` other than `cE`, verbatim (lane (d)'s
`MQ.Eq35InputsMS77MFQ` with R16's moving congruence; the leaf fixes `cE` to the constant of the
fixed Tate image, tex 3507–3512). -/
structure Eq35InputsMS77MCQ (hℓ : 0 < ℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) (cE : ℕ) : Type 1 where
  /-- the base on Route B (Lemma 8.8 on the claim-free core and the central fibre facts, the
  stage prints) -/
  base : E6BaseN77M W pr hN
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the moving inputs at the fixed moving constant: the congruence and the trace bound -/
  hmov : RIMovingInputsTMC (base.Q hcd hPT hNOS) cE
  /-- the ring-instance calibration on the genuine invariants, at `h ≠ 0` (tex 4022–4141), with
  Milne's identity at the structure's pair under the finiteness of Ш and the Kummer side read
  through its fields -/
  hinGM : ∀ r : RingInstance W, ∀ hne : r.h ≠ 0,
    Nonempty (Ms7Mx.CalN.CalRIInputsGMF W hℓ vL r.h r.k hne
      ((base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r))
  /-- the regularity identification up to units of `Λ_𝔭` (unit split) -/
  IRU : ∀ r : RingInstance W, (base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} →
        ∃ M : CoordModelURM (base.Q hcd hPT hNOS).toRetainedM r P, Nonempty (GaloisURM M)
  /-- the outer input, at the starting valuations -/
  houtV : ∀ A, OuterValLarge (base.Q hcd hPT hNOS).toRetainedM.toPackage A

/-- **The inputs with the constant a field** (definition): `cE` the parameter, every other field
copied. -/
def Eq35InputsMS77MCQ.toMC {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} {cE : ℕ}
    (I : Eq35InputsMS77MCQ W pr hN hℓ hcd hPT hNOS cE) :
    Eq35InputsMS77MC W pr hN hℓ hcd hPT hNOS where
  base := I.base
  cE := cE
  vL := I.vL
  hvL := I.hvL
  hmov := I.hmov
  hinGM := I.hinGM
  IRU := I.IRU
  houtV := I.houtV

/-- **The stagewise leaf from the inputs at a fixed constant** (PROVED: `Eq35InputsMS77MC.toLeaf`
at `toMC`). -/
theorem Eq35InputsMS77MCQ.toLeaf {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} {cE : ℕ} (Pr : Prints)
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77MCQ W pr hN hℓ hcd hPT hNOS cE) : Eq35LeafS3V ℓ W :=
  I.toMC.toLeaf Pr hMW

/-- **Lane (d)'s inputs at a fixed constant give the new ones** (definition): `hmov` through
`R16.MovingCong.RIMovingInputsTM.toC`, every other field copied. -/
def _root_.ZInQ.Contrib.OneProof.Ms7Mx.MQ.Eq35InputsMS77MFQ.toCQ {hℓ : 0 < ℓ}
    {hcd : MilneGlobalDimensionTwo} {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    {cE : ℕ} (I : Ms7Mx.MQ.Eq35InputsMS77MFQ W pr hN hℓ hcd hPT hNOS cE) :
    Eq35InputsMS77MCQ W pr hN hℓ hcd hPT hNOS cE where
  base := I.base
  vL := I.vL
  hvL := I.hvL
  hmov := ZInQKernel.OneProof.R16.MovingCong.RIMovingInputsTM.toC I.hmov
  hinGM := I.hinGM
  IRU := I.IRU
  houtV := I.houtV

end Inputs

/-! ## Local duality with a sign at each level -/

section Book

open ZInQ.Contrib.OneProof.Ms7E5.Duality (MilneLocalDualityPrintUpToSign)
open ZInQ.Contrib.RC53Assist.DerivedKummer
open ZInQ.Contrib.OneProof.Ms77Final (CalibrationBookPropsU4)

/-- **The uniform sign gives a sign at each level** (PROVED: take `ε_n := ε`). -/
theorem levelwiseSign_of_upToSign (h : MilneLocalDualityPrintUpToSign) :
    Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign := fun F _ _ _ _ _ _ B _ => by
  obtain ⟨D, ε, hε, hD⟩ := h F B
  exact ⟨D, fun n hn => ⟨ε, hε, fun p y => hD n hn p y⟩⟩

/-- **The four book inputs with the local duality asked level-wise** (definition, PRINT and GLUE
inputs): the fields of `Ms77Final.CalibrationBookPropsU4`, with `milneLocalDuality` asking
`MLDLevel.MilneLocalDualityPrintLevelwiseSign` (Milne, ADT, I.3.4 with Remark I.3.5, the sign at
each level). -/
structure CalibrationBookPropsU4L : Prop where
  /-- Milne, ADT, I.3.4 with I.3.2 and Remark I.3.5, with a sign at each level. -/
  milneLocalDuality : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign
  /-- As `CalibrationBookPropsU4.milneFiniteLocalDuality`. -/
  milneFiniteLocalDuality : MilneFiniteLocalDualityPrint
  /-- As `CalibrationBookPropsU4.milneGlobalDimensionTwo`. -/
  milneGlobalDimensionTwo : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo
  /-- As `CalibrationBookPropsU4.nekovarGlobalDuality`. -/
  nekovarGlobalDuality : ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobalDuality

/-- **The level-wise book inputs give the uniform-sign ones** (PROVED: the uniform sign by lane
(e)'s `milneLocalDualityPrintUpToSign_of_levelwiseSign`, the other fields copied). -/
theorem CalibrationBookPropsU4L.toU4 (B : CalibrationBookPropsU4L) : CalibrationBookPropsU4 where
  milneLocalDuality :=
    Ms7Mx.MLDLevel.milneLocalDualityPrintUpToSign_of_levelwiseSign B.milneLocalDuality
  milneFiniteLocalDuality := B.milneFiniteLocalDuality
  milneGlobalDimensionTwo := B.milneGlobalDimensionTwo
  nekovarGlobalDuality := B.nekovarGlobalDuality

/-- **The uniform-sign book inputs give the level-wise ones** (PROVED). -/
theorem _root_.ZInQ.Contrib.OneProof.Ms77Final.CalibrationBookPropsU4.toL
    (B : CalibrationBookPropsU4) : CalibrationBookPropsU4L where
  milneLocalDuality := levelwiseSign_of_upToSign B.milneLocalDuality
  milneFiniteLocalDuality := B.milneFiniteLocalDuality
  milneGlobalDimensionTwo := B.milneGlobalDimensionTwo
  nekovarGlobalDuality := B.nekovarGlobalDuality

end Book

end ZInQ.Contrib.OneProof.Ms7Mx.G3a
