import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Thread
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_R17_ShaFin
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd
import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.LeafNC

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Thread`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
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
section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}
variable (W pr hN) in
/-- **The reduced (3.5) inputs with the moving congruence** (definition, data): the fields of
`Eq35InputsMS77MF`, with `hmov` asking `R16.MovingCong.RIMovingInputsTMC`. -/
structure Eq35InputsMS77MCNB (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) : Type 1 where
  /-- the base on Route B without Lemma 8.8's comparison core (R16: the stagewise leaf's field
  `central` is not read): the central fibre facts and the stage prints -/
  base : ZInQKernel.OneProof.R16.LeafNC.E6BaseN77MW W pr hN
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
    Nonempty (Ms7Mx.CalN.CalRIInputsGMF W hℓ.1 vL r.h r.k hne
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
`R17.ShaFin.finite_shaTwo_pair_of_ringInstanceNB`) and `CalRIInputsGMN.toG`. -/
theorem Eq35InputsMS77MCNB.toLeaf {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hprepOdd : ∀ d : ℤ, W.prepared d → Odd d)
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77MCNB W pr hN hℓ hcd hPT hNOS) :
    ZInQKernel.OneProof.R16.LeafNC.Eq35LeafS3W ℓ W := by
  obtain ⟨vL, G₀, hvL, hcal⟩ := cal_of_inputsMC
    (I.base.Q hcd hPT hNOS).toRetainedM I.cE I.vL 8 I.hvL I.hmov.toMovingMC
    (Ms7E13.hin_of_inputsG_elem hℓ.1 hMW
      (fun r => (I.base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r)
      (fun r hne => ⟨((I.hinGM r hne).some.toGMN
        (Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ringInstanceNB Pr hℓ r hne
          (hprepOdd r.h r.prepared))).toG⟩)
      (Ms7Final.SweepA.ringInstance_h_zero_branch _))
  exact ⟨inferInstance, (I.base.Q hcd hPT hNOS).toRetainedM.toPackage,
    ⟨⟨2 * vL + 2 * G₀ + 5, fun r =>
        Eq35Leaf.eq46_of_calibrationModelRI hvL (hcal r).some.model.toRI⟩,
      fun r => ZInQ.Contrib.OneProof.Ms7Mx.RSV.regularityInputsILPUnit_of_unitSplitM
        (I.base.Q hcd hPT hNOS).toRetainedM r (I.IRU r),
      I.houtV⟩⟩

variable (W pr hN) in
/-- **The reduced (3.5) inputs with the moving congruence, the moving constant a parameter**
(definition, data): the fields of `Eq35InputsMS77MCNB` other than `cE`, verbatim (lane (d)'s
`MQ.Eq35InputsMS77MFQ` with R16's moving congruence; the leaf fixes `cE` to the constant of the
fixed Tate image, tex 3507–3512). -/
structure Eq35InputsMS77MCQNB (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) (cE : ℕ) : Type 1 where
  /-- the base on Route B without Lemma 8.8's comparison core (R16: the stagewise leaf's field
  `central` is not read): the central fibre facts and the stage prints -/
  base : ZInQKernel.OneProof.R16.LeafNC.E6BaseN77MW W pr hN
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
    Nonempty (Ms7Mx.CalN.CalRIInputsGMF W hℓ.1 vL r.h r.k hne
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
def Eq35InputsMS77MCQNB.toMC {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} {cE : ℕ}
    (I : Eq35InputsMS77MCQNB W pr hN hℓ hcd hPT hNOS cE) :
    Eq35InputsMS77MCNB W pr hN hℓ hcd hPT hNOS where
  base := I.base
  cE := cE
  vL := I.vL
  hvL := I.hvL
  hmov := I.hmov
  hinGM := I.hinGM
  IRU := I.IRU
  houtV := I.houtV

/-- **The stagewise leaf from the inputs at a fixed constant** (PROVED: `Eq35InputsMS77MCNB.toLeaf`
at `toMC`). -/
theorem Eq35InputsMS77MCQNB.toLeaf {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} {cE : ℕ} (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hprepOdd : ∀ d : ℤ, W.prepared d → Odd d)
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS77MCQNB W pr hN hℓ hcd hPT hNOS cE) :
    ZInQKernel.OneProof.R16.LeafNC.Eq35LeafS3W ℓ W :=
  I.toMC.toLeaf Pr hprepOdd hMW

end Inputs

end ZInQ.Contrib.OneProof.Ms7Mx.G3a
