import ZInQKernel.Contrib.OneProof.Ms3Eq35.Claims
import ZInQKernel.Contrib.OneProof.Ms3Eq35.Cal.Fit
import ZInQKernel.Contrib.OneProof.Ms2Final.Final
import ZInQKernel.Contrib.OneProof.Ms3Eq35.RegOut.Reg
import ZInQKernel.Contrib.OneProof.Ms3Eq35.RegOut.Out

/-!
# Lane T7: the (3.5) inputs of the final theorem from the derived package

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446) and the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4927–4972).

The final theorem `restrictedConverseGenuine_of_leavesMS2` takes, at every admissible `ℓ` and genus
partner `h`, the (3.5) inputs `W8aEq35Inputs W`. This file builds them from

* the derived ring-instance package `RetainedPackageT` (`Claims.lean`: `hpin`, `resH0`, `resH3`,
  `notBdry`, `corank` PROVED from the text's support, the stage statements and the central fibre
  facts), with the level condition `N ≠ 0` from the prints (`ms2_level`);
* the calibration inputs of lane T7a (`Cal/Adapter.lean`), whose field `hne : h ≠ 0` is PROVED
  here from the presentation (`RIMovingInputsT.toMoving`);
* lane T7b's reductions of `hreg` (`RegPrimeInputs`, `hreg_of_regPrimeInputs`) and `hout`
  (`OuterInputs`, `hout_of_outerInputs`);
* `central` (Lemma 8.8, another lane) as an input.

PROVED / definitions:
* `RIMovingInputsT`, **`RIMovingInputsT.toMoving`**;
* **`w8aEq35Inputs_of_T`**: `W8aEq35Inputs W`;
* **`w8aEq35Inputs_of_T_ret`**: its package is the derived one (definitional);
* **`w8aEq35Inputs_T7`**: `W8aEq35Inputs W` with every field of lane T7 reduced (the package
  derived, `cal` from lane T7a's inputs, `hreg`, `hout` from lane T7b's inputs, `central` an
  input);
* **`level_ne_zero_of_prints`**: `N ≠ 0` at an admissible `ℓ`, from the prints.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CentralComparisonRep)
open ZInQ.Contrib.OneProof.Ms2Final (W8aEq35Inputs ms2_level)
open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm Prints)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

/-- **`N ≠ 0` at an admissible `ℓ`** from the prints (`ms2_level`, through BCDT).
Kind: PROVED (from the prints). -/
theorem level_ne_zero_of_prints (P : Prints) {ℓ : ℕ} (hadm : Adm ℓ) :
    newformLevel (Ecurve ℓ) ≠ 0 :=
  ms2_level P ℓ hadm

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

/-- **The moving-prime inputs of the calibration without `h ≠ 0`** (lane T7a's
`RIMovingInputs`, whose field `hne` is proved here from the presentation). Kind: definition
(a proposition). -/
structure RIMovingInputsT (Q : RetainedPackageT W pr hN) (cE : ℕ) : Prop where
  tame : ZInQ.Contrib.OneProof.Ms2Calibration.TameInertiaTwoPower
  deg : ∀ (r : RingInstance W) (s : ℕ),
    Nat.card (NumberField.RingOfIntegers (Q.D r).P.K ⧸ ((Q.D r).P.Ψ.placeR s).asIdeal) =
      (Q.D r).P.Ψ.r s
  trace : ∀ (r : RingInstance W) (s : ℕ),
    ZInQ.Contrib.OneProof.MsCalibration.MovingTraceBound ℓ ((Q.D r).P.Ψ.r s) cE

/-- **`h ≠ 0` is PROVED** from the presentation (`√h ≠ 0`). Kind: PROVED. -/
theorem RIMovingInputsT.toMoving {Q : RetainedPackageT W pr hN} {cE : ℕ}
    (hm : RIMovingInputsT Q cE) : RIMovingInputs Q.toRetained cE where
  tame := hm.tame
  deg := hm.deg
  trace := hm.trace
  hne r := h_ne_zero_of_presentation (Q.D r).P

/-- **The (3.5) inputs of the final theorem from the derived package** (tex 2441–2446,
4909–5202). Kind: definition. -/
def w8aEq35Inputs_of_T (Q : RetainedPackageT W pr hN)
    (central : ∀ r, CentralComparisonRep Q.toRetained.toPackage r)
    (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL) (hmov : RIMovingInputsT Q cE)
    (hin : ∀ r : RingInstance W,
      Nonempty (CalRIInputs W vL G₀ r.h r.k (Q.toRetained.toPackage.uprim r)))
    (hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (Q.toRetained.toPackage.uprim r))
    (hout : ∀ A, OuterPinnedNoGen Q.toRetained.toPackage A) : W8aEq35Inputs W :=
  w8aEq35Inputs_of_calInputs pr Q.toRetained central cE vL G₀ hvL hmov.toMoving hin hreg hout

/-- The package of the inputs is the derived one. Kind: PROVED. -/
theorem w8aEq35Inputs_of_T_ret (Q : RetainedPackageT W pr hN)
    (central : ∀ r, CentralComparisonRep Q.toRetained.toPackage r)
    (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL) (hmov : RIMovingInputsT Q cE)
    (hin : ∀ r : RingInstance W,
      Nonempty (CalRIInputs W vL G₀ r.h r.k (Q.toRetained.toPackage.uprim r)))
    (hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (Q.toRetained.toPackage.uprim r))
    (hout : ∀ A, OuterPinnedNoGen Q.toRetained.toPackage A) :
    (w8aEq35Inputs_of_T Q central cE vL G₀ hvL hmov hin hreg hout).ret = Q.toRetained :=
  rfl

/-- **The (3.5) inputs of the final theorem with every lane-T7 field reduced** (tex 2441–2446,
4909–5202): the derived package (`hpin`, `resH0`, `resH3`, `notBdry`, `corank` PROVED from the
text's support, stage statements and central fibre facts), `cal` from lane T7a's inputs, `hreg`
and `hout` from lane T7b's inputs, and `central` (Lemma 8.8) as an input. Kind: definition. -/
def w8aEq35Inputs_T7 (Q : RetainedPackageT W pr hN)
    (central : ∀ r, CentralComparisonRep Q.toRetained.toPackage r)
    (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL) (hmov : RIMovingInputsT Q cE)
    (hin : ∀ r : RingInstance W,
      Nonempty (CalRIInputs W vL G₀ r.h r.k (Q.toRetained.toPackage.uprim r)))
    (IR : ∀ (r : RingInstance W) (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime],
      P.height = 1 → P ≠ Ideal.span {2} → Nonempty (RegPrimeInputs Q.toRetained r P))
    (IO : ∀ A, Nonempty (OuterInputs Q.toRetained.toPackage A)) : W8aEq35Inputs W :=
  w8aEq35Inputs_of_T Q central cE vL G₀ hvL hmov hin
    (hreg_of_regPrimeInputs Q.toRetained IR) (hout_of_outerInputs Q.toRetained IO)

/-- The package of the reduced inputs is the derived one. Kind: PROVED. -/
theorem w8aEq35Inputs_T7_ret (Q : RetainedPackageT W pr hN)
    (central : ∀ r, CentralComparisonRep Q.toRetained.toPackage r)
    (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL) (hmov : RIMovingInputsT Q cE)
    (hin : ∀ r : RingInstance W,
      Nonempty (CalRIInputs W vL G₀ r.h r.k (Q.toRetained.toPackage.uprim r)))
    (IR : ∀ (r : RingInstance W) (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime],
      P.height = 1 → P ≠ Ideal.span {2} → Nonempty (RegPrimeInputs Q.toRetained r P))
    (IO : ∀ A, Nonempty (OuterInputs Q.toRetained.toPackage A)) :
    (w8aEq35Inputs_T7 Q central cE vL G₀ hvL hmov hin IR IO).ret = Q.toRetained :=
  rfl

end ZInQ.Contrib.OneProof.Ms3Eq35
