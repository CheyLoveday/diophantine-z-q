import ZInQKernel.Contrib.OneProof.Ms7E6.RegUnit.Leaf
import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.Milne
import ZInQKernel.Contrib.OneProof.Ms7E13.Adapter
import ZInQKernel.Contrib.OneProof.Ms7Final.Sweep.A.NoZeroInstance

/-!
# The reduced (3.5) inputs of the final edition

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4909–5200), the ring-instance calibration (4.6)
(tex 4022–4141).

`Eq35InputsMS7` is the unit-split edition of the reduced (3.5) inputs (`Ms7E6.Eq35InputsE6U`:
the regularity identification up to units of `Λ_𝔭`) with its calibration field `hin` replaced by
the inputs on the genuine invariants (`Ms7E5.RingInstance.CalRIInputsGM`, at every instance with
`h ≠ 0`; no ring instance has `h = 0`, `SweepA.ringInstance_h_ne_zero`, so nothing is asked there),
from which `hin` is PROVED with `G₀ = 8` by
`Ms7E13.hin_of_inputsG_elem` (the elementary 2-descent bound on the torsion of the twists, and
Mordell–Weil over number fields; no torsion classification is used).

* `Eq35InputsMS7` (definition, data);
* `Eq35InputsMS7.toE6U` (definition), **`Eq35InputsMS7.toLeaf`**, **`Eq35InputsMS7.toTarget`**
  (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Final

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms3Interface (OuterPinnedLarge)
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Manuscript.MsEq35

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs of the final edition** (definition, data): the fields of
`Eq35InputsE6U` with `G₀ = 8` and the calibration at the ring instances on the genuine invariants
(`hinGM`; every ring instance has `h ≠ 0`, `SweepA.ringInstance_h_ne_zero`). -/
structure Eq35InputsMS7 (hℓ : 0 < ℓ) : Type 1 where
  /-- the base (Lemma 8.8 on the claim-free core, the stage prints) -/
  base : E6Base W pr hN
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
  /-- the outer pins -/
  houtL : ∀ A, OuterPinnedLarge base.Q.toRetained.toPackage A

/-- **The unit-split inputs from the final edition's inputs** (definition): `hin` with `G₀ = 8`
from `Ms7E13.hin_of_inputsG_elem`. -/
def Eq35InputsMS7.toE6U {hℓ : 0 < ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS7 W pr hN hℓ) : Eq35InputsE6U W pr hN where
  base := I.base
  cE := I.cE
  vL := I.vL
  G₀ := 8
  hvL := I.hvL
  hmov := I.hmov
  hin := Ms7E13.hin_of_inputsG_elem hℓ hMW
    (fun r => I.base.Q.toRetained.toPackage.uprim r) (fun r hne => ⟨(I.hinGM r hne).some.toG⟩)
    (SweepA.ringInstance_h_zero_branch _)
  IRU := I.IRU
  houtL := I.houtL

/-- **The stagewise leaf from the final edition's inputs** (PROVED). -/
theorem Eq35InputsMS7.toLeaf {hℓ : 0 < ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS7 W pr hN hℓ) : Eq35LeafS3U ℓ W :=
  (I.toE6U hMW).toLeaf

/-- **(3.5) from the final edition's inputs** (PROVED). -/
theorem Eq35InputsMS7.toTarget {hℓ : 0 < ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS7 W pr hN hℓ) : Eq35Target W :=
  (I.toLeaf hMW).toTarget

end Inputs

end ZInQ.Contrib.OneProof.Ms7Final
