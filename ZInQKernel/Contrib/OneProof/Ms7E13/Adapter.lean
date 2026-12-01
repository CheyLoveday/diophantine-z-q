import ZInQKernel.Contrib.OneProof.Ms7E13.Descent.Twist
import ZInQKernel.Contrib.OneProof.Ms7E5.Cal.Adapter

/-!
# Lane E13: the elementary torsion bound delivered to MS6 and to the ring-instance inputs

Manuscript `diophantine_zq.tex`, tex 4110–4111. The tree's `Ms3Calibration.TwistTorsionUniform
ℓ c` (the two-primary rational torsion of every nonzero twist of `E_ℓ` is finite of length at
most `c`) feeds MS6 through the fields `c`, `hc` of `Ms6Final.EmptyChain.PostLeavesMS6`, and the
ring-instance calibration through `|ℬ(ℚ)[2^∞]|`, `ℬ = E^{(h)} × E^{(hk)}`.

Lane E5 supplied `c := 4` and `hc` from `MazurTorsionPrint` (`Ms7E5.Cal.hc_of_mazur`). Here the
same fields are PROVED by two-descent, with no printed input:

* `twistTorsionUniform_three` (PROVED): `TwistTorsionUniform ℓ 3` at every `ℓ > 0`;
* `twistTorsionUniform_mono` (PROVED): the input is monotone in `c`;
* `hc_elem` (PROVED): `TwistTorsionUniform ℓ 4` at every `ℓ > 0`, the exact statement of
  `Ms7E5.Cal.hc_of_mazur` without its hypothesis; `hc_elem_eq` records that the two agree;
* `tB_ne_zero_elem`, `torsionB_le_elem` (PROVED): for `h ≠ 0`, `k ≠ 0`, `|ℬ(ℚ)[2^∞]| ≠ 0` and
  `v₂ |ℬ(ℚ)[2^∞]| ≤ 8` (the constant `G₀ = 8` of E5);
* `CalRIInputsG.toCalRIElem`, `hin_of_inputsG_elem`, `hin_of_genuine_elem` (PROVED): E5's
  ring-instance adapters with the Mazur hypothesis removed (same conclusions, `G₀ = 8`).

Kinds: PROVED adapters. No printed input.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E13

open ZInQ.Manuscript.RC ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.OneProof.Ms7E5

/-- **The uniform torsion input with constant three, by two-descent.** Kind: PROVED. -/
theorem twistTorsionUniform_three {ℓ : ℕ} (hℓ : 0 < ℓ) : TwistTorsionUniform ℓ 3 :=
  fun _ hd => Descent.twistTorsion_elem hℓ.ne' hd

/-- **Monotonicity of the uniform torsion input in its constant.** Kind: PROVED. -/
theorem twistTorsionUniform_mono {ℓ c c' : ℕ} (hcc : c ≤ c') (H : TwistTorsionUniform ℓ c) :
    TwistTorsionUniform ℓ c' :=
  fun d hd => ⟨(H d hd).1, (H d hd).2.trans hcc⟩

/-- **The fields `c`, `hc` of `PostLeavesMS6`, by two-descent**: `c = 4` at every `ℓ > 0`, the
statement of `Ms7E5.Cal.hc_of_mazur` with no Mazur hypothesis. Kind: PROVED. -/
theorem hc_elem {ℓ : ℕ} (hℓ : 0 < ℓ) : TwistTorsionUniform ℓ 4 :=
  twistTorsionUniform_mono (by norm_num) (twistTorsionUniform_three hℓ)

/-- E5's `hc_of_mazur` and `hc_elem` are the same proof of the same statement (proof
irrelevance): the replacement is exact. Kind: PROVED. -/
theorem hc_elem_eq (hM : Torsion.MazurTorsionPrint) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Cal.hc_of_mazur hM hℓ = hc_elem hℓ :=
  rfl

/-- `|ℬ(ℚ)[2^∞]| ≠ 0` for `h ≠ 0`, `k ≠ 0`. Kind: PROVED. -/
theorem tB_ne_zero_elem {ℓ : ℕ} (hℓ : 0 < ℓ) {h k : ℤ} (hh : h ≠ 0) (hk : k ≠ 0) :
    tB ℓ h k ≠ 0 :=
  ZInQ.Contrib.OneProof.Ms3Calibration.tB_ne_zero (hc_elem hℓ) hh (mul_ne_zero hh hk)

/-- `v₂ |ℬ(ℚ)[2^∞]| ≤ 8` for `h ≠ 0`, `k ≠ 0`. Kind: PROVED. -/
theorem torsionB_le_elem {ℓ : ℕ} (hℓ : 0 < ℓ) {h k : ℤ} (hh : h ≠ 0) (hk : k ≠ 0) :
    ((padicValNat 2 (tB ℓ h k) : ℕ) : ℤ) ≤ 8 := by
  have := hgB_of_uniform (hc_elem hℓ) hh (mul_ne_zero hh hk)
  simpa using this

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

/-- **The tree's ring-instance calibration inputs from the genuine ones**, with `G₀ = 8`, without
Mazur's theorem: E5's `CalRIInputsG.toCalRI` with `tB ≠ 0` and `v₂ tB ≤ 8` by two-descent.
Kind: PROVED (definition). -/
def CalRIInputsG.toCalRIElem {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ}
    {hh : h ≠ 0} {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda}
    (I : RingInstance.CalRIInputsG W hℓ vL h k hh u)
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint) (hk : k ≠ 0) :
    ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL 8 h k u where
  N := RingInstance.numbersOf hℓ h k hh I.shaA I.V
  fin := ⟨I.shaA_ne, RingInstance.tAOf_ne_zero hMW hℓ h k hh, tB_ne_zero_elem hℓ hh hk⟩
  comp := I.comp
  idx := I.idx
  per := I.per
  milne := I.milne
  tors := torsionB_le_elem hℓ hh hk
  coord := I.coord

/-- **E5's `hin_of_inputsG` without Mazur's theorem.** Kind: PROVED. -/
theorem hin_of_inputsG_elem {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} (hℓ : 0 < ℓ) {vL : ℤ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (uOf : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W →
      FractionRing ZInQ.Manuscript.RC.Uniform.Lambda)
    (hin : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, ∀ hne : r.h ≠ 0,
      Nonempty (RingInstance.CalRIInputsG W hℓ vL r.h r.k hne (uOf r)))
    (hin0 : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, r.h = 0 →
      Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL 8 r.h r.k (uOf r))) :
    ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W,
      Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL 8 r.h r.k (uOf r)) := fun r => by
  by_cases hne : r.h = 0
  · exact hin0 r hne
  · exact ⟨CalRIInputsG.toCalRIElem (hin r hne).some hMW (ne_of_lt r.rough.1)⟩

/-- **E5's `Cal.hin_of_genuine` without Mazur's theorem**: the field `hin` of the (3.5) inputs
(`G₀ = 8`) from `RingInstance.CalRIInputsM` at `h ≠ 0` and the tree's inputs at `h = 0`.
Kind: PROVED. -/
theorem hin_of_genuine_elem {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} (hℓ : 0 < ℓ) {vL : ℤ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (uOf : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W →
      FractionRing ZInQ.Manuscript.RC.Uniform.Lambda)
    (hin : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, ∀ hne : r.h ≠ 0,
      Nonempty (RingInstance.CalRIInputsM W hℓ vL r.h r.k hne (uOf r)))
    (hin0 : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, r.h = 0 →
      Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL 8 r.h r.k (uOf r))) :
    ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W,
      Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL 8 r.h r.k (uOf r)) :=
  hin_of_inputsG_elem hℓ hMW uOf (fun r hne => ⟨(hin r hne).some.toG⟩) hin0

end ZInQ.Contrib.OneProof.Ms7E13
