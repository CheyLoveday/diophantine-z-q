import ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateKummer
import ZInQKernel.Contrib.OneProof.RC.TateWiring.Discharge
import ZInQKernel.Contrib.OneProof.Ms2Calibration.MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.BasePres

/-!
# The `serre` cut: the 2-adic open image of the SL₂ part at the curves `E_ℓ`

The manuscript uses Serre's non-CM open-image theorem only for the Tate representation of the curve
`E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` with `ℓ` positive, squarefree and `ℓ ≡ 11 (mod 12)` (tex 1761–1767),
in the form `Γ_d ⊂ ρ_T(G_{ℚ(μ_{2^∞})})` for a fixed `d ≥ 2` (tex 3597–3605; the GL₂ form at
tex 2882–2884 is used for the same curve). The only consumption of the printed row in the Lean
development is `TateWiring.serre_Γ_le_range` at these curves, through
`GlueSweep.Tate.tateImageEcurveS` and `Ms2Calibration.cEE`, which read the exponent `d` of the
image.

* `SerreSL2At` (definition): the narrowed binder, exactly that conclusion at the curves `E_ℓ` with
  `Adm ℓ`;
* `serreSL2At_of_serreThm3` (PROVED): the narrowed binder from the printed row;
* `tateImageEcurveS'`, `cEE'` (definitions) and their fits (PROVED, `rfl`): the Tate image datum
  and the moving constant from the narrowed binder, definitionally those of the printed row;
* `JointGT'` (data), `JointGT'.P`, `JointGT'.hsq`, and the conversions with `JointGT`: the joint
  witness at `cEE'`.

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3b

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.TateWiring (quadField)
open ZInQ.Manuscript.RC.PrintsArith (Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)
open ZInQ.Contrib.OneProof.Ms2Calibration (GenuineFamilyMovingCharacterT)

/-- The curve `E_ℓ` is elliptic for admissible `ℓ`. PROVED. -/
theorem ecurve_isElliptic_of_adm {ℓ : ℕ} (hadm : Adm ℓ) : (Ecurve ℓ).IsElliptic :=
  Nonvanishing.curve_nat_isElliptic hadm.1

/-- **The narrowed binder**: for every admissible `ℓ` with `E_ℓ` non-CM, the image of the
determinant-one part of the 2-adic Tate representation of `E_ℓ` contains `Γ_d` for some `d ≥ 2`.
Definition. -/
def SerreSL2At : Prop :=
  ∀ (ℓ : ℕ) (hadm : Adm ℓ),
    @PrintsArith.HasNoCM (Ecurve ℓ) (ecurve_isElliptic_of_adm hadm) →
      ∀ hconv : TateWiring.DetTateTwoCyclotomicConverse (Ecurve ℓ),
        ∃ d, 2 ≤ d ∧
          Moving.Γ d ≤ (@TateWiring.rhoSL (Ecurve ℓ) (ecurve_isElliptic_of_adm hadm) hconv).range

/-- **The narrowed binder from the printed row.** PROVED. -/
theorem serreSL2At_of_serreThm3 (hS : PrintsArith.SerreThm3) : SerreSL2At :=
  fun ℓ hadm hE hconv =>
    @TateWiring.serre_Γ_le_range (Ecurve ℓ) (ecurve_isElliptic_of_adm hadm) hS hE hconv

section Datum

/-- The open-image statement used for the datum at `E_ℓ`. PROVED. -/
theorem serreAt (hN : SerreSL2At) (hcm : PrintsArith.CMjInteger) {ℓ : ℕ} (hadm : Adm ℓ) :
    ∃ d, 2 ≤ d ∧ Moving.Γ d ≤ (@TateWiring.rhoSL (Ecurve ℓ) (ecurve_isElliptic_of_adm hadm)
      (TateWiring.DetTateTwoEqCyclotomic.converse
        (@TateWiring.detTateTwoEqCyclotomic_holds (Ecurve ℓ) (ecurve_isElliptic_of_adm hadm)))).range :=
  hN ℓ hadm (GlueSweep.Tate.ecurve_hasNoCM_of hcm hadm.1) _

/-- **The Tate image datum at `E_ℓ` from the narrowed binder.** Definition. -/
def tateImageEcurveS' (hN : SerreSL2At) (hcm : PrintsArith.CMjInteger) {ℓ : ℕ} (hadm : Adm ℓ) :
    Moving.TateImage where
  G := ↥TateWiring.GalQmu2
  grp := TateWiring.GalQmu2.toGroup
  ρ := @TateWiring.rhoSL (Ecurve ℓ) (ecurve_isElliptic_of_adm hadm)
    (TateWiring.DetTateTwoEqCyclotomic.converse
      (@TateWiring.detTateTwoEqCyclotomic_holds (Ecurve ℓ) (ecurve_isElliptic_of_adm hadm)))
  d := Classical.choose (serreAt hN hcm hadm)
  two_le_d := (Classical.choose_spec (serreAt hN hcm hadm)).1
  serre := (Classical.choose_spec (serreAt hN hcm hadm)).2

/-- **The moving constant `c_E` from the narrowed binder.** Definition. -/
def cEE' (hN : SerreSL2At) (hcm : PrintsArith.CMjInteger) {ℓ : ℕ} (hadm : Adm ℓ) : ℕ :=
  Moving.cE (tateImageEcurveS' hN hcm hadm).d

/-- **Fit**: from the printed row, the datum is definitionally the original one. PROVED. -/
theorem tateImageEcurveS'_of_serreThm3 (hS : PrintsArith.SerreThm3)
    (hcm : PrintsArith.CMjInteger) {ℓ : ℕ} (hadm : Adm ℓ) :
    tateImageEcurveS' (serreSL2At_of_serreThm3 hS) hcm hadm =
      GlueSweep.Tate.tateImageEcurveS hS hcm hadm.1 :=
  rfl

/-- **Fit** for the moving constant. PROVED. -/
theorem cEE'_of_serreThm3 (hS : PrintsArith.SerreThm3) (hcm : PrintsArith.CMjInteger) {ℓ : ℕ}
    (hadm : Adm ℓ) :
    cEE' (serreSL2At_of_serreThm3 hS) hcm hadm = Ms2Calibration.cEE hS hcm hadm.1 :=
  rfl

end Datum

section Joint

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The joint witness at `c_E = cEE'`** (the narrowed form of the base presentation's joint
witness). Definition (data). -/
structure JointGT' {W : Wiring.WData ℓ} (r : Wiring.Eq35Leaf.RingInstance W) (Q : Finset ℕ)
    (hN : SerreSL2At) (hcm : PrintsArith.CMjInteger) (hadm : Adm ℓ) where
  /-- the square root of `k` -/
  s : Qbar
  hs : s ^ 2 = algebraMap ℚ Qbar r.k
  /-- the moving character carrying the trace bounds at `c_E = cEE'` -/
  G : GenuineFamilyMovingCharacterT (quadField s) ℓ Q (cEE' hN hcm hadm)
  /-- its inputs use the square root `s` -/
  hsqrt : ∀ i, (G.I i).sqrtD = s
  /-- the exact moving supports -/
  hex : ∀ i, G.C.Sr (G.r i) = Wiring.placesOf (quadField s) (G.r i)

namespace JointGT'

variable {W : Wiring.WData ℓ} {r : Wiring.Eq35Leaf.RingInstance W} {Q : Finset ℕ}
  {hN : SerreSL2At} {hcm : PrintsArith.CMjInteger} {hadm : Adm ℓ}

/-- The presentation of the joint witness. Definition. -/
def P (J : JointGT' r Q hN hcm hadm)
    (h3ℓ : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ)) :
    ZInQ.Manuscript.MsEq35.RIPresentation ℓ r.h r.k :=
  ZInQKernel.OneProof.R16.BasePres.presOfGT r J.hs J.G J.hex hadm.1 h3ℓ

omit [(Ecurve ℓ).IsElliptic] in
/-- The hypothesis `hsq` of the moving trace bound, from the joint witness. PROVED. -/
theorem hsq (J : JointGT' r Q hN hcm hadm) (i : ℕ) :
    (J.G.I i).sqrtD ^ 2 = algebraMap ℚ Qbar r.k := by
  rw [J.hsqrt i, J.hs]

/-- From the printed row, a narrowed joint witness is a joint witness. Definition. -/
def toJointGT {hS : PrintsArith.SerreThm3}
    (J : JointGT' r Q (serreSL2At_of_serreThm3 hS) hcm hadm) :
    ZInQKernel.OneProof.R16.BasePres.JointGT r Q hS hcm hadm.1 :=
  ⟨J.s, J.hs, J.G, J.hsqrt, J.hex⟩

/-- A joint witness is a narrowed joint witness for the printed row. Definition. -/
def ofJointGT {hS : PrintsArith.SerreThm3}
    (J : ZInQKernel.OneProof.R16.BasePres.JointGT r Q hS hcm hadm.1) :
    JointGT' r Q (serreSL2At_of_serreThm3 hS) hcm hadm :=
  ⟨J.s, J.hs, J.G, J.hsqrt, J.hex⟩

end JointGT'

end Joint

end ZInQ.Contrib.OneProof.Ms7Mx.G3b
