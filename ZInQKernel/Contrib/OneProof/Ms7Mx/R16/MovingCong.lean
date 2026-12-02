import ZInQKernel.Contrib.OneProof.Ms7Mx.RSV.Claims

/-!
# The moving inputs of the calibration with the congruence in place of tame inertia

Manuscript: the moving-character Proposition (tex 3500–3702), as used at tex 4066–4075. The
calibration at a retained package reads the moving primes only through the congruence
`r_s ≡ 1 (mod 2^{2s})` and the trace bound at `r_s`. The inputs `RIMovingInputsM` /
`RIMovingInputsTM` ask a tame-inertia bound and the degree one of the moving places, and use them
only to derive that congruence. Here the congruence is asked directly:

* `RIMovingInputsMC`, `RIMovingInputsTMC` (definitions): the moving inputs with `cong` in place of
  `tame` and `deg`;
* `calibrationAtPackage_of_inputsMC`, `cal_of_inputsMC` (PROVED): the calibration from them, by
  the proofs of `calibrationAtPackage_of_inputsM`, `cal_of_inputsM`;
* `RIMovingInputsTMC.toMovingMC` (PROVED): `h ≠ 0` from the presentation;
* `RIMovingInputsM.toC`, `RIMovingInputsTM.toC` (PROVED): the old inputs give the new ones, so this
  is a strict weakening.

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQKernel.OneProof.R16.MovingCong

open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained
open ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Contrib.OneProof.Ms7Mx.RSV
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.MsEq35 (CalibrationAtPackage)
open ZInQ.Contrib.OneProof.MsCalibration (MovingTraceBound)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}

/-- **The moving inputs of a retained package with the congruence** (tex 3686–3693, 4066–4075):
`r_s ≡ 1 (mod 2^{2s})`, the trace bound and `h ≠ 0`. Kind: definition (a proposition). -/
structure RIMovingInputsMC (Q : RetainedPackageM W pr) (cE : ℕ) : Prop where
  cong : ∀ (r : RingInstance W) (s : ℕ), 2 ^ (2 * s) ∣ (Q.D r).P.Ψ.r s - 1
  trace : ∀ (r : RingInstance W) (s : ℕ), MovingTraceBound ℓ ((Q.D r).P.Ψ.r s) cE
  hne : ∀ r : RingInstance W, r.h ≠ 0

/-- **The calibration model at the package from the inputs with the congruence** (tex 3987–4141,
4066–4075), by the proof of `calibrationAtPackage_of_inputsM`. Kind: PROVED. -/
theorem calibrationAtPackage_of_inputsMC (Q : RetainedPackageM W pr) {cE : ℕ}
    (hmov : RIMovingInputsMC Q cE) {vL G₀ : ℤ} (r : RingInstance W)
    (I : CalRIInputs W vL G₀ r.h r.k (Q.toPackage.uprim r)) :
    Nonempty (CalibrationAtPackage Q.toPackage vL G₀ r) := by
  obtain ⟨s, hsG, hs, hh⟩ := exists_stage (Q.D r).U (Q.D r).hU
    (RetainedInstanceData.hGM pr (Q.D r)) (Q.D r).P.Ψ.r_injective (hmov.hne r) (cE + 1)
  have hm := movingFieldsAt_of_bound ((Q.D r).P.Ψ.r_prime s) hh (hmov.cong r s) (by omega)
    (hmov.trace r s)
  exact ⟨{ model := I.toRIP _ _ _ _ hm
           stage := s
           stage_mem := hsG
           hrmov := rfl }⟩

/-- **The field `cal` of the (3.5) inputs from the inputs with the congruence** (tex 3987–4141,
4909–4972), by the proof of `cal_of_inputsM`. Kind: PROVED. -/
theorem cal_of_inputsMC (Q : RetainedPackageM W pr) (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL)
    (hmov : RIMovingInputsMC Q cE)
    (hin : ∀ r : RingInstance W, Nonempty (CalRIInputs W vL G₀ r.h r.k (Q.toPackage.uprim r))) :
    ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r, Nonempty (CalibrationAtPackage Q.toPackage vL G₀ r) :=
  ⟨vL, G₀, hvL, fun r => calibrationAtPackage_of_inputsMC Q hmov r (hin r).some⟩

/-- **The old inputs give the new ones** (the congruence from tame inertia and degree one, by
`two_pow_dvd_of_tame`). Kind: PROVED. -/
theorem RIMovingInputsM.toC {Q : RetainedPackageM W pr} {cE : ℕ} (hm : RIMovingInputsM Q cE) :
    RIMovingInputsMC Q cE where
  cong r s := two_pow_dvd_of_tame hm.tame (Q.D r).P.Ψ s (hm.deg r s)
  trace := hm.trace
  hne := hm.hne

variable {hN : newformLevel (Ecurve ℓ) ≠ 0}

/-- **The moving-prime inputs of the calibration with the congruence, without `h ≠ 0`**
(tex 3686–3693, 4066–4075), for a derived package. Kind: definition (a proposition). -/
structure RIMovingInputsTMC (Q : RetainedPackageTM W pr hN) (cE : ℕ) : Prop where
  cong : ∀ (r : RingInstance W) (s : ℕ), 2 ^ (2 * s) ∣ (Q.D r).P.Ψ.r s - 1
  trace : ∀ (r : RingInstance W) (s : ℕ), MovingTraceBound ℓ ((Q.D r).P.Ψ.r s) cE

/-- **`h ≠ 0` is PROVED** from the presentation, as `RIMovingInputsTM.toMovingM`.
Kind: PROVED. -/
theorem RIMovingInputsTMC.toMovingMC {Q : RetainedPackageTM W pr hN} {cE : ℕ}
    (hm : RIMovingInputsTMC Q cE) : RIMovingInputsMC Q.toRetainedM cE where
  cong := hm.cong
  trace := hm.trace
  hne r := h_ne_zero_of_presentation (Q.D r).P

/-- **The old derived-package inputs give the new ones.** Kind: PROVED. -/
theorem RIMovingInputsTM.toC {Q : RetainedPackageTM W pr hN} {cE : ℕ}
    (hm : RIMovingInputsTM Q cE) : RIMovingInputsTMC Q cE where
  cong r s := two_pow_dvd_of_tame hm.tame (Q.D r).P.Ψ s (hm.deg r s)
  trace := hm.trace

/-- **Agreement**: on the old inputs, the new route yields the same calibration statement as the
old one (both conclude `cal`). Kind: PROVED. -/
theorem cal_of_inputsMC_of_old (Q : RetainedPackageTM W pr hN) (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL)
    (hm : RIMovingInputsTM Q cE)
    (hin : ∀ r : RingInstance W,
      Nonempty (CalRIInputs W vL G₀ r.h r.k (Q.toRetainedM.toPackage.uprim r))) :
    ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r, Nonempty (CalibrationAtPackage Q.toRetainedM.toPackage vL G₀ r) :=
  cal_of_inputsMC Q.toRetainedM cE vL G₀ hvL (RIMovingInputsTM.toC hm).toMovingMC hin

end ZInQKernel.OneProof.R16.MovingCong
