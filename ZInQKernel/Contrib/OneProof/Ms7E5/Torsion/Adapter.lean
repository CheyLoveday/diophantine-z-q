import ZInQKernel.Contrib.OneProof.Ms7E5.Torsion.Mazur
import ZInQKernel.Contrib.OneProof.Ms6Final.Final

/-!
# Lane E5: Mazur's bound delivered to the tree's uniform torsion input

Manuscript `diophantine_zq.tex`, tex 4110–4111. The tree's `Ms3Calibration.TwistTorsionUniform
ℓ c` (the two-primary rational torsion of every nonzero twist of `E_ℓ` is finite of length at
most `c`) is an input of MS6 through the fields `c`, `hc` of
`Ms6Final.EmptyChain.PostLeavesMS6`, and of the ring-instance calibration through the torsion
bound `Ms3Eq35.TorsionBound G₀` of `ℬ = E^{(h)} × E^{(hk)}`.

* `twistTorsionUniform_of_mazur` (PROVED): `TwistTorsionUniform ℓ 4` from `MazurTorsionPrint`, at
  every `ℓ` with `E_ℓ` elliptic;
* `twistTorsionUniform_of_mazur_pos` (PROVED): the same at every `ℓ > 0` (the guard of MS6);
* `tB_ne_zero_of_mazur`, `torsionB_le_of_mazur` (PROVED): for `h ≠ 0`, `k ≠ 0`, the order
  `|ℬ(ℚ)[2^∞]| = |E^{(h)}(ℚ)[2^∞]| · |E^{(hk)}(ℚ)[2^∞]|` is nonzero with `v₂ ≤ 8`.

Kinds: PROVED (from one printed leaf, UNREAD).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.Torsion

open ZInQ.Manuscript.RC ZInQ.Contrib.OneProof.Ms3Calibration

/-- **The uniform torsion input from Mazur**: `TwistTorsionUniform ℓ 4` for every `ℓ` with `E_ℓ`
elliptic. Kind: PROVED. -/
theorem twistTorsionUniform_of_mazur (hM : MazurTorsionPrint) (ℓ : ℕ)
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] : TwistTorsionUniform ℓ 4 :=
  fun _ hd => twistTorsion_of_mazur hM ℓ hd

/-- **The uniform torsion input from Mazur at every `ℓ > 0`** (the nonzero twists of `E_ℓ` are
elliptic, `Wiring.ellA_of`). Kind: PROVED. -/
theorem twistTorsionUniform_of_mazur_pos (hM : MazurTorsionPrint) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    TwistTorsionUniform ℓ 4 := by
  intro d hd
  have : (Etw ℓ d).IsElliptic := ZInQ.Manuscript.RC.Wiring.ellA_of hℓ hd
  exact card_primaryComponent_two_le_of_mazur hM (Etw ℓ d)

/-- `|ℬ(ℚ)[2^∞]| ≠ 0` for `h ≠ 0`, `k ≠ 0`. Kind: PROVED (from Mazur). -/
theorem tB_ne_zero_of_mazur (hM : MazurTorsionPrint) (ℓ : ℕ)
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {h k : ℤ} (hh : h ≠ 0) (hk : k ≠ 0) :
    tB ℓ h k ≠ 0 :=
  ZInQ.Contrib.OneProof.Ms3Calibration.tB_ne_zero (twistTorsionUniform_of_mazur hM ℓ) hh
    (mul_ne_zero hh hk)

/-- `v₂ |ℬ(ℚ)[2^∞]| ≤ 8` for `h ≠ 0`, `k ≠ 0` (tex 4110–4111, with Mazur's uniform bound in
place of the local types at two). Kind: PROVED. -/
theorem torsionB_le_of_mazur (hM : MazurTorsionPrint) (ℓ : ℕ)
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {h k : ℤ} (hh : h ≠ 0) (hk : k ≠ 0) :
    ((padicValNat 2 (tB ℓ h k) : ℕ) : ℤ) ≤ 8 := by
  have := hgB_of_uniform (twistTorsionUniform_of_mazur hM ℓ) hh (mul_ne_zero hh hk)
  simpa using this

end ZInQ.Contrib.OneProof.Ms7E5.Torsion
