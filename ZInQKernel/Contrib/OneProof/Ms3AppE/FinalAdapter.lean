import ZInQKernel.Contrib.OneProof.Ms3AppE.Assembly
import ZInQKernel.Contrib.OneProof.Ms2Final.Final

/-!
# Adapter to the final theorem: the field `appE` from the reduced App. E inputs

The final theorem `restrictedConverseGenuine_of_leavesMS2` reads, at every admissible `ℓ`, one
`AppEGenuineInputs (Ecurve ℓ) (N₀ ℓ) _ (C₀ ℓ)` (the field `appE` of `RCLeavesMS2`). `appEOfT3`
produces it from `AppET3Inputs` at the same curve, level and normalization. The curve hypothesis
`0 < Δ` used for `realTors` is PROVED for `Ecurve ℓ = y² = x³ + 2ℓx² − 3ℓ²x`
(`ecurve_delta_pos`: `Δ = 2304 ℓ⁶`). `rcLeavesWithT3` replaces the field in a given record.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.Ms2Final ZInQ.Manuscript.Ms2AppE
  ZInQ.Manuscript.RC.EvenUpperText

/-- **`Δ(Ecurve ℓ) = 2304 ℓ⁶ > 0`** for `ℓ > 0`; equivalently its `2`-torsion is rational
(`x(x − ℓ)(x + 3ℓ)`). PROVED. -/
theorem ecurve_delta_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < (Ecurve ℓ).Δ := by
  have h : (Ecurve ℓ).Δ = 2304 * (ℓ : ℚ) ^ 6 := by
    simp [ZInQ.Manuscript.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [h]
  have : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  positivity

/-- **The field `appE` of `RCLeavesMS2` from the reduced App. E inputs.** -/
def appEOfT3 (P : Prints) (C₀ : (ℓ : ℕ) → ZInQ.Manuscript.RC.Even.CentralNormalization (Ecurve ℓ))
    (I : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppET3Inputs (Ecurve ℓ) (pre2_isElliptic hadm) (N₀ ℓ) (ms2_level P ℓ hadm) (C₀ ℓ)) :
    ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm) (N₀ ℓ) (ms2_level P ℓ hadm) (C₀ ℓ) :=
  fun ℓ hadm => @AppET3Inputs.toGenuine _ (pre2_isElliptic hadm) _ _ _ (I ℓ hadm)
    (ecurve_delta_pos hadm.1)

/-- A record of the final theorem's leaves with `appE` supplied by `appEOfT3`. -/
def rcLeavesWithT3 {P hWN hW hR shim car fal D₀ C₀ T Θ}
    (L : RCLeavesMS2 P hWN hW hR shim car fal D₀ C₀ T Θ)
    (I : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppET3Inputs (Ecurve ℓ) (pre2_isElliptic hadm) (N₀ ℓ) (ms2_level P ℓ hadm) (C₀ ℓ)) :
    RCLeavesMS2 P hWN hW hR shim car fal D₀ C₀ T Θ :=
  { L with appE := appEOfT3 P C₀ I }

theorem rcLeavesWithT3_appE {P hWN hW hR shim car fal D₀ C₀ T Θ}
    (L : RCLeavesMS2 P hWN hW hR shim car fal D₀ C₀ T Θ)
    (I : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppET3Inputs (Ecurve ℓ) (pre2_isElliptic hadm) (N₀ ℓ) (ms2_level P ℓ hadm) (C₀ ℓ)) :
    (rcLeavesWithT3 L I).appE = appEOfT3 P C₀ I :=
  rfl

end ZInQ.Contrib.OneProof.Ms3AppE
