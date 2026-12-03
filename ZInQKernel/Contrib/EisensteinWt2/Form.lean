import ZInQKernel.Contrib.EisensteinWt2.Transform
import ZInQKernel.Contrib.EisensteinWt2.Holomorphic
import ZInQKernel.Contrib.EisensteinWt2.QExpansion

/-!
# The functions `wpTorsion N v` are modular forms of weight two for `Γ(N)`

For `N ≠ 0` and `v ∈ ℤ²` not in `Nℤ²`, the function `τ ↦ ℘(ℤτ + ℤ; (aτ + b)/N)` is a holomorphic
modular form of weight two for `Γ(N)`. It transforms under `SL₂(ℤ)` by `v ↦ vγ`, so at every cusp
it is again a function of the same kind, bounded at `i∞` by its `q`-expansion.

## Main definitions and results

* `wpTorsionMF`: `wpTorsion N v` as an element of `ModularForm Γ(N) 2`.
* `wpTorsionMF_slash`: `wpTorsionMF v ∣[2] γ = wpTorsion N (vγ)` for `γ ∈ SL₂(ℤ)`.
* `hasSum_wpTorsionMF_qExpansion`: its expansion in `q_N = exp(2πiτ/N)`.
-/

noncomputable section

open UpperHalfPlane Matrix ModularForm CongruenceSubgroup
open scoped MatrixGroups

namespace ZInQ.Contrib.EisensteinWt2

/-- `wpTorsion N v` as a modular form of weight two for `Γ(N)`, for `v ∉ Nℤ²`. -/
def wpTorsionMF {N : ℕ} [NeZero N] (v : Fin 2 → ℤ)
    (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1)) : ModularForm (Gamma N) 2 where
  toSlashInvariantForm := wpTorsionSIF N v
  holo' := mdifferentiable_wpTorsion (NeZero.ne N) v hv
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have h := wpTorsion_slash N v γ
    simp only [SlashInvariantForm.toFun_eq_coe]
    change IsBoundedAtImInfty (wpTorsion N v ∣[(2 : ℤ)] γ)
    rw [h]
    exact isBoundedAtImInfty_wpTorsion (NeZero.ne N) _ (not_dvd_vecMul hv γ)

@[simp] theorem wpTorsionMF_apply {N : ℕ} [NeZero N] (v : Fin 2 → ℤ)
    (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1)) (τ : ℍ) : wpTorsionMF v hv τ = wpTorsion N v τ :=
  rfl

/-- The transformation law at the level of modular forms. -/
theorem wpTorsionMF_slash {N : ℕ} [NeZero N] (v : Fin 2 → ℤ)
    (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1)) (γ : SL(2, ℤ)) :
    (wpTorsionMF v hv : ℍ → ℂ) ∣[(2 : ℤ)] γ =
      wpTorsionMF (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) (not_dvd_vecMul hv γ) :=
  wpTorsion_slash N v γ

/-- The expansion of `wpTorsionMF v` in powers of `q_N = exp(2πiτ/N)`. -/
theorem hasSum_wpTorsionMF_qExpansion {N : ℕ} [NeZero N] (v : Fin 2 → ℤ)
    (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1)) (τ : ℍ) :
    HasSum (fun r : ℕ => (if r = 0 then wpConst N v else wpCoeff N v r) *
      Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r) (wpTorsionMF v hv τ) :=
  hasSum_wpTorsion_qExpansion (NeZero.ne N) v hv τ

end ZInQ.Contrib.EisensteinWt2
