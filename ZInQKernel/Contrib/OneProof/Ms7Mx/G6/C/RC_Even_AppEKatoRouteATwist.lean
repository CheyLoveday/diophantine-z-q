import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteATwist
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEKatoRouteA

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteATwist` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
open scoped TensorProduct
namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  ZInQ.Contrib.CloudB3RC53
section Uniform

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
open Classical in
/-- **The uniform rational factors** (a definition from `K.Pd` and `L` only, so fixed before `h`):
`r_σ` with `Ω_per(σ) = r_σ · Ω^σ · (1 or i)` when such an `r_σ ∈ ℚ^×` exists, `1` otherwise. -/
def EllKatoUniformNC.routeRat (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (σ : Bool) : ℚ :=
  if hσ : ∃ r : ℚ, r ≠ 0 ∧ K.Pd.Ωper σ =
      (r : ℂ) * (((if σ then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if σ then 1 else Complex.I) then
    Classical.choose hσ
  else 1

/-- `routeRat` is a witness whenever one exists (PROVED). -/
theorem EllKatoUniformNC.routeRat_spec (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (σ : Bool)
    (hσ : ∃ r : ℚ, r ≠ 0 ∧ K.Pd.Ωper σ =
      (r : ℂ) * (((if σ then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if σ then 1 else Complex.I)) :
    K.routeRat σ ≠ 0 ∧ K.Pd.Ωper σ =
      (K.routeRat σ : ℂ) * (((if σ then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if σ then 1 else Complex.I) := by
  classical
  unfold EllKatoUniformNC.routeRat
  rw [dite_eq_left hσ]
  exact Classical.choose_spec hσ

end Uniform

end ZInQ.Manuscript.RC.Even.ExpStar
