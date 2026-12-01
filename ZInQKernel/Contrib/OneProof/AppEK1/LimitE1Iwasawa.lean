import ZInQKernel.Contrib.OneProof.AppEK1.LimitE1
import ZInQKernel.Contrib.OneProof.AppEK1.LambdaIwasawa

/-!
# (E.1) at the limit with the Euler element in `Λ`, unconditionally

`LambdaGammaIso` (bijectivity of `lamCGR : Λ = ℤ₂[[t]] → ℤ₂[[Γ]]`, `t ↦ [γ₀] - 1`) holds
(`lambdaGammaIso`, from `lamCGR_bijective`). Hence `k1_e1_limit_lambda` holds without hypothesis:
there is a unique `E_x ∈ Λ` mapping to the Euler product `∏_{q ∣ F, q ∤ h(x)} E_q(χ_x) ∈ ℤ₂[[Γ]]`,
and `eval_x(Z'_F) = E_x · y_{2^∞}` in the `Λ`-module `PrimLimH1` (`k1_e1_limit_lambda_uncond`).
The Euler element itself is `eulerLambda = lamCGREquiv.symm eulerCGR` (`k1_e1_limit_eulerLambda`).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.Uniform (Lambda)

attribute [local instance] levTop continuousSMul_lev

/-- **`LambdaGammaIso` holds**: `Λ = ℤ₂[[t]] ≅ ℤ₂[[Γ]]`, `t ↦ [γ₀] - 1`. -/
theorem lambdaGammaIso : LambdaGammaIso := lamCGR_bijective

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2) (P : KatoRetainedPrint E N) {e : ℕ}

variable (E) in
/-- The Euler element `E_x ∈ Λ`, the preimage of `∏_{q ∣ F, q ∤ h(x)} E_q(χ_x) ∈ ℤ₂[[Γ]]`. -/
def eulerLambda : Lambda := lamCGREquiv.symm (eulerCGR E fam hN x)

theorem lamCGR_eulerLambda : lamCGR (eulerLambda E fam hN x) = eulerCGR E fam hN x :=
  lamCGREquiv.apply_symm_apply (eulerCGR E fam hN x)

/-- **(E.1) at the limit in `Λ`**: `eval_x(Z'_F) = E_x · y_{2^∞}` with `E_x = eulerLambda`. -/
theorem k1_e1_limit_eulerLambda (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    evalLimLambda fam hN x (ZF' E fam hN P he hv) =
      eulerLambda E fam hN x • yInf E fam hN x P he hv := by
  change evalLim fam hN x _ = lamCGR (eulerLambda E fam hN x) • _
  rw [lamCGR_eulerLambda, k1_e1_limit]

/-- **`k1_e1_limit_lambda` without hypothesis**: a unique `E_x ∈ Λ` maps to the Euler product and
satisfies `eval_x(Z'_F) = E_x · y_{2^∞}`. -/
theorem k1_e1_limit_lambda_uncond (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    ∃! Ex : Lambda, lamCGR Ex = eulerCGR E fam hN x ∧
      evalLimLambda fam hN x (ZF' E fam hN P he hv) = Ex • yInf E fam hN x P he hv :=
  k1_e1_limit_lambda fam hN x P lambdaGammaIso he hv

end ZInQ.Manuscript.AppEK1
