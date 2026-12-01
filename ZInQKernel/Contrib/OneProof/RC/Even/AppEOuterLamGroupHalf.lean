import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamHalf
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamGroup

/-!
# Theorem 5.3, Lane RC11-even: the base-change agreement at `A = lamHalf`

The receivers' instance of `lamGroupToAtPrime_comp_eq`, with `ψ` the algebra map
`A_𝔭 → Frac A` (PROVED).
-/

namespace ZInQ.Manuscript.RC.Even.Outer

open PowerSeries ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] Nat.fact_prime_two

/-- **The outer and inner base changes of `Λ[G]` agree in `Frac lamHalf`** (PROVED):
`(A_𝔭 → Frac A) ∘ lamGroupToAtPrime x 𝔭 = κ ∘ χ_x ∘ lamGroupToOuter` at `A = lamHalf`. -/
theorem lamGroupToAtPrime_comp_eq_lamHalf {nb : ℕ} (x : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf)
    [𝔭.IsPrime] :
    (algebraMap (Localization.AtPrime 𝔭) (FractionRing lamHalf)).comp
        (lamGroupToAtPrime lamHalf coeLam_mem_lamHalf x 𝔭) =
      (baseChangeHom lamHalf coeLam_mem_lamHalf x).comp (lamGroupToOuter nb) :=
  lamGroupToAtPrime_comp_eq lamHalf coeLam_mem_lamHalf x 𝔭 _
    fun a => (IsScalarTower.algebraMap_apply lamHalf (Localization.AtPrime 𝔭)
      (FractionRing lamHalf) a).symm

end ZInQ.Manuscript.RC.Even.Outer
