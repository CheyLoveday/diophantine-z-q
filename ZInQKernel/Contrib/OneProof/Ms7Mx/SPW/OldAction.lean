import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.Models

/-!
# The Galois action on the dual coefficient module at an old place

Manuscript `diophantine_zq.tex`, tex 3729–3735, 3756–3779. On `M(α^{-1}) = A ⊗ E[2^s]`, an
element `g` acts by `α^{-1}(g) ⊗ ρ_E(g)`; when `g` fixes `E[2^s]` (inertia at a place of good
reduction), it acts by the scalar `α^{-1}(g)`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageEquiv)
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.OneProof.Ms7Mx.SPF

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- **An element fixing the torsion acts by the scalar `α^{-1}(g)`** on the dual coefficient module.
PROVED. -/
theorem famMD_smul_of_fix (s s' : ℕ) (g : GKS C.K (N.S₀ s))
    (hT : ∀ Q : TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s' : ℕ) : ℤ), g • Q = Q)
    (m : Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaD N s s')) :
    g • m = ((stageEquiv s').symm (alphaD N s s' g : HeegnerAlgebra.Acoef s')) • m := by
  rw [CoefMod.smul_def, CoefMod.act_apply]
  have h1 : (Duality.baseChangeAct (HeegnerAlgebra.Acoef s')
      (TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s' : ℕ) : ℤ))) g = 1 := by
    unfold Duality.baseChangeAct
    have h2 : ((addMonoidEndRingEquivInt _).toMonoidHom.comp
        (DistribMulAction.toAddMonoidEnd (GKS C.K (N.S₀ s))
          (TorsS C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s' : ℕ) : ℤ)))) g = 1 := by
      ext Q
      exact congrArg Subtype.val (hT Q)
    rw [MonoidHom.comp_apply, h2, map_one]
  rw [h1]
  change ((alphaD N s s' g : HeegnerAlgebra.Acoef s')) • m =
    (stageEquiv s') ((stageEquiv s').symm _) • m
  rw [RingEquiv.apply_symm_apply]

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
