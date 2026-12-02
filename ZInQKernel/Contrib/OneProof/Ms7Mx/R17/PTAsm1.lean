import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTSha2
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.ConeCoc
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.DualCoc
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.QIBridge

/-!
# Assembly helpers

Factoring a functional through a surjection over a field, the adjoint on pairs `(0, y)`, and the
cocycle property of cup products.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTAsm1

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTSha1

/-- A functional killing the kernel of a linear map factors through it (over a field). -/
theorem factor_extend {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (π : W →ₗ[k] V) (χ : W →ₗ[k] k) (h : ∀ w, π w = 0 → χ w = 0) :
    ∃ ω : V →ₗ[k] k, ∀ w, ω (π w) = χ w := by
  have hker : LinearMap.ker π ≤ LinearMap.ker χ := fun w hw => h w hw
  let χbar := (LinearMap.ker π).liftQ χ hker
  let ω₀ : LinearMap.range π →ₗ[k] k := χbar ∘ₗ (π.quotKerEquivRange).symm.toLinearMap
  obtain ⟨ω, hω⟩ := LinearMap.exists_extend ω₀
  refine ⟨ω, fun w => ?_⟩
  have h1 := congrArg (fun g => g ⟨π w, w, rfl⟩) hω
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
  rw [h1]
  change χbar ((π.quotKerEquivRange).symm ⟨π w, w, rfl⟩) = _
  rw [show (π.quotKerEquivRange).symm ⟨π w, w, rfl⟩ = Submodule.Quotient.mk w from by
    rw [LinearEquiv.symm_apply_eq]
    rfl]
  rfl

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {A A' T : Type}
  [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction (GKS K S) A]
  [SMulCommClass (GKS K S) (ZMod 2) A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
  [AddCommGroup A'] [Module (ZMod 2) A'] [DistribMulAction (GKS K S) A']
  [SMulCommClass (GKS K S) (ZMod 2) A'] [TopologicalSpace A'] [ContinuousAdd A']
  [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A']
  [AddCommGroup T] [Module (ZMod 2) T] [DistribMulAction (GKS K S) T]
  [SMulCommClass (GKS K S) (ZMod 2) T] [TopologicalSpace T]
  [ContinuousAdd T] [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T]
  (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
  (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
  (hβc : Continuous fun x : A × A' => β x.1 x.2)

/-- **The adjoint on `(0, y)`** is the local part of the trace on `res a ∪ y`. -/
theorem phi_zero_left (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
    (htr : ∀ z, tr ((coneCx (Qd β hβ hβc).resE).d 2 3 rfl z) = 0)
    (i : ℤ) (a : (gl K S A).X i) (y : (lo K S A').X (3 - i - 1)) :
    asDual ((globalDualityMap (Qd β hβ hβc) tr htr).f i i rfl a)
        ((0, y) : (Cc (K := K) (S := S) (A' := A')).X (3 - i)) =
      lam β hβ hβc tr ((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β hβ hβc).P i (3 - i - 1) (3 - 1) (by omega)
          ((rs K S A).f i i rfl a) y) := by
  refine (globalDualityMap_evaluation (Qd β hβ hβc) tr htr i a 0 y).trans ?_
  rw [map_zero, sgn_smul_two]
  rfl

/-- A local cup of cocycles is a cocycle. -/
theorem coc_local_cup (i j : ℤ) (h : i + j = 2) (p : (lo K S A).X i) (hp : IsCoc _ i p)
    (q : (lo K S A').X j) (hq : IsCoc _ j q) :
    IsCoc _ 2 ((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) β hβ hβc).P i j 2 h p q) := by
  show (lo K S T).d 2 3 rfl _ = 0
  rw [(localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) β hβ hβc).leib i (i + 1) j (j + 1) 2 3 h rfl rfl rfl p q]
  unfold IsCoc at hp hq
  rw [hp, hq, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

omit [NumberField K] in
/-- A global cup of cocycles is a cocycle. -/
theorem coc_global_cup (i j k : ℤ) (h : i + j = k) (a : (gl K S A).X i) (ha : IsCoc _ i a)
    (b : (gl K S A').X j) (hb : IsCoc _ j b) :
    IsCoc _ k ((globalPair (ZMod 2) (GKS K S) β hβ hβc).P i j k h a b) := by
  unfold IsCoc
  rw [(globalPair (ZMod 2) (GKS K S) β hβ hβc).leib i (i + 1) j (j + 1) k (k + 1) h rfl rfl rfl a b]
  unfold IsCoc at ha hb
  rw [ha, hb, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- Restriction maps cocycles to cocycles. -/
theorem coc_res {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M]
    (n : ℤ) (a : (gl K S M).X n) (ha : IsCoc _ n a) : IsCoc _ n ((rs K S M).f n n rfl a) := by
  unfold IsCoc at ha ⊢
  rw [← (rs K S M).comm n (n + 1) n (n + 1) rfl rfl rfl rfl a, ha, map_zero]

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTAsm1
