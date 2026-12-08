import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent.ScalarRigidity

open Module ZInQ.PazukiGlobalDescent
open scoped TensorProduct

namespace PazukiFocused

variable {k R C : Type*} [Field k] [CommRing R] [Algebra k R]
  [CommRing C] [Algebra k C]

axiom tensor_idempotent [IsDomain R] {ι : Type*} [Fintype ι]
    (b : Basis ι k C) (t₀ : R →ₐ[k] k) (e : R ⊗[k] C)
    (he : e * e = e) (hsp : specialize t₀ e = 0) : e = 0

axiom tensor_sign [IsDomain R] {ι : Type*} [Fintype ι]
    (b : Basis ι k C) (t₀ : R →ₐ[k] k) (c : R ⊗[k] C)
    (hTwo : IsUnit (2 : k)) (hc : c * c = 1)
    (hsp : specialize t₀ c = 1) : c = 1

example [IsDomain R] {ι : Type*} [Fintype ι]
    (b : Basis ι k C) (t₀ : R →ₐ[k] k) (c : R ⊗[k] C)
    (hTwo : IsUnit (2 : k)) (hc : c * c = 1) (hsp : specialize t₀ c = 1)
    (x : R ⊗[k] C) : c * x = x := by
  rw [tensor_sign_eq_one b t₀ c hTwo hc hsp, one_mul]

end PazukiFocused
