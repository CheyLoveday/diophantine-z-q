import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTBasic

/-!
# The coefficient pairing `T × T → T` and the cup product with a degree-zero class

For a module `T` with two elements and trivial action, `β_T(x, y) = e(y) • x` (with
`e : T ≃ ℤ/2`) is an equivariant, continuous, perfect pairing. Cupping a local `2`-cochain with
the restriction of a global `0`-cochain `y` multiplies it by `e(y)`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTCoef

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic

variable {T : Type} [AddCommGroup T] [Module (ZMod 2) T]

/-- The pairing `β_T(x, y) = e(y) • x`. -/
def betaT (e : T ≃ₗ[ZMod 2] ZMod 2) : T →ₗ[ZMod 2] T →ₗ[ZMod 2] T :=
  (LinearMap.lsmul (ZMod 2) T ∘ₗ e.toLinearMap).flip

theorem betaT_apply (e : T ≃ₗ[ZMod 2] ZMod 2) (x y : T) : betaT e x y = e y • x := rfl

theorem eq_smul_one (e : T ≃ₗ[ZMod 2] ZMod 2) (x : T) : x = e x • e.symm 1 := by
  apply e.injective
  rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]

theorem betaT_bijective (e : T ≃ₗ[ZMod 2] ZMod 2) : Function.Bijective (betaT e) := by
  constructor
  · intro x x' h
    have h1 := congrArg (fun f => f (e.symm 1)) h
    simp only [betaT_apply, e.apply_symm_apply, one_smul] at h1
    exact h1
  · intro f
    refine ⟨f (e.symm 1), ?_⟩
    ext y
    rw [betaT_apply, ← map_smul, ← eq_smul_one]

theorem betaT_flip_bijective (e : T ≃ₗ[ZMod 2] ZMod 2) :
    Function.Bijective (betaT e).flip := by
  constructor
  · intro y y' h
    have h1 := congrArg (fun f => f (e.symm 1)) h
    simp only [LinearMap.flip_apply, betaT_apply] at h1
    have h2 := congrArg e h1
    simp only [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one] at h2
    exact e.injective h2
  · intro f
    refine ⟨e.symm (e (f (e.symm 1))), ?_⟩
    ext x
    rw [LinearMap.flip_apply, betaT_apply, e.apply_symm_apply]
    apply e.injective
    conv_rhs => rw [eq_smul_one e x]
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  [DistribMulAction (GKS K S) T] [SMulCommClass (GKS K S) (ZMod 2) T] [TopologicalSpace T]
  [DiscreteTopology T] [ContinuousAdd T] [ContinuousConstSMul (ZMod 2) T]
  [ContinuousSMul (GKS K S) T]

omit [NumberField K] [SMulCommClass (GKS K S) (ZMod 2) T] [TopologicalSpace T]
  [DiscreteTopology T] [ContinuousAdd T] [ContinuousConstSMul (ZMod 2) T]
  [ContinuousSMul (GKS K S) T] in
theorem betaT_equivariant (htriv : ∀ (g : GKS K S) (x : T), g • x = x)
    (e : T ≃ₗ[ZMod 2] ZMod 2) (g : GKS K S) (a b : T) :
    betaT e (g • a) (g • b) = g • betaT e a b := by
  rw [htriv, htriv, htriv]

omit [AddCommGroup T] [Module (ZMod 2) T] [ContinuousAdd T] [ContinuousConstSMul (ZMod 2) T]
  [ContinuousSMul (GKS K S) T] [NumberField K] [DistribMulAction (GKS K S) T]
  [SMulCommClass (GKS K S) (ZMod 2) T] in
theorem betaT_continuous [AddCommGroup T] [Module (ZMod 2) T] (e : T ≃ₗ[ZMod 2] ZMod 2) :
    Continuous fun x : T × T => betaT e x.1 x.2 :=
  continuous_of_discreteTopology

/-- **Cup with a degree-zero class.** The local cup of a `2`-cochain `u` with the restriction
of a global `0`-cochain `y` is `e(y) • u`. -/
theorem cup_res_zero (htriv : ∀ (g : GKS K S) (x : T), g • x = x) (e : T ≃ₗ[ZMod 2] ZMod 2)
    (u : (lo K S T).X 2) (y : (gl K S T).X 0) (v : Places K S) :
    (localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) (betaT e) (betaT_equivariant htriv e)
        (betaT_continuous e)).P 2 0 2 rfl u ((rs K S T).f 0 0 rfl y) v =
      e (cFun (y : (contCochains (ZMod 2) (GKS K S) T).X 0) Fin.elim0) • u v := by
  apply cochain_ext
  intro g
  refine (cFun_localSumPair (betaT e) (betaT_equivariant htriv e) (betaT_continuous e)
    2 0 2 rfl u ((rs K S T).f 0 0 rfl y) v g).trans ?_
  rw [cupFun_apply, ResMod.smul_def, htriv]
  show (e _ • _ : T) = (e _ • _ : T)
  congr 2
  · change cFun (y : (contCochains (ZMod 2) (GKS K S) T).X 0) _ =
      cFun (y : (contCochains (ZMod 2) (GKS K S) T).X 0) _
    exact congrArg _ (Subsingleton.elim _ _)

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTCoef
