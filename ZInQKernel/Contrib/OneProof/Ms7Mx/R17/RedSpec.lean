import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedGCx
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.NSWPoitouTate

/-!
# The reductions of the global, local and compactly supported cochains

For a reduction `π : M → A` (equivariant, continuous, with continuous division by two on `M`),
the global and local continuous cochains carry reductions compatible with restriction, hence so
does the compactly supported complex `Cone(res)[-1]`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedSpec

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair ZInQ.Contrib.OneProof.Ms7Mx.R17.RedCoch
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedGCx

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {M : Type} [AddCommGroup M] [Module ℤ_[2] M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) ℤ_[2] M] [TopologicalSpace M] [ContinuousAdd M]
  [ContinuousConstSMul ℤ_[2] M] [ContinuousSMul (GKS K S) M]
  {A : Type} [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction (GKS K S) A]
  [SMulCommClass (GKS K S) (ZMod 2) A] [TopologicalSpace A] [DiscreteTopology A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
  (π : M →+ A) (hπ : IsRed π) (hcont : Continuous π)
  (hequiv : ∀ (g : GKS K S) (m : M), π (g • m) = g • π m)
  (hdiv : ∀ {X : Type} [TopologicalSpace X] (u : X → M), Continuous u →
    (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → M, Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)

/-- The reduction of the global cochains. -/
def glRed : RedHom (globalCx ℤ_[2] (GKS K S) M) (globalCx (ZMod 2) (GKS K S) A) :=
  natRed π hπ hcont hequiv hdiv

/-- The reduction of the local cochains at `v`. -/
def lcRed (v : Places K S) :
    RedHom (localCx ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M v)
      (localCx (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) A v) :=
  natRed (G := Gloc K v.1) (M := ResMod (locMap K S v.1) M) (A := ResMod (locMap K S v.1) A)
    π hπ hcont (fun h m => by rw [ResMod.smul_def, ResMod.smul_def]; exact hequiv _ m) hdiv

/-- The reduction of the product of the local cochains. -/
def loRed :
    RedHom (localSumCx ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M)
      (localSumCx (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) A) :=
  piRed (lcRed π hπ hcont hequiv hdiv)

/-- Restriction commutes with the reductions. -/
theorem res_red (i j : ℤ) (h : i = j) (x : (globalCx ℤ_[2] (GKS K S) M).X i) :
    (loRed π hπ hcont hequiv hdiv).f j
        ((resS ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M).f
          i j h x) =
      (resS (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) A).f
        i j h ((glRed π hπ hcont hequiv hdiv).f i x) := by
  subst h
  funext v
  match i with
  | Int.ofNat k => exact cochain_ext _ _ fun g => rfl
  | Int.negSucc k => rfl

/-- The reduction of the compactly supported cochains. -/
def ccRed :
    RedHom (coneCx (resS ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) M))
      (coneCx (resS (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) A)) :=
  coneRed _ _ (glRed π hπ hcont hequiv hdiv) (loRed π hπ hcont hequiv hdiv)
    (res_red π hπ hcont hequiv hdiv)

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedSpec
