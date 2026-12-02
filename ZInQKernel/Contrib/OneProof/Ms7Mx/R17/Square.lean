import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedPhi
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.ExtRed
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.DualQuasiIso
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.QIBridge

/-!
# The reduction square

After `E₂`, the integral traced adjoint pulled back along a model `c'` of the compact cochains
agrees, up to degreewise bijections, with the mod-two adjoint followed by the dual of the
reduced model. With the mod-two global duality this makes `E₂` of the integral map a
quasi-isomorphism.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.Square

open CategoryTheory
open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.QIBridge
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair ZInQ.Contrib.OneProof.Ms7Mx.R17.RedGCx
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedSpec ZInQ.Contrib.OneProof.Ms7Mx.R17.RedTrace
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPhi ZInQ.Contrib.OneProof.Ms7Mx.R17.ExtQI
open ZInQ.Contrib.OneProof.Ms7Mx.R17.ExtRed

section Generic

variable {S : Type} [CommRing S] {X Y : GCx S}

theorem ghom_ext {F G : GHom X Y} (h : ∀ n x, F.f n n rfl x = G.f n n rfl x) : F = G := by
  obtain ⟨f, hf⟩ := F
  obtain ⟨g, hg⟩ := G
  congr
  funext i j hij
  subst hij
  exact LinearMap.ext (h i)

/-- A degreewise bijective chain map is a quasi-isomorphism. -/
theorem quasiIso_of_bijective (F : GHom X Y) (hF : ∀ n, Function.Bijective (F.f n n rfl)) :
    QuasiIso (GHom.toCC F) := by
  refine quasiIso_of_coh F (fun n a ha b hb => ?_) (fun n b hb => ?_)
  · obtain ⟨b', rfl⟩ := (hF (n - 1)).2 b
    refine ⟨b', (hF n).1 ?_⟩
    rw [F.comm (n - 1) n (n - 1) n rfl (sub_add_cancel n 1) (sub_add_cancel n 1) rfl, hb]
  · obtain ⟨a, rfl⟩ := (hF n).2 b
    refine ⟨a, (hF (n + 1)).1 ?_, 0, by rw [map_zero, add_zero]⟩
    rw [F.comm n (n + 1) n (n + 1) rfl rfl rfl rfl, hb, map_zero]

end Generic

section Main

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {M M' T : Type}
  [AddCommGroup M] [Module ℤ_[2] M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) ℤ_[2] M] [TopologicalSpace M] [ContinuousAdd M]
  [ContinuousConstSMul ℤ_[2] M] [ContinuousSMul (GKS K S) M]
  [AddCommGroup M'] [Module ℤ_[2] M'] [DistribMulAction (GKS K S) M']
  [SMulCommClass (GKS K S) ℤ_[2] M'] [TopologicalSpace M'] [ContinuousAdd M']
  [ContinuousConstSMul ℤ_[2] M'] [ContinuousSMul (GKS K S) M']
  [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction (GKS K S) T]
  [SMulCommClass (GKS K S) ℤ_[2] T] [TopologicalSpace T] [ContinuousAdd T]
  [ContinuousConstSMul ℤ_[2] T] [ContinuousSMul (GKS K S) T]
  {A A' TT : Type}
  [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction (GKS K S) A]
  [SMulCommClass (GKS K S) (ZMod 2) A] [TopologicalSpace A] [DiscreteTopology A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
  [AddCommGroup A'] [Module (ZMod 2) A'] [DistribMulAction (GKS K S) A']
  [SMulCommClass (GKS K S) (ZMod 2) A'] [TopologicalSpace A'] [DiscreteTopology A']
  [ContinuousAdd A'] [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A']
  [AddCommGroup TT] [Module (ZMod 2) TT] [DistribMulAction (GKS K S) TT]
  [SMulCommClass (GKS K S) (ZMod 2) TT] [TopologicalSpace TT] [DiscreteTopology TT]
  [ContinuousAdd TT] [ContinuousConstSMul (ZMod 2) TT] [ContinuousSMul (GKS K S) TT]
  (πT : T →+ TT) (hπT : IsRed πT) (hcT : Continuous πT)
  (heT : ∀ (g : GKS K S) (m : T), πT (g • m) = g • πT m)
  (hdT : ∀ {X : Type} [TopologicalSpace X] (u : X → T), Continuous u →
    (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → T, Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)
  (β : M →ₗ[ℤ_[2]] M' →ₗ[ℤ_[2]] T)
  (hβ : ∀ (g : GKS K S) (a : M) (b : M'), β (g • a) (g • b) = g • β a b)
  (hβc : Continuous fun x : M × M' => β x.1 x.2)
  (β' : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] TT)
  (hβ' : ∀ (g : GKS K S) (a : A) (b : A'), β' (g • a) (g • b) = g • β' a b)
  (hβc' : Continuous fun x : A × A' => β' x.1 x.2)

variable (π : M →+ A) (hπ : IsRed π) (hc : Continuous π)
  (he : ∀ (g : GKS K S) (m : M), π (g • m) = g • π m)
  (hd : ∀ {X : Type} [TopologicalSpace X] (u : X → M), Continuous u →
    (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → M, Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)
  (π' : M' →+ A') (hπ' : IsRed π') (hc' : Continuous π')
  (he' : ∀ (g : GKS K S) (m : M'), π' (g • m) = g • π' m)
  (hd' : ∀ {X : Type} [TopologicalSpace X] (u : X → M'), Continuous u →
    (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → M', Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)
  (hkey : ∀ m m', β' (π m) (π' m') = πT (β m m'))

include hπ hc he hd hπ' hc' he' hd' hkey in
/-- **`E₂` of the pulled-back integral adjoint is a quasi-isomorphism**, given the mod-two global
duality for the reduced trace. -/
theorem quasiIso_extH (tr : (coneCx (Qz β hβ hβc).resE).X 3 →ₗ[ℤ_[2]] ℤ_[2])
    (htr : ∀ z, tr ((coneCx (Qz β hβ hβc).resE).d 2 3 rfl z) = 0)
    (hG2 : QuasiIso (GHom.toCC (globalDualityMap (Qm β' hβ' hβc')
      (redTr (rT πT hπT hcT heT hdT β hβ hβc β' hβ' hβc') 3 tr) (redTr_d _ 3 tr 2 rfl htr))))
    (P' : GCx ℤ_[2]) (hP' : ∀ n, Module.Free ℤ_[2] (P'.X n) ∧ Module.Finite ℤ_[2] (P'.X n))
    (c' : GHom P' (compactCx (selData ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) M' (strictConditions ℤ_[2] (GKS K S)
        (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M'))))
    (hc'q : QuasiIso (GHom.toCC c'))
    (hregP : ∀ n, IsSMulRegular (P'.X n) (2 : ℤ_[2]))
    (hregC : ∀ n, IsSMulRegular ((compactCx (selData ℤ_[2] (GKS K S)
      (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M' (strictConditions ℤ_[2]
        (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M'))).X n)
        (2 : ℤ_[2])) :
    QuasiIso (GHom.toCC (extH (ghomComp (globalDualityMap (Qz β hβ hβc) tr htr)
      (dualHom c' 3)))) := by
  let ρ := ccRed π' hπ' hc' he' hd'
  let κ := ghomComp (extH c') (extRed ρ)
  have hκ : QuasiIso (GHom.toCC κ) := by
    rw [← GHom.toCC_comp]
    have h1 : QuasiIso (GHom.toCC (extH c')) :=
      (quasiIso_ext_iff c').1 (quasiIso_ext _ hregP hregC hc'q)
    have h2 : QuasiIso (GHom.toCC (extRed ρ)) := quasiIso_of_bijective _ (extRed_bijective ρ)
    exact quasiIso_comp (hφ := h1) (hφ' := h2) _ _
  have : Module.Injective (ZMod 2) (ZMod 2) := Module.injective_of_isSemisimpleRing (ZMod 2) (ZMod 2)
  have hD := dualHom_quasiIso κ 3 hκ
  have hR := quasiIso_of_bijective _ (extRed_bijective (glRed π hπ hc he hd))
  have hγ := quasiIso_of_bijective _ (extRed_bijective (dualRed P' hP' 3))
  have heq : ghomComp (extH (ghomComp (globalDualityMap (Qz β hβ hβc) tr htr) (dualHom c' 3)))
      (extRed (dualRed P' hP' 3)) =
      ghomComp (ghomComp (extRed (glRed π hπ hc he hd)) (globalDualityMap (Qm β' hβ' hβc')
        (redTr (rT πT hπT hcT heT hdT β hβ hβc β' hβ' hβc') 3 tr) (redTr_d _ 3 tr 2 rfl htr)))
        (dualHom κ 3) := ghom_ext fun n x => by
    obtain ⟨a, rfl⟩ := (tm_isRed _).surj x
    refine dualCx_ext fun y => ?_
    obtain ⟨p, rfl⟩ := (tm_isRed _).surj y
    change asDual ((extRed (dualRed P' hP' 3)).f n n rfl (tm _
        ((ghomComp (globalDualityMap (Qz β hβ hβc) tr htr) (dualHom c' 3)).f n n rfl a))) (tm _ p) =
      asDual ((globalDualityMap (Qm β' hβ' hβc')
        (redTr (rT πT hπT hcT heT hdT β hβ hβc β' hβ' hβc') 3 tr) (redTr_d _ 3 tr 2 rfl htr)).f
          n n rfl ((extRed (glRed π hπ hc he hd)).f n n rfl (tm _ a)))
        ((extRed ρ).f (3 - n) (3 - n) rfl (tm _ (c'.f (3 - n) (3 - n) rfl p)))
    rw [extRed_tm, extRed_tm (glRed π hπ hc he hd) n a]
    erw [extRed_tm ρ (3 - n) (c'.f (3 - n) (3 - n) rfl p)]
    refine (redDual_apply P' 3 n _ p).trans ?_
    exact (phi_red πT hπT hcT heT hdT β hβ hβc β' hβ' hβc' π hπ hc he hd π' hπ' hc' he' hd' hkey
      tr htr n a (c'.f (3 - n) (3 - n) rfl p)).symm
  have hcomp : QuasiIso (GHom.toCC (ghomComp (ghomComp (extRed (glRed π hπ hc he hd))
      (globalDualityMap (Qm β' hβ' hβc') (redTr (rT πT hπT hcT heT hdT β hβ hβc β' hβ' hβc') 3 tr)
        (redTr_d _ 3 tr 2 rfl htr))) (dualHom κ 3))) := by
    have h12 := quasiIso_comp (hφ := hR) (hφ' := hG2) (GHom.toCC (extRed (glRed π hπ hc he hd)))
      (GHom.toCC (globalDualityMap (Qm β' hβ' hβc')
        (redTr (rT πT hπT hcT heT hdT β hβ hβc β' hβ' hβc') 3 tr) (redTr_d _ 3 tr 2 rfl htr)))
    exact quasiIso_comp (hφ := h12) (hφ' := hD) _ _
  rw [← heq] at hcomp
  exact quasiIso_of_comp_right (hφ := hγ) (hφφ' := hcomp) _ (GHom.toCC (extRed (dualRed P' hP' 3)))

end Main

end ZInQ.Contrib.OneProof.Ms7Mx.R17.Square
