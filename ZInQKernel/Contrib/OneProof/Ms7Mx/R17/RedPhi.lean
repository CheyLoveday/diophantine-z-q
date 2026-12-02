import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedCup
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedTrace
import ZInQKernel.Contrib.RC53Assist.IntegralDuality.GlobalDualityEvaluation

/-!
# The traced cup adjoint commutes with reduction modulo two

With the reduced trace `tr̄(r z) = tr(z) mod 2` on the compact cone of `T̄`, the mod-two adjoint
evaluated on reductions is the reduction of the integral adjoint:
`Φ̄(ā)(z̄) = Φ(a)(z) mod 2`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPhi

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair ZInQ.Contrib.OneProof.Ms7Mx.R17.RedCoch
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedGCx ZInQ.Contrib.OneProof.Ms7Mx.R17.RedSpec
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedCup ZInQ.Contrib.OneProof.Ms7Mx.R17.RedTrace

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

/-- The integral strict pairing data. -/
abbrev Qz := strictPairData ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
  (fun v => locMap K S v.1) β hβ hβc

/-- The mod-two strict pairing data. -/
abbrev Qm := strictPairData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
  (fun v => locMap K S v.1) β' hβ' hβc'

/-- The reduction of the compact cone of `T`. -/
def rT : RedHom (coneCx (Qz β hβ hβc).resE) (coneCx (Qm β' hβ' hβc').resE) :=
  coneRed _ _ (glRed πT hπT hcT heT hdT) (truncRed (loRed πT hπT hcT heT hdT))
    (fun i j h x => congrArg (Submodule.mkQ _) (res_red πT hπT hcT heT hdT i j h x))

section Phi

variable (π : M →+ A) (hπ : IsRed π) (hc : Continuous π)
  (he : ∀ (g : GKS K S) (m : M), π (g • m) = g • π m)
  (hd : ∀ {X : Type} [TopologicalSpace X] (u : X → M), Continuous u →
    (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → M, Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)
  (π' : M' →+ A') (hπ' : IsRed π') (hc' : Continuous π')
  (he' : ∀ (g : GKS K S) (m : M'), π' (g • m) = g • π' m)
  (hd' : ∀ {X : Type} [TopologicalSpace X] (u : X → M'), Continuous u →
    (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → M', Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)
  (hkey : ∀ m m', β' (π m) (π' m') = πT (β m m'))

include hkey in
/-- Local cup products commute with reduction. -/
theorem lo_cup (i j l : ℤ) (h : i + j = l)
    (x : (localSumCx ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) M).X i)
    (y : (localSumCx ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) M').X j) :
    (loRed πT hπT hcT heT hdT).f l ((localSumPair ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β hβ hβc).P i j l h x y) =
      (localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β' hβ' hβc').P i j l h ((loRed π hπ hc he hd).f i x)
          ((loRed π' hπ' hc' he' hd').f j y) := by
  match i, j, l, h with
  | Int.ofNat p, Int.ofNat q, Int.ofNat n, h =>
    refine funext fun v => cochain_ext _ _ fun g => ?_
    change πT (β _ (locMap K S v.1 (headProd p n _ g) • _)) =
      β' (π _) (locMap K S v.1 (headProd p n _ g) • π' _)
    exact ((congrArg (β' _) (he' _ _)).symm.trans (hkey _ _)).symm
  | Int.ofNat _, Int.ofNat _, Int.negSucc _, _ => exact map_zero _
  | Int.ofNat _, Int.negSucc _, _, _ => exact map_zero _
  | Int.negSucc _, _, _, _ => exact map_zero _

include hkey in
/-- **The adjoint commutes with reduction.** -/
theorem phi_red (tr : (coneCx (Qz β hβ hβc).resE).X 3 →ₗ[ℤ_[2]] ℤ_[2])
    (htr : ∀ z, tr ((coneCx (Qz β hβ hβc).resE).d 2 3 rfl z) = 0) (i : ℤ)
    (a : (globalCx ℤ_[2] (GKS K S) M).X i)
    (z : (coneCx (resS ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) M')).X (3 - i)) :
    asDual ((globalDualityMap (Qm β' hβ' hβc') (redTr (rT πT hπT hcT heT hdT β hβ hβc β' hβ' hβc') 3 tr)
        (redTr_d _ 3 tr 2 rfl htr)).f i i rfl ((glRed π hπ hc he hd).f i a))
        ((ccRed π' hπ' hc' he' hd').f (3 - i) z) =
      PadicInt.toZMod (asDual ((globalDualityMap (Qz β hβ hβc) tr htr).f i i rfl a) z) := by
  obtain ⟨b, y⟩ := z
  refine (globalDualityMap_evaluation _ _ _ i _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg PadicInt.toZMod
    (globalDualityMap_evaluation (Qz β hβ hβc) tr htr i a b y)).symm
  refine Eq.trans ?_ (redTr_apply (rT πT hπT hcT heT hdT β hβ hβc β' hβ' hβc') 3 tr _)
  congr 1
  refine Prod.ext ?_ ?_
  · exact (red_cup π hπ hc he hd π' hπ' hc' he' hd' πT hπT hcT heT hdT β hβ hβc β' hβ' hβc' hkey
      i (3 - i) 3 (by omega) a b).symm
  · refine Eq.trans ?_ (map_zsmul ((truncRed (loRed πT hπT hcT heT hdT)).f (3 - 1)) (sgn i) _).symm
    refine congrArg (fun w => sgn i • w) ?_
    change (truncSub (localSumCx (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) TT) (3 - 1)).mkQ ((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β' hβ' hβc').P i (3 - i - 1) (3 - 1) (by omega)
          ((resS (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
            (fun v => locMap K S v.1) A).f i i rfl ((glRed π hπ hc he hd).f i a))
          ((loRed π' hπ' hc' he' hd').f (3 - i - 1) y)) =
      (truncSub (localSumCx (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) TT) (3 - 1)).mkQ ((loRed πT hπT hcT heT hdT).f (3 - 1)
        ((localSumPair ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
          (fun v => locMap K S v.1) β hβ hβc).P i (3 - i - 1) (3 - 1) (by omega)
            ((resS ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
              (fun v => locMap K S v.1) M).f i i rfl a) y))
    rw [lo_cup πT hπT hcT heT hdT β hβ hβc β' hβ' hβc' π hπ hc he hd π' hπ' hc' he' hd' hkey,
      res_red]

end Phi

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPhi
