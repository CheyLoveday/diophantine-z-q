import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedSpec

/-!
# Reduction modulo two commutes with cup products

If `β̄(π m, π' m') = π_T(β(m, m'))`, the reductions of continuous cochains carry the global cup
product of `β` to that of `β̄`, at every pair of degrees (the extension by zero included), and
likewise the product of the local cup products.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedCup

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair ZInQ.Contrib.OneProof.Ms7Mx.R17.RedCoch
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedGCx

section Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M M' T : Type}
  [AddCommGroup M] [Module ℤ_[2] M] [DistribMulAction G M] [SMulCommClass G ℤ_[2] M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul ℤ_[2] M] [ContinuousSMul G M]
  [AddCommGroup M'] [Module ℤ_[2] M'] [DistribMulAction G M'] [SMulCommClass G ℤ_[2] M']
  [TopologicalSpace M'] [ContinuousAdd M'] [ContinuousConstSMul ℤ_[2] M'] [ContinuousSMul G M']
  [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T] [SMulCommClass G ℤ_[2] T]
  [TopologicalSpace T] [ContinuousAdd T] [ContinuousConstSMul ℤ_[2] T] [ContinuousSMul G T]
  {A A' TT : Type}
  [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction G A] [SMulCommClass G (ZMod 2) A]
  [TopologicalSpace A] [DiscreteTopology A] [ContinuousAdd A] [ContinuousConstSMul (ZMod 2) A]
  [ContinuousSMul G A]
  [AddCommGroup A'] [Module (ZMod 2) A'] [DistribMulAction G A'] [SMulCommClass G (ZMod 2) A']
  [TopologicalSpace A'] [DiscreteTopology A'] [ContinuousAdd A'] [ContinuousConstSMul (ZMod 2) A']
  [ContinuousSMul G A']
  [AddCommGroup TT] [Module (ZMod 2) TT] [DistribMulAction G TT] [SMulCommClass G (ZMod 2) TT]
  [TopologicalSpace TT] [DiscreteTopology TT] [ContinuousAdd TT]
  [ContinuousConstSMul (ZMod 2) TT] [ContinuousSMul G TT]
  (π : M →+ A) (hπ : IsRed π) (hc : Continuous π) (he : ∀ (g : G) (m : M), π (g • m) = g • π m)
  (hd : ∀ {X : Type} [TopologicalSpace X] (u : X → M), Continuous u →
    (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → M, Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)
  (π' : M' →+ A') (hπ' : IsRed π') (hc' : Continuous π')
  (he' : ∀ (g : G) (m : M'), π' (g • m) = g • π' m)
  (hd' : ∀ {X : Type} [TopologicalSpace X] (u : X → M'), Continuous u →
    (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → M', Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)
  (πT : T →+ TT) (hπT : IsRed πT) (hcT : Continuous πT)
  (heT : ∀ (g : G) (m : T), πT (g • m) = g • πT m)
  (hdT : ∀ {X : Type} [TopologicalSpace X] (u : X → T), Continuous u →
    (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → T, Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)
  (β : M →ₗ[ℤ_[2]] M' →ₗ[ℤ_[2]] T) (hβ : ∀ (g : G) (a : M) (b : M'), β (g • a) (g • b) = g • β a b)
  (hβc : Continuous fun x : M × M' => β x.1 x.2)
  (β' : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] TT)
  (hβ' : ∀ (g : G) (a : A) (b : A'), β' (g • a) (g • b) = g • β' a b)
  (hβc' : Continuous fun x : A × A' => β' x.1 x.2)
  (hkey : ∀ m m', β' (π m) (π' m') = πT (β m m'))

include he' hkey in
/-- **Cup products commute with reduction.** -/
theorem red_cup (i j l : ℤ) (h : i + j = l) (x : (globalCx ℤ_[2] G M).X i)
    (y : (globalCx ℤ_[2] G M').X j) :
    (natRed πT hπT hcT heT hdT).f l ((globalPair ℤ_[2] G β hβ hβc).P i j l h x y) =
      (globalPair (ZMod 2) G β' hβ' hβc').P i j l h ((natRed π hπ hc he hd).f i x)
        ((natRed π' hπ' hc' he' hd').f j y) := by
  match i, j, l, h with
  | Int.ofNat p, Int.ofNat q, Int.ofNat n, h =>
    refine cochain_ext _ _ fun g => ?_
    change πT (β _ (headProd p n _ g • _)) = β' (π _) (headProd p n _ g • π' _)
    rw [← he', hkey]
  | Int.ofNat _, Int.ofNat _, Int.negSucc _, _ => exact map_zero _
  | Int.ofNat _, Int.negSucc _, _, _ => exact map_zero _
  | Int.negSucc _, _, _, _ => exact map_zero _

end Generic

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedCup
