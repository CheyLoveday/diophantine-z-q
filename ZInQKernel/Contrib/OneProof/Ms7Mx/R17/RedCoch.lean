import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedPair
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTBasic

/-!
# Reduction of continuous cochains modulo two

For a reduction `π : M → A` (`ℤ₂`-module to discrete `ℤ/2`-module, equivariant, continuous),
composing with `π` maps continuous cochains `C^n(G, M) → C^n(G, A)`, commutes with the
differential, is onto (lift along a set-theoretic section: cochains into a discrete module are
locally constant), and has kernel `2 C^n(G, M)` when division by two is continuous on `M`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedCoch

open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module ℤ_[2] M] [DistribMulAction G M] [SMulCommClass G ℤ_[2] M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul ℤ_[2] M] [ContinuousSMul G M]
  {A : Type} [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction G A]
  [SMulCommClass G (ZMod 2) A] [TopologicalSpace A] [DiscreteTopology A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul G A]
  (π : M →+ A) (hcont : Continuous π)

/-- Composition with `π` on continuous `n`-cochains. -/
def red (n : ℕ) (f : (contCochains ℤ_[2] G M).X n) : (contCochains (ZMod 2) G A).X n :=
  (⟨(fun g => π (cFun f g) : (Fin n → G) → A),
    hcont.comp ((contSubCx ℤ_[2] G M).el f).2⟩ : contCochain (ZMod 2) G A n)

omit [DiscreteTopology A] in
theorem cFun_red (n : ℕ) (f : (contCochains ℤ_[2] G M).X n) (g : Fin n → G) :
    cFun (red π hcont n f) g = π (cFun f g) := rfl

omit [DiscreteTopology A] in
theorem red_add (n : ℕ) (f f' : (contCochains ℤ_[2] G M).X n) :
    red π hcont n (f + f') = red π hcont n f + red π hcont n f' :=
  cochain_ext _ _ fun _ => map_add π _ _

omit [DiscreteTopology A] in
theorem red_smul (h : IsRed π) (n : ℕ) (r : ℤ_[2]) (f : (contCochains ℤ_[2] G M).X n) :
    red π hcont n (r • f) = PadicInt.toZMod r • red π hcont n f :=
  cochain_ext _ _ fun _ => h.smul r _

omit [DiscreteTopology A] in
/-- `red` commutes with the differential. -/
theorem red_d (h : IsRed π) (hequiv : ∀ (g : G) (m : M), π (g • m) = g • π m) (n : ℕ)
    (f : (contCochains ℤ_[2] G M).X n) :
    red π hcont (n + 1) (((contCochains ℤ_[2] G M).d n (n + 1)).hom f) =
      ((contCochains (ZMod 2) G A).d n (n + 1)).hom (red π hcont n f) := by
  apply cochain_ext
  intro g
  rw [cFun_red]
  refine (congrArg π (contCochains_d_apply n f g)).trans ?_
  refine Eq.trans ?_ (contCochains_d_apply n (red π hcont n f) g).symm
  rw [map_add, map_sum, hequiv]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.smul, map_pow, map_neg, map_one]
  rfl

/-- `red` is onto: a continuous cochain into a discrete module is locally constant, so it lifts
along any section of `π`. -/
theorem red_surj (h : IsRed π) (n : ℕ) (f : (contCochains (ZMod 2) G A).X n) :
    ∃ f' : (contCochains ℤ_[2] G M).X n, red π hcont n f' = f := by
  have hlc : IsLocallyConstant (cFun f) :=
    (IsLocallyConstant.iff_continuous _).mpr ((contSubCx (ZMod 2) G A).el f).2
  let f' : (contCochains ℤ_[2] G M).X n :=
    (⟨(fun g => Function.surjInv h.surj (cFun f g) : (Fin n → G) → M),
      (hlc.comp (Function.surjInv h.surj)).continuous⟩ : contCochain ℤ_[2] G M n)
  exact ⟨f', cochain_ext _ _ fun g => Function.surjInv_eq h.surj _⟩

omit [DiscreteTopology A] in
/-- The kernel of `red` is `2 C^n(G, M)`, given continuous division by two on `M`. -/
theorem red_ker (h : IsRed π)
    (hdiv : ∀ {X : Type} [TopologicalSpace X] (u : X → M), Continuous u →
      (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → M, Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x)
    (n : ℕ) (f : (contCochains ℤ_[2] G M).X n) (hf : red π hcont n f = 0) :
    ∃ f' : (contCochains ℤ_[2] G M).X n, f = (2 : ℤ_[2]) • f' := by
  have hpt : ∀ g, ∃ w, cFun f g = (2 : ℤ_[2]) • w := fun g =>
    h.ker _ (by rw [← cFun_red π hcont n f g, hf]; rfl)
  obtain ⟨v, hv, hfv⟩ := hdiv (cFun f) ((contSubCx ℤ_[2] G M).el f).2 hpt
  exact ⟨(⟨v, hv⟩ : contCochain ℤ_[2] G M n), cochain_ext _ _ fun g => hfv g⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedCoch
