import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarTwistRoot
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarTwistPhi
import ZInQKernel.Contrib.PAdicHodge.DeRhamChi
import ZInQKernel.Contrib.PAdicHodge.DeRhamTensor

/-! # The `Fil⁰` coordinates of `D_dR(V₂(E^h))` and their transport along `Ψ_c` (`hcoordnat`)

For odd `h` and a root `r ∈ ℚ̄` of `h`, `Θ_r := rB(r) · (id ⊗ V₂(φ_r)) : B_dR ⊗ V₂(E^h) → B_dR ⊗ V₂(E^1)` is
`G_{ℚ₂}`-equivariant: `V₂(φ_r) ∘ σ = χ_r(σ) σ ∘ V₂(φ_r)` (`V2Phi_twist`) and `σ(rB r) = χ_r(σ) rB r` (`bdrAct_rB`).
`rB r ∈ B_dR⁺`, so `Θ_r` preserves `Filⁱ` and restricts to `D_r : Fil⁰ D_dR(V₂(E^h)) → Fil⁰ D_dR(V₂(E^1))`, which is
injective (`thetaFil0_injective`). For a coordinate `coord₁` of `Fil⁰ D_dR(V₂(E^1))`, `coord_h := coord₁ ∘ D_{r_h}`
(`coordFam`, with `r_h` a chosen root) has zero kernel when `coord₁` does (`ker_coordFam`).

**Transport** (`hcoordnat_coordFam`): for `c² = h'/h`, `r_{h'} = ε c r_h` (`ε = ±1`), `V₂(φ_{r_{h'}}) ∘ V₂(Ψ_c) =
ε V₂(φ_{r_h})`, and `rB(ε c r) = ε c rB(r)`; hence `D_{r_{h'}} ∘ D_dR(V₂(Ψ_c)) = c D_{r_h}`, i.e.
`coord_{h'} ∘ D_dR(V₂Ψ_c) = c · coord_h` (`k = 1`). -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.PAdicHodge
open ZInQ.Contrib.G9.PkgI4 (GQp BdR bdrAct)
open scoped TensorProduct IntermediateField

attribute [local instance] decEqQ2bar v2Top v2_isModuleTopology v2_continuousSMul v2_isTopologicalAddGroup

/-! ## The inverse of `φ_r` -/

section PhiInv

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ))

include hh hr in
/-- `φ_r⁻¹ : E^1 → E^h`, the scaling by `r = (r⁻¹)⁻¹`. -/
theorem phiInvScaleQ : ScaleData (WeierstrassCurve.Affine.baseChange (ellE ℓ 1) (algebraicClosure ℚ (PadicAlgCl 2)))
    (WeierstrassCurve.Affine.baseChange (ellE ℓ h) (algebraicClosure ℚ (PadicAlgCl 2))) r⁻¹⁻¹ :=
  scaleData_qtwist (Ecurve ℓ) (odd_ne_zero_rat odd_one) (odd_ne_zero_rat hh)
    (by rw [inv_inv, hr, Int.cast_one, map_one, div_one])

/-- `T₂(φ_r⁻¹)`. -/
def T2PhiInv : T2Carrier (ellE ℓ 1) →ₗ[ℤ_[2]] T2Carrier (ellE ℓ h) :=
  TauCeti.TateModule.mapLinearMap (phiInvScaleQ hh hr).ptHom

theorem T2PhiInv_T2Phi (t : T2Carrier (ellE ℓ h)) : T2PhiInv hh hr (T2Phi hh hr t) = t := by
  change TauCeti.TateModule.map (phiInvScaleQ hh hr).ptHom (TauCeti.TateModule.map (phiScaleQ hh hr).ptHom t) = t
  rw [← AddMonoidHom.comp_apply (TauCeti.TateModule.map _), ← TauCeti.TateModule.map_comp]
  have hid : (phiInvScaleQ (ℓ := ℓ) hh hr).ptHom.comp (phiScaleQ hh hr).ptHom = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun P => (phiScaleQ hh hr).ptFun_inv (phiInvScaleQ hh hr) P
  rw [hid, TauCeti.TateModule.map_id, AddMonoidHom.id_apply]

/-- `V₂(φ_r⁻¹)`. -/
def V2PhiInv : V2Carrier (ellE ℓ 1) →ₗ[ℚ_[2]] V2Carrier (ellE ℓ h) :=
  (T2PhiInv hh hr).baseChange ℚ_[2]

theorem V2PhiInv_V2Phi (v : V2Carrier (ellE ℓ h)) : V2PhiInv hh hr (V2Phi hh hr v) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul a t =>
    change a ⊗ₜ T2PhiInv hh hr (T2Phi hh hr t) = a ⊗ₜ t
    rw [T2PhiInv_T2Phi]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `V₂(φ_r)` between the representation carriers. -/
def V2PhiR : V2E (ellE ℓ h) →ₗ[ℚ_[2]] V2E (ellE ℓ 1) := V2Phi hh hr

/-- `V₂(φ_r⁻¹)` between the representation carriers. -/
def V2PhiInvR : V2E (ellE ℓ 1) →ₗ[ℚ_[2]] V2E (ellE ℓ h) := V2PhiInv hh hr

theorem V2PhiR_act (g : GK 2 ⊥) (v : V2E (ellE ℓ h)) :
    V2PhiR hh hr ((V2E (ellE ℓ h)).ρ g v) = chiQ r g • (V2E (ellE ℓ 1)).ρ g (V2PhiR hh hr v) :=
  V2Phi_twist hh hr g v

theorem V2PhiInvR_comp : V2PhiInvR (ℓ := ℓ) hh hr ∘ₗ V2PhiR hh hr = LinearMap.id :=
  LinearMap.ext fun v => V2PhiInv_V2Phi hh hr v

end PhiInv

/-! ## `Θ_r` on `B_dR ⊗ V₂` -/

section Theta

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ))

/-- **`Θ_r = rB(r) · (id ⊗ V₂(φ_r))`.** -/
def thetaR : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h) →ₗ[ℚ_[2]] BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1) where
  toFun x := rB 2 (r : PadicAlgCl 2) • LinearMap.lTensor (BdR 2) (V2PhiR hh hr) x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' a x := by rw [map_smul, RingHom.id_apply, smul_comm]

theorem thetaR_apply (x : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)) :
    thetaR hh hr x = rB 2 (r : PadicAlgCl 2) • LinearMap.lTensor (BdR 2) (V2PhiR hh hr) x := rfl

/-- `id ⊗ V₂(φ_r)` intertwines the actions up to `χ_r`. -/
theorem lTensor_V2Phi_act (g : GK 2 ⊥) (x : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)) :
    LinearMap.lTensor (BdR 2) (V2PhiR hh hr) (bdRTensorAct (V2E (ellE ℓ h)) g x) =
      chiQ r g • bdRTensorAct (V2E (ellE ℓ 1)) g (LinearMap.lTensor (BdR 2) (V2PhiR hh hr) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [bdRTensorAct_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, bdRTensorAct_tmul, V2PhiR_act,
      TensorProduct.tmul_smul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add]
    exact (smul_add _ _ _).symm

include hh hr in
/-- **`Θ_r` is `G_{ℚ₂}`-equivariant.** -/
theorem thetaR_act (g : GK 2 ⊥) (x : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)) :
    thetaR hh hr (bdRTensorAct (V2E (ellE ℓ h)) g x) = bdRTensorAct (V2E (ellE ℓ 1)) g (thetaR hh hr x) := by
  rw [thetaR_apply, thetaR_apply, lTensor_V2Phi_act, bdRTensorAct_smul',
    bdrAct_rB (coe_root_smul hh hr (g : GQp 2)), smul_comm, ← smul_assoc, Algebra.smul_def]

theorem thetaR_mem_DdR {x : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)} (hx : x ∈ DdR (V2E (ellE ℓ h))) :
    thetaR hh hr x ∈ DdR (V2E (ellE ℓ 1)) := by
  intro g
  change bdRTensorAct (V2E (ellE ℓ 1)) g (thetaR hh hr x) = thetaR hh hr x
  rw [← thetaR_act, hx g]

theorem thetaR_mem_rangeFilB {i : ℤ} {x : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)}
    (hx : x ∈ rangeFilB (V2E (ellE ℓ h)) i) : thetaR hh hr x ∈ rangeFilB (V2E (ellE ℓ 1)) i := by
  have := finiteDimensional_adjoin 2 (r : PadicAlgCl 2)
  exact smul_mem_rangeFilB (embPlus 2 ℚ_[2]⟮(r : PadicAlgCl 2)⟯
    ⟨r, IntermediateField.mem_adjoin_simple_self ℚ_[2] (r : PadicAlgCl 2)⟩) (lTensor_mem_rangeFilB _ hx)

include hh hr in
theorem rB_root_ne_zero : rB 2 (r : PadicAlgCl 2) ≠ 0 :=
  rB_ne_zero fun h0 => rootQ_ne_zero hh hr (Subtype.ext h0)

include hh hr in
/-- **`Θ_r` is injective** (left inverse `rB(r)⁻¹ · (id ⊗ V₂(φ_r⁻¹))`). -/
theorem thetaR_injective : Function.Injective (thetaR (ℓ := ℓ) hh hr) := by
  have hu := bdR_isUnit_of_ne_zero 2 (rB_root_ne_zero hh hr)
  have hleft : ∀ x, LinearMap.lTensor (BdR 2) (V2PhiInvR (ℓ := ℓ) hh hr)
      (((hu.unit⁻¹ : (BdR 2)ˣ) : BdR 2) • thetaR hh hr x) = x := by
    intro x
    rw [thetaR_apply, smul_smul]
    have h1 : ((hu.unit⁻¹ : (BdR 2)ˣ) : BdR 2) * rB 2 (r : PadicAlgCl 2) = 1 := hu.val_inv_mul
    rw [h1, one_smul, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, V2PhiInvR_comp,
      LinearMap.lTensor_id, LinearMap.id_apply]
  intro x y hxy
  rw [← hleft x, ← hleft y, hxy]

/-- `Θ_r` on `D_dR`. -/
def thetaDdR : DdR (V2E (ellE ℓ h)) →ₗ[ℚ_[2]] DdR (V2E (ellE ℓ 1)) :=
  (thetaR hh hr).restrict fun _ hx => thetaR_mem_DdR hh hr hx

/-- **`D_r : Fil⁰ D_dR(V₂(E^h)) → Fil⁰ D_dR(V₂(E^1))`.** -/
def thetaFil0 : Fil (V2E (ellE ℓ h)) 0 →ₗ[ℚ_[2]] Fil (V2E (ellE ℓ 1)) 0 :=
  (thetaDdR hh hr).restrict fun x hx =>
    (mem_Fil_iff 0 _).mpr (thetaR_mem_rangeFilB hh hr ((mem_Fil_iff 0 x).mp hx))

theorem coe_thetaFil0 (x : Fil (V2E (ellE ℓ h)) 0) :
    (((thetaFil0 hh hr x : Fil (V2E (ellE ℓ 1)) 0) : DdR (V2E (ellE ℓ 1))) :
      BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1)) = thetaR hh hr ((x : DdR (V2E (ellE ℓ h))) : BdR 2 ⊗[ℚ_[2]] _) := rfl

include hh hr in
theorem thetaFil0_injective : Function.Injective (thetaFil0 (ℓ := ℓ) hh hr) := by
  intro x y hxy
  have h1 : thetaR hh hr ((x : DdR (V2E (ellE ℓ h))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)) =
      thetaR hh hr ((y : DdR (V2E (ellE ℓ h))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)) :=
    congrArg (fun z : Fil (V2E (ellE ℓ 1)) 0 =>
      ((z : DdR (V2E (ellE ℓ 1))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1))) hxy
  exact Subtype.ext (Subtype.ext (thetaR_injective hh hr h1))

end Theta

/-! ## Transport along `Ψ_c` -/

section Transport

variable {ℓ : ℕ} {h h' : ℤ} (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
  (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2]))
  {r r' : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ))
  (hr' : r' ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h' : ℚ))

theorem twistQ_ne_zero : twistQ c hc ≠ 0 := fun h0 => by
  have h1 := congrArg (fun z : algebraicClosure ℚ (PadicAlgCl 2) => (z : PadicAlgCl 2)) h0
  simp only [coe_twistQ, ZeroMemClass.coe_zero, map_eq_zero] at h1
  exact c.ne_zero (PadicInt.ext h1)

include hh hc hr hr' in
/-- **The roots are related:** `r' = ± c r`. -/
theorem root_rel : r' = twistQ c hc * r ∨ r' = -(twistQ c hc * r) := by
  have hh0 : algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ) ≠ 0 :=
    (map_ne_zero _).mpr (odd_ne_zero_rat hh)
  have h1 : r' ^ 2 = (twistQ c hc * r) ^ 2 := by
    rw [mul_pow, twistQ_sq, hr, hr', div_mul_cancel₀ _ hh0]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h1

open Classical in
/-- The sign `ε` with `r' = ε c r`. -/
def epsZ (c : ℤ_[2]ˣ) (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2]))
    (r r' : algebraicClosure ℚ (PadicAlgCl 2)) : ℤ_[2] :=
  if r' = twistQ c hc * r then 1 else -1

/-- `ε ∈ ℚ₂`. -/
def epsQ (c : ℤ_[2]ˣ) (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2]))
    (r r' : algebraicClosure ℚ (PadicAlgCl 2)) : ℚ_[2] :=
  ((epsZ c hc r r' : ℤ_[2]) : ℚ_[2])

include hh hc hr hr' in
theorem epsZ_cases : (epsZ c hc r r' = 1 ∧ r' = twistQ c hc * r) ∨
    (epsZ c hc r r' = -1 ∧ r' = -(twistQ c hc * r)) := by
  rcases root_rel hh c hc hr hr' with h1 | h1
  · exact Or.inl ⟨ite_eq_left h1, h1⟩
  · refine Or.inr ⟨ite_eq_right fun h2 => ?_, h1⟩
    have h3 : twistQ c hc * r = 0 := self_eq_neg.mp (h2.symm.trans h1)
    exact mul_ne_zero (twistQ_ne_zero c hc) (rootQ_ne_zero hh hr) h3

theorem epsQ_mul_self (h1 : epsZ c hc r r' = 1 ∨ epsZ c hc r r' = -1) :
    epsQ c hc r r' * epsQ c hc r r' = 1 := by
  rcases h1 with h1 | h1 <;> rw [epsQ, h1] <;> norm_num

include hh hc hr hr' in
/-- `r' = ε c r` in `ℚ̄₂`. -/
theorem coe_root_twist :
    (r' : PadicAlgCl 2) = algebraMap ℚ_[2] (PadicAlgCl 2) (epsQ c hc r r' * ((c : ℤ_[2]) : ℚ_[2])) *
      (r : PadicAlgCl 2) := by
  rcases epsZ_cases hh c hc hr hr' with ⟨he, h1⟩ | ⟨he, h1⟩
  · rw [epsQ, he, h1, MulMemClass.coe_mul, coe_twistQ, PadicInt.coe_one, one_mul]
  · rw [epsQ, he, h1, NegMemClass.coe_neg, MulMemClass.coe_mul, coe_twistQ, PadicInt.coe_neg,
      PadicInt.coe_one, neg_one_mul, map_neg, neg_mul]

include hh hh' hc hr hr' in
/-- **`T₂(φ_{r'}) ∘ T₂(Ψ_c) = ε T₂(φ_r)`.** -/
theorem T2Phi_T2Psi (t : T2Carrier (ellE ℓ h)) :
    T2Phi hh' hr' (T2Psi hh hh' c hc t) = epsZ c hc r r' • T2Phi hh hr t := by
  change TauCeti.TateModule.map (phiScaleQ hh' hr').ptHom (TauCeti.TateModule.map (twistScaleQ hh hh' c hc).ptHom t) =
    epsZ c hc r r' • TauCeti.TateModule.map (phiScaleQ hh hr).ptHom t
  rw [← AddMonoidHom.comp_apply (TauCeti.TateModule.map _), ← TauCeti.TateModule.map_comp]
  rcases epsZ_cases hh c hc hr hr' with ⟨he, h1⟩ | ⟨he, h1⟩
  · rw [he, one_smul]
    congr 2
    refine AddMonoidHom.ext fun P => ?_
    change (phiScaleQ hh' hr').ptFun ((twistScaleQ hh hh' c hc).ptFun P) = (phiScaleQ hh hr).ptFun P
    rw [(twistScaleQ hh hh' c hc).ptFun_comp (phiScaleQ hh' hr')]
    refine ((twistScaleQ hh hh' c hc).comp (phiScaleQ hh' hr')).ptFun_congr (phiScaleQ hh hr) ?_ P
    rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ (twistQ_ne_zero c hc), one_mul]
  · rw [he, neg_one_smul]
    have hcomp : (phiScaleQ (ℓ := ℓ) hh' hr').ptHom.comp (twistScaleQ hh hh' c hc).ptHom =
        -(phiScaleQ hh hr).ptHom := by
      refine AddMonoidHom.ext fun P => ?_
      change (phiScaleQ hh' hr').ptFun ((twistScaleQ hh hh' c hc).ptFun P) = -(phiScaleQ hh hr).ptFun P
      rw [(twistScaleQ hh hh' c hc).ptFun_comp (phiScaleQ hh' hr')]
      have hneg := (phiScaleQ (ℓ := ℓ) hh hr).neg_scale
      rw [((twistScaleQ hh hh' c hc).comp (phiScaleQ hh' hr')).ptFun_congr hneg
        (by rw [h1, inv_neg, mul_neg, mul_inv, ← mul_assoc, mul_inv_cancel₀ (twistQ_ne_zero c hc), one_mul]) P,
        (phiScaleQ hh hr).ptFun_neg hneg P]
    rw [hcomp, tateModule_map_neg]

include hh hh' hc hr hr' in
/-- **`V₂(φ_{r'}) ∘ V₂(Ψ_c) = ε V₂(φ_r)`.** -/
theorem V2Phi_V2Psi (v : V2Carrier (ellE ℓ h)) :
    V2Phi hh' hr' (V2Psi hh hh' c hc v) = epsQ c hc r r' • V2Phi hh hr v := by
  induction v using TensorProduct.inductionOn with
  | tmul a t =>
    change a ⊗ₜ T2Phi hh' hr' (T2Psi hh hh' c hc t) = epsQ c hc r r' • (a ⊗ₜ T2Phi hh hr t)
    rw [T2Phi_T2Psi hh hh' c hc hr hr', TensorProduct.tmul_smul]
    exact (algebraMap_smul ℚ_[2] (epsZ c hc r r') _).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]

include hh hh' hc hr hr' in
theorem V2PhiR_V2Psi (v : V2E (ellE ℓ h)) :
    V2PhiR hh' hr' (V2Psi hh hh' c hc v) = epsQ c hc r r' • V2PhiR hh hr v :=
  V2Phi_V2Psi hh hh' c hc hr hr' v

include hh hh' hc hr hr' in
theorem lTensor_V2Phi_tensorMap (y : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)) :
    LinearMap.lTensor (BdR 2) (V2PhiR hh' hr')
        (tensorMap (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h')) (V2Psi hh hh' c hc) y) =
      epsQ c hc r r' • LinearMap.lTensor (BdR 2) (V2PhiR hh hr) y := by
  induction y using TensorProduct.inductionOn with
  | tmul b v =>
    change b ⊗ₜ V2PhiR hh' hr' (V2Psi hh hh' c hc v) = epsQ c hc r r' • (b ⊗ₜ V2PhiR hh hr v)
    rw [V2PhiR_V2Psi hh hh' c hc hr hr', TensorProduct.tmul_smul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (smul_add _ _ _).symm

/-- `rB(a r) = a rB(r)` for `a ∈ ℚ₂ˣ`. -/
theorem rB_algebraMap_mul {x : PadicAlgCl 2} {a : ℚ_[2]} (ha : a ≠ 0) :
    rB 2 (algebraMap ℚ_[2] (PadicAlgCl 2) a * x) = algebraMap ℚ_[2] (BdR 2) a * rB 2 x := by
  have hmem : algebraMap ℚ_[2] (PadicAlgCl 2) a * x ∈ ℚ_[2]⟮x⟯ :=
    mul_mem (IntermediateField.algebraMap_mem _ a) (IntermediateField.mem_adjoin_simple_self ℚ_[2] x)
  have hK : ℚ_[2]⟮algebraMap ℚ_[2] (PadicAlgCl 2) a * x⟯ = ℚ_[2]⟮x⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hmem) ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    have hx : x = algebraMap ℚ_[2] (PadicAlgCl 2) a⁻¹ * (algebraMap ℚ_[2] (PadicAlgCl 2) a * x) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    have h2 : algebraMap ℚ_[2] (PadicAlgCl 2) a⁻¹ * (algebraMap ℚ_[2] (PadicAlgCl 2) a * x) ∈
        ℚ_[2]⟮algebraMap ℚ_[2] (PadicAlgCl 2) a * x⟯ :=
      mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ_[2] _)
    rwa [← hx] at h2
  have key : ∀ (L L' : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] L]
      [FiniteDimensional ℚ_[2] L'], L = L' → ∀ (y : L) (y' : L'), (y : PadicAlgCl 2) = y' →
        embK 2 L y = embK 2 L' y' := by
    intro L L' _ _ hLL' y y' hy
    subst hLL'
    rw [Subtype.ext hy]
  have := finiteDimensional_adjoin 2 x
  have := finiteDimensional_adjoin 2 (algebraMap ℚ_[2] (PadicAlgCl 2) a * x)
  change embK 2 ℚ_[2]⟮algebraMap ℚ_[2] (PadicAlgCl 2) a * x⟯
      ⟨_, IntermediateField.mem_adjoin_simple_self ℚ_[2] _⟩ =
    algebraMap ℚ_[2] (BdR 2) a * embK 2 ℚ_[2]⟮x⟯ ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[2] x⟩
  rw [key _ _ hK _ (algebraMap ℚ_[2] ℚ_[2]⟮x⟯ a * ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[2] x⟩) rfl,
    map_mul, embK_algebraMap]

include hh hc hr hr' in
/-- **`rB(r') = ε c rB(r)`.** -/
theorem rB_root_twist :
    rB 2 (r' : PadicAlgCl 2) = algebraMap ℚ_[2] (BdR 2) (epsQ c hc r r' * ((c : ℤ_[2]) : ℚ_[2])) *
      rB 2 (r : PadicAlgCl 2) := by
  rw [coe_root_twist hh c hc hr hr']
  refine rB_algebraMap_mul (mul_ne_zero ?_ ?_)
  · rcases epsZ_cases hh c hc hr hr' with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [epsQ, he] <;> norm_num
  · exact fun h0 => c.ne_zero (PadicInt.ext h0)

include hh hh' hc hr hr' in
/-- **`Θ_{r'} ∘ (id ⊗ V₂(Ψ_c)) = c Θ_r`.** -/
theorem thetaR_tensorMap (y : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)) :
    thetaR hh' hr' (tensorMap (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h')) (V2Psi hh hh' c hc) y) =
      ((c : ℤ_[2]) : ℚ_[2]) • thetaR hh hr y := by
  have he : epsQ c hc r r' * epsQ c hc r r' = 1 := by
    rcases epsZ_cases hh c hc hr hr' with ⟨he, -⟩ | ⟨he, -⟩
    · exact epsQ_mul_self c hc (Or.inl he)
    · exact epsQ_mul_self c hc (Or.inr he)
  rw [thetaR_apply, thetaR_apply, lTensor_V2Phi_tensorMap hh hh' c hc hr hr', rB_root_twist hh c hc hr hr',
    mul_smul, algebraMap_smul, smul_comm (rB 2 (r : PadicAlgCl 2)) (epsQ c hc r r'), smul_smul,
    mul_comm (epsQ c hc r r') ((c : ℤ_[2]) : ℚ_[2]), mul_assoc, he, mul_one]

include hh hh' hc hr hr' in
/-- **`D_{r'} ∘ D_dR(V₂Ψ_c) = c D_r` on `Fil⁰`.** -/
theorem thetaFil0_mapFil0 (x : Fil (V2E (ellE ℓ h)) 0) :
    thetaFil0 hh' hr' (DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h')) (V2Psi hh hh' c hc)
      (V2Psi_equivariant hh hh' c hc) x) = ((c : ℤ_[2]) : ℚ_[2]) • thetaFil0 hh hr x :=
  Subtype.ext (Subtype.ext (thetaR_tensorMap hh hh' c hc hr hr' _))

end Transport

/-! ## The coordinate family and `hcoordnat` -/

section Family

variable {ℓ : ℕ}

/-- A chosen root `r_h ∈ ℚ̄` of `h`. -/
def rootFam (h : ℤ) : algebraicClosure ℚ (PadicAlgCl 2) := Classical.choose (exists_rootQ h)

theorem rootFam_sq (h : ℤ) :
    rootFam h ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ) :=
  Classical.choose_spec (exists_rootQ h)

variable (coord1 : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2])

/-- **`coord_h := coord₁ ∘ D_{r_h}`.** -/
def coordFam (h : ℤ) (hh : Odd h) : Fil (V2E (ellE ℓ h)) 0 →ₗ[ℚ_[2]] ℚ_[2] :=
  coord1 ∘ₗ thetaFil0 hh (rootFam_sq h)

/-- **`coord_h` has zero kernel when `coord₁` does.** -/
theorem ker_coordFam (hc1 : LinearMap.ker coord1 = ⊥) (h : ℤ) (hh : Odd h) :
    LinearMap.ker (coordFam coord1 h hh) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro m hm
  have h0 : thetaFil0 hh (rootFam_sq h) m = 0 := (LinearMap.ker_eq_bot'.mp hc1) _ hm
  exact thetaFil0_injective hh (rootFam_sq h) (h0.trans (map_zero _).symm)

/-- **`hcoordnat` for `coordFam`** (PROVED, `k = 1`): the exact binder of `hresNative`. -/
theorem hcoordnat_coordFam : ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
    (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])), ∃ k ∈ ({1, -1} : Set ℤ), ∀ x,
      coordFam coord1 h' hh' (DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h'))
        (V2Psi hh hh' c hc) (V2Psi_equivariant hh hh' c hc) x) =
        (((c ^ k : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * coordFam coord1 h hh x := by
  intro h h' hh hh' c hc
  refine ⟨1, Or.inl rfl, fun x => ?_⟩
  change coord1 (thetaFil0 hh' (rootFam_sq h') (DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h'))
      (V2Psi hh hh' c hc) (V2Psi_equivariant hh hh' c hc) x)) =
    (((c ^ (1 : ℤ) : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * coord1 (thetaFil0 hh (rootFam_sq h) x)
  have h3 := (congrArg coord1 (thetaFil0_mapFil0 hh hh' c hc (rootFam_sq h) (rootFam_sq h') x)).trans
    (map_smul coord1 _ _)
  have hc1 : (((c ^ (1 : ℤ) : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = ((c : ℤ_[2]) : ℚ_[2]) := by rw [zpow_one]
  exact h3.trans (congrArg (fun a : ℚ_[2] => a * coord1 (thetaFil0 hh (rootFam_sq h) x)) hc1.symm)

end Family

/-! ## `hres` for the native family with these coordinates -/

section Hres

attribute [local instance] hasExt_gp2 FinSys.md

variable {ℓ : ℕ} (hE : ∀ h : ℤ, Odd h → (ellE ℓ h).IsElliptic)
  (hfin : ∀ (h : ℤ) (_ : Odd h) (n : ℕ), Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
  (β : ∀ (h : ℤ) (hh : Odd h), (sysΩ2 (ellE ℓ h) (hfin h hh)).L ≃ₗ[ℤ_[2]] H1Z (T2E (ellE ℓ h)))
  {ψ : GK 2 ⊥ →* Multiplicative ℚ_[2]}
  (hK : ∀ (h : ℤ) (_ : Odd h), KatoFormulaInput ψ (V2E (ellE ℓ h)))
  (coord1 : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2]) (hc1 : LinearMap.ker coord1 = ⊥)
  (hP352 : ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
    y ∈ @KΩ2 (ellE ℓ h) (hE h hh) (hfin h hh) ↔ @ratV2 (ellE ℓ h) (hE h hh) (β h hh y) ∈ H1g (V2E (ellE ℓ h)))

/-- **T17 for the native family with `coord_h = coord₁ ∘ D_{r_h}`** (PROVED from `hβnat`). -/
theorem hresNative_coordFam
    (hβnat : ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
      (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      β h' hh' (twistLimEquiv hh hh' c hc (hfin h hh) (hfin h' hh') y) =
        H1Z.map (T := T2E (ellE ℓ h)) (T' := T2E (ellE ℓ h')) (T2Psi hh hh' c hc)
          (T2Psi_equivariant hh hh' c hc) (continuous_T2Psi hh hh' c hc) (β h hh y)) :
    ExpStarCurveIsoNaturalII5 hE
      (loc2V2Fam hE hfin β hK (coordFam coord1) (ker_coordFam coord1 hc1) hP352) :=
  hresNative hE hfin β hK (coordFam coord1) (ker_coordFam coord1 hc1) hP352 hβnat (hcoordnat_coordFam coord1)

end Hres

end ZInQ.Manuscript.RC.Even.ExpStar
