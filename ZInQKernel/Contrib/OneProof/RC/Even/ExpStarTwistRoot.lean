import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarCurveIsoNative

/-! # The twist by a root of `h`: `φ_r : E^h → E^1` on `T₂` and `V₂`, and the module topology of `T₂`

* `isModuleTopology_T2E`: the inverse-limit topology of `T₂(E)` is the `ℤ₂`-module topology (the coordinates
  of a basis are continuous, `continuous_tateBasis_coord`).
* For odd `h` and `r ∈ ℚ̄` with `r² = h`, `φ_r : E^h → E^1`, `(x, y) ↦ (x/h, y/(h r))`, is the scaling by `r⁻¹`
  over `ℚ̄` (`phiScaleQ`). For `σ ∈ G_{ℚ₂}`, `σ r = ± r` (`galRestrictQbar_root`); with `chiZ r σ = ±1`
  accordingly, `φ_r ∘ σ = chiZ r σ • (σ ∘ φ_r)` on points, on `T₂` (`T2Phi_twist`) and on `V₂` (`V2Phi_twist`). -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.G9.PkgI4 (GQp)
open scoped TensorProduct

attribute [local instance] decEqQ2bar v2Top v2_isModuleTopology v2_continuousSMul v2_isTopologicalAddGroup

/-! ## The module topology of `T₂(E)` -/

section ModuleTopology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The coordinates of `tateBasis E`, as a continuous linear equivalence `(Fin 2 → ℤ₂) ≃ T₂(E)`. -/
def tateCoordEquiv : (Fin 2 → ℤ_[2]) ≃L[ℤ_[2]] T2Carrier E where
  toLinearEquiv := (tateBasis E).equivFun.symm
  continuous_toFun := by
    have h : (fun x : Fin 2 → ℤ_[2] => (tateBasis E).equivFun.symm x) =
        fun x => ∑ i, x i • (tateBasis E) i := funext fun x => (tateBasis E).equivFun_symm_apply x
    change Continuous fun x : Fin 2 → ℤ_[2] => (tateBasis E).equivFun.symm x
    rw [h]
    exact continuous_finsetSum _ fun i _ => continuous_smul.comp ((continuous_apply i).prodMk continuous_const)
  continuous_invFun := continuous_pi fun i => continuous_tateBasis_coord E i

/-- **The inverse-limit topology of `T₂(E)` is the `ℤ₂`-module topology** (PROVED). -/
theorem isModuleTopology_T2E : IsModuleTopology ℤ_[2] (T2Carrier E) :=
  IsModuleTopology.iso (tateCoordEquiv E)

end ModuleTopology

/-! ## Points: the scaling commutes with `σ` up to the sign `σ u = ± u` -/

section PointSign

variable {E E' : WeierstrassCurve ℚ} {Qbar : Type} [Field Qbar] [CharZero Qbar] [DecidableEq Qbar] {u : Qbar}
  (hs : ScaleData (WeierstrassCurve.Affine.baseChange E Qbar) (WeierstrassCurve.Affine.baseChange E' Qbar) u)

/-- **If `σ u = -u`, the scaling map anticommutes with the point map of `σ`.** -/
theorem ScaleData.ptHom_ellPointMap_neg (σ : Gal(Qbar/ℚ)) (hσ : σ u = -u) (P : ellPoints E Qbar) :
    hs.ptHom (ellPointMap E Qbar σ P) = -ellPointMap E' Qbar σ (hs.ptHom P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show WeierstrassCurve.Affine.Point.some _ _ _ = -WeierstrassCurve.Affine.Point.some _ _ _
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    have hσ' : ∀ z : Qbar, (σ.toAlgHom : Qbar →ₐ[ℚ] Qbar) z = σ z := fun _ => rfl
    simp only [hσ', map_mul, map_pow, hσ, WeierstrassCurve.Affine.negY, hs.a₁', hs.a₃', zero_mul, sub_zero]
    constructor <;> ring

end PointSign

/-! ## The root `r` of `h` and `φ_r` -/

section Root

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ))

/-- A root of `h` in `ℚ̄` exists (`ℚ̄` is algebraically closed). -/
theorem exists_rootQ (h : ℤ) : ∃ r : algebraicClosure ℚ (PadicAlgCl 2),
    r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ) :=
  have : IsAlgClosed (algebraicClosure ℚ (PadicAlgCl 2)) := IsAlgClosure.isAlgClosed ℚ
  IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

include hh hr in
theorem rootQ_ne_zero : r ≠ 0 := by
  rintro rfl
  rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hr
  exact odd_ne_zero_rat hh hr

include hh hr in
/-- **`φ_r : E^h → E^1` over `ℚ̄`**, the scaling by `r⁻¹`. -/
theorem phiScaleQ : ScaleData (WeierstrassCurve.Affine.baseChange (ellE ℓ h) (algebraicClosure ℚ (PadicAlgCl 2)))
    (WeierstrassCurve.Affine.baseChange (ellE ℓ 1) (algebraicClosure ℚ (PadicAlgCl 2))) r⁻¹ :=
  scaleData_qtwist (Ecurve ℓ) (odd_ne_zero_rat hh) (odd_ne_zero_rat odd_one)
    (by rw [inv_pow, hr, Int.cast_one, map_one, one_div])

include hr in
/-- `σ r = ± r` for `σ ∈ G_{ℚ₂}` restricted to `ℚ̄`. -/
theorem galRestrictQbar_root (σ : GQp 2) :
    galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ r = r ∨ galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ r = -r := by
  have h1 : (galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ r) ^ 2 = r ^ 2 := by
    rw [← map_pow, hr, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h1

open Classical in
/-- **The sign `χ_r(σ) = ±1`** with `σ r = χ_r(σ) r`. -/
def chiZ (r : algebraicClosure ℚ (PadicAlgCl 2)) (σ : GQp 2) : ℤ_[2] :=
  if galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ r = r then 1 else -1

theorem chiZ_of_fix {σ : GQp 2} (hσ : galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ r = r) : chiZ r σ = 1 :=
  ite_eq_left hσ

include hh hr in
theorem chiZ_of_neg {σ : GQp 2} (hσ : galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ r = -r) : chiZ r σ = -1 := by
  refine ite_eq_right fun h1 => rootQ_ne_zero hh hr ?_
  rw [h1] at hσ
  exact self_eq_neg.mp hσ

theorem chiZ_mul_self (σ : GQp 2) : chiZ r σ * chiZ r σ = 1 := by
  unfold chiZ
  split_ifs <;> norm_num

/-- `χ_r(σ) ∈ ℚ₂`. -/
def chiQ (r : algebraicClosure ℚ (PadicAlgCl 2)) (σ : GQp 2) : ℚ_[2] := ((chiZ r σ : ℤ_[2]) : ℚ_[2])

theorem chiQ_mul_self (σ : GQp 2) : chiQ r σ * chiQ r σ = 1 := by
  rw [chiQ, ← PadicInt.coe_mul, chiZ_mul_self, PadicInt.coe_one]

include hh hr in
/-- **`σ r = χ_r(σ) r` in `ℚ̄₂`.** -/
theorem coe_root_smul (σ : GQp 2) :
    σ (r : PadicAlgCl 2) = algebraMap ℚ_[2] (PadicAlgCl 2) (chiQ r σ) * (r : PadicAlgCl 2) := by
  rw [← coe_galRestrictQbar_apply, chiQ]
  rcases galRestrictQbar_root hr σ with hσ | hσ
  · rw [chiZ_of_fix hσ, hσ, PadicInt.coe_one, map_one, one_mul]
  · rw [chiZ_of_neg hh hr hσ, hσ, PadicInt.coe_neg, PadicInt.coe_one, map_neg, map_one, neg_one_mul]
    rfl

end Root

/-! ## `φ_r` on `T₂` and `V₂` -/

section TwistPhi

/-- The Tate module of the negated homomorphism. -/
theorem tateModule_map_neg {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (x : TauCeti.TateModule 2 A) : TauCeti.TateModule.map (-f) x = -TauCeti.TateModule.map f x := by
  refine TauCeti.TateModule.ext fun n => ?_
  rw [TauCeti.TateModule.proj_map, map_neg, TauCeti.TateModule.proj_map]
  apply Subtype.ext
  rw [TauCeti.TateModule.levelMap_apply, AddMonoidHom.neg_apply]
  exact congrArg Neg.neg (TauCeti.TateModule.levelMap_apply f n _).symm

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ))

/-- **`T₂(φ_r) : T₂(E^h) → T₂(E^1)`.** -/
def T2Phi : T2Carrier (ellE ℓ h) →ₗ[ℤ_[2]] T2Carrier (ellE ℓ 1) :=
  TauCeti.TateModule.mapLinearMap (phiScaleQ hh hr).ptHom

theorem T2Phi_apply (t : T2Carrier (ellE ℓ h)) :
    T2Phi hh hr t = TauCeti.TateModule.map (phiScaleQ hh hr).ptHom t := rfl

theorem continuous_T2Phi : Continuous (T2Phi (ℓ := ℓ) hh hr) :=
  TauCeti.TateModule.continuous_map _

/-- **`T₂(φ_r) ∘ σ = χ_r(σ) · σ ∘ T₂(φ_r)`.** -/
theorem T2Phi_twist (g : ZInQ.Contrib.PAdicHodge.GK 2 ⊥) (t : T2Carrier (ellE ℓ h)) :
    T2Phi hh hr (tateRho (ellE ℓ h) g t) = chiZ r g • tateRho (ellE ℓ 1) g (T2Phi hh hr t) := by
  rw [tateRho_apply, tateRho_apply, ellTateRepRestrict_apply, ellTateRepRestrict_apply, ellTateRep_apply,
    ellTateRep_apply, T2Phi_apply, T2Phi_apply, TauCeti.TateModule.mapLinearMap_apply,
    TauCeti.TateModule.mapLinearMap_apply, ← AddMonoidHom.comp_apply (TauCeti.TateModule.map _),
    ← AddMonoidHom.comp_apply (TauCeti.TateModule.map _), ← TauCeti.TateModule.map_comp,
    ← TauCeti.TateModule.map_comp]
  rcases galRestrictQbar_root hr (g : GQp 2) with hσ | hσ
  · rw [chiZ_of_fix hσ, one_smul]
    congr 2
    exact AddMonoidHom.ext fun P =>
      (phiScaleQ hh hr).ptHom_ellPointMap _ (by rw [map_inv₀, hσ]) P
  · rw [chiZ_of_neg hh hr hσ, neg_one_smul]
    have hcomp : (phiScaleQ (ℓ := ℓ) hh hr).ptHom.comp
        (ellPointMap (ellE ℓ h) _ (galRestrictQbar ℚ_[2] (PadicAlgCl 2) (g : GQp 2))) =
        -((ellPointMap (ellE ℓ 1) _ (galRestrictQbar ℚ_[2] (PadicAlgCl 2) (g : GQp 2))).comp
          (phiScaleQ hh hr).ptHom) :=
      AddMonoidHom.ext fun P =>
        (phiScaleQ hh hr).ptHom_ellPointMap_neg _ (by rw [map_inv₀, hσ, inv_neg]) P
    rw [hcomp, tateModule_map_neg]

/-- **`V₂(φ_r) : V₂(E^h) → V₂(E^1)`**, the base change of `T₂(φ_r)`. -/
def V2Phi : V2Carrier (ellE ℓ h) →ₗ[ℚ_[2]] V2Carrier (ellE ℓ 1) :=
  (T2Phi hh hr).baseChange ℚ_[2]

theorem V2Phi_tmul (a : ℚ_[2]) (t : T2Carrier (ellE ℓ h)) :
    V2Phi hh hr (a ⊗ₜ t) = a ⊗ₜ T2Phi hh hr t := rfl

theorem continuous_V2Phi : Continuous (V2Phi (ℓ := ℓ) hh hr) :=
  IsModuleTopology.continuous_of_linearMap _

/-- **`V₂(φ_r) ∘ σ = χ_r(σ) · σ ∘ V₂(φ_r)`.** -/
theorem V2Phi_twist (g : ZInQ.Contrib.PAdicHodge.GK 2 ⊥) (v : V2Carrier (ellE ℓ h)) :
    V2Phi hh hr (v2Rho (ellE ℓ h) g v) = chiQ r g • v2Rho (ellE ℓ 1) g (V2Phi hh hr v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a t =>
    rw [v2Rho_tmul, V2Phi_tmul, V2Phi_tmul, v2Rho_tmul, T2Phi_twist, TensorProduct.tmul_smul]
    exact (algebraMap_smul ℚ_[2] (chiZ r g) _).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]

end TwistPhi

end ZInQ.Manuscript.RC.Even.ExpStar
