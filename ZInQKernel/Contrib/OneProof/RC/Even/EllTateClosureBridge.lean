import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule

/-!
# Transport of `E(ℚ̄)`, `E[2ⁿ]` and `T₂E` along an isomorphism of algebraic closures

For two fields `Q₁`, `Q₂` (characteristic `0`) and a `ℚ`-algebra isomorphism `ι : Q₁ ≃ₐ[ℚ] Q₂`:

* `ellPointsEquiv ι : E(Q₁) ≃+ E(Q₂)` (apply `ι` to the coordinates), equivariant for
  `σ₁ ∈ Gal(Q₁/ℚ)`, `σ₂ ∈ Gal(Q₂/ℚ)` with `σ₂ ∘ ι = ι ∘ σ₁` (`ellPointsEquiv_smul`);
* `ellTorsionEquiv ι n : E[2ⁿ](Q₁) ≃+ E[2ⁿ](Q₂)`, equivariant, and compatible with the Tate-module
  projections (`ellTateProj_ellTateEquiv`);
* `ellTateEquiv ι : T₂E(Q₁) ≃ₗ[ℤ₂] T₂E(Q₂)`, continuous in both directions
  (`continuous_ellTateEquiv`, `continuous_ellTateEquiv_symm`) and intertwining the Galois
  representations: `ellTateEquiv ι (ρ₁(σ₁) t) = ρ₂(σ₂) (ellTateEquiv ι t)`
  (`ellTateEquiv_ellTateRep`);
* `ellVEquiv ι : ℚ₂ ⊗ T₂E(Q₁) ≃ₗ[ℚ₂] ℚ₂ ⊗ T₂E(Q₂)`, equivariant (`ellVEquiv_baseChange`).

Local instances: none.
-/

open WeierstrassCurve
open scoped TensorProduct

namespace ZInQ.Manuscript.RC.Even

noncomputable section

variable (E : WeierstrassCurve ℚ) {Q₁ Q₂ : Type*} [Field Q₁] [CharZero Q₁] [DecidableEq Q₁]
  [Field Q₂] [CharZero Q₂] [DecidableEq Q₂]

theorem ellPoints_map_id (P : ellPoints E Q₁) :
    WeierstrassCurve.Affine.Point.map (W' := E) (AlgHom.id ℚ Q₁) P = P := by
  cases P <;> rfl

variable (ι : Q₁ ≃ₐ[ℚ] Q₂)

/-- `E(Q₁) ≃+ E(Q₂)`: apply `ι` to the coordinates. -/
def ellPointsEquiv : ellPoints E Q₁ ≃+ ellPoints E Q₂ where
  toFun := WeierstrassCurve.Affine.Point.map (W' := E) ι.toAlgHom
  invFun := WeierstrassCurve.Affine.Point.map (W' := E) ι.symm.toAlgHom
  left_inv P := by
    rw [WeierstrassCurve.Affine.Point.map_map,
      show ι.symm.toAlgHom.comp ι.toAlgHom = AlgHom.id ℚ Q₁ from
        AlgHom.ext fun x => ι.symm_apply_apply x,
      ellPoints_map_id]
  right_inv P := by
    rw [WeierstrassCurve.Affine.Point.map_map,
      show ι.toAlgHom.comp ι.symm.toAlgHom = AlgHom.id ℚ Q₂ from
        AlgHom.ext fun x => ι.apply_symm_apply x,
      ellPoints_map_id]
  map_add' := map_add _

theorem ellPointsEquiv_apply (P : ellPoints E Q₁) :
    ellPointsEquiv E ι P = WeierstrassCurve.Affine.Point.map (W' := E) ι.toAlgHom P :=
  rfl

variable {E ι}

/-- **Equivariance on points** (PROVED). -/
theorem ellPointsEquiv_smul {σ₁ : Gal(Q₁/ℚ)} {σ₂ : Gal(Q₂/ℚ)} (hσ : ∀ x, σ₂ (ι x) = ι (σ₁ x))
    (P : ellPoints E Q₁) : ellPointsEquiv E ι (σ₁ • P) = σ₂ • ellPointsEquiv E ι P := by
  rw [← ellPointMap_apply, ← ellPointMap_apply, ellPointsEquiv_apply, ellPointsEquiv_apply,
    ellPointMap, ellPointMap, WeierstrassCurve.Affine.Point.map_map,
    WeierstrassCurve.Affine.Point.map_map]
  have h : ι.toAlgHom.comp σ₁.toAlgHom = σ₂.toAlgHom.comp ι.toAlgHom :=
    AlgHom.ext fun x => (hσ x).symm
  rw [h]


variable (E ι)

theorem ellPointsEquiv_mem_ellTorsion (n : ℕ) {P : ellPoints E Q₁} (hP : P ∈ ellTorsion E Q₁ n) :
    ellPointsEquiv E ι P ∈ ellTorsion E Q₂ n := by
  rw [Submodule.mem_torsionBy_iff] at hP ⊢
  rw [← map_zsmul, hP, map_zero]

theorem ellPointsEquiv_symm_mem_ellTorsion (n : ℕ) {P : ellPoints E Q₂}
    (hP : P ∈ ellTorsion E Q₂ n) : (ellPointsEquiv E ι).symm P ∈ ellTorsion E Q₁ n := by
  rw [Submodule.mem_torsionBy_iff] at hP ⊢
  rw [← map_zsmul, hP, map_zero]

/-- `E[2ⁿ](Q₁) ≃+ E[2ⁿ](Q₂)`. -/
def ellTorsionEquiv (n : ℕ) : ellTorsion E Q₁ n ≃+ ellTorsion E Q₂ n where
  toFun P := ⟨ellPointsEquiv E ι P.1, ellPointsEquiv_mem_ellTorsion E ι n P.2⟩
  invFun P := ⟨(ellPointsEquiv E ι).symm P.1, ellPointsEquiv_symm_mem_ellTorsion E ι n P.2⟩
  left_inv P := Subtype.ext ((ellPointsEquiv E ι).symm_apply_apply P.1)
  right_inv P := Subtype.ext ((ellPointsEquiv E ι).apply_symm_apply P.1)
  map_add' P Q := Subtype.ext (map_add (ellPointsEquiv E ι) P.1 Q.1)

theorem coe_ellTorsionEquiv (n : ℕ) (P : ellTorsion E Q₁ n) :
    (ellTorsionEquiv E ι n P : ellPoints E Q₂) = ellPointsEquiv E ι P.1 :=
  rfl

variable {E ι}

/-- **Equivariance on `E[2ⁿ]`** (PROVED). -/
theorem ellTorsionEquiv_smul {σ₁ : Gal(Q₁/ℚ)} {σ₂ : Gal(Q₂/ℚ)} (hσ : ∀ x, σ₂ (ι x) = ι (σ₁ x))
    (n : ℕ) (P : ellTorsion E Q₁ n) :
    ellTorsionEquiv E ι n (σ₁ • P) = σ₂ • ellTorsionEquiv E ι n P :=
  Subtype.ext (ellPointsEquiv_smul hσ (P.1 : ellPoints E Q₁))

variable (E ι)

/-- `T₂E(Q₁) ≃ₗ[ℤ₂] T₂E(Q₂)`. -/
def ellTateEquiv : ellTate E Q₁ ≃ₗ[ℤ_[2]] ellTate E Q₂ :=
  LinearEquiv.ofLinearMap (TauCeti.TateModule.mapLinearMap (ellPointsEquiv E ι).toAddMonoidHom)
    (TauCeti.TateModule.mapLinearMap (ellPointsEquiv E ι).symm.toAddMonoidHom)
    (LinearMap.ext fun t => TauCeti.TateModule.ext fun n => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TauCeti.TateModule.mapLinearMap_apply,
        TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply])
    (LinearMap.ext fun t => TauCeti.TateModule.ext fun n => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TauCeti.TateModule.mapLinearMap_apply,
        TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply])

theorem ellTateEquiv_apply (t : ellTate E Q₁) :
    ellTateEquiv E ι t = TauCeti.TateModule.map (ellPointsEquiv E ι).toAddMonoidHom t := by
  rw [ellTateEquiv, LinearEquiv.coe_ofLinearMap, TauCeti.TateModule.mapLinearMap_apply]

theorem ellTateEquiv_symm_apply (t : ellTate E Q₂) :
    (ellTateEquiv E ι).symm t =
      TauCeti.TateModule.map (ellPointsEquiv E ι).symm.toAddMonoidHom t := by
  show TauCeti.TateModule.mapLinearMap (ellPointsEquiv E ι).symm.toAddMonoidHom t = _
  exact TauCeti.TateModule.mapLinearMap_apply _ _

/-- **Compatibility with the projections** (PROVED): the level-`n` component of
`ellTateEquiv ι t` is `ellTorsionEquiv ι n` of that of `t`. -/
theorem ellTateProj_ellTateEquiv (n : ℕ) (t : ellTate E Q₁) :
    ellTateProj E Q₂ n (ellTateEquiv E ι t) = ellTorsionEquiv E ι n (ellTateProj E Q₁ n t) :=
  Subtype.ext <| by
    rw [coe_ellTateProj, coe_ellTorsionEquiv, coe_ellTateProj, ellTateEquiv_apply,
      TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom]

theorem continuous_ellTateEquiv : Continuous (ellTateEquiv E ι) := by
  have h : (ellTateEquiv E ι : ellTate E Q₁ → ellTate E Q₂) =
      TauCeti.TateModule.map (ellPointsEquiv E ι).toAddMonoidHom :=
    funext fun t => ellTateEquiv_apply E ι t
  rw [h]
  exact TauCeti.TateModule.continuous_map _

theorem continuous_ellTateEquiv_symm : Continuous (ellTateEquiv E ι).symm := by
  have h : ((ellTateEquiv E ι).symm : ellTate E Q₂ → ellTate E Q₁) =
      TauCeti.TateModule.map (ellPointsEquiv E ι).symm.toAddMonoidHom :=
    funext fun t => ellTateEquiv_symm_apply E ι t
  rw [h]
  exact TauCeti.TateModule.continuous_map _

variable {E ι}

/-- **Equivariance on `T₂E`** (PROVED). -/
theorem ellTateEquiv_ellTateRep {σ₁ : Gal(Q₁/ℚ)} {σ₂ : Gal(Q₂/ℚ)}
    (hσ : ∀ x, σ₂ (ι x) = ι (σ₁ x)) (t : ellTate E Q₁) :
    ellTateEquiv E ι (ellTateRep E Q₁ σ₁ t) = ellTateRep E Q₂ σ₂ (ellTateEquiv E ι t) :=
  TauCeti.TateModule.ext fun n => Subtype.ext <| by
    rw [coe_proj_ellTateRep, ellTateEquiv_apply, ellTateEquiv_apply, TauCeti.TateModule.proj_map,
      TauCeti.TateModule.levelMap_apply, TauCeti.TateModule.proj_map,
      TauCeti.TateModule.levelMap_apply]
    simp only [AddEquiv.coe_toAddMonoidHom]
    rw [coe_proj_ellTateRep]
    exact ellPointsEquiv_smul hσ _


variable (E ι)

/-- `ℚ₂ ⊗ T₂E(Q₁) ≃ₗ[ℚ₂] ℚ₂ ⊗ T₂E(Q₂)`, the base change of `ellTateEquiv ι`. -/
def ellVEquiv : ℚ_[2] ⊗[ℤ_[2]] ellTate E Q₁ ≃ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ_[2]] ellTate E Q₂ :=
  LinearEquiv.baseChange ℤ_[2] ℚ_[2] _ _ (ellTateEquiv E ι)

theorem ellVEquiv_tmul (q : ℚ_[2]) (t : ellTate E Q₁) :
    ellVEquiv E ι (q ⊗ₜ t) = q ⊗ₜ ellTateEquiv E ι t :=
  rfl

variable {E ι}

/-- **Equivariance on `ℚ₂ ⊗ T₂E`** (PROVED). -/
theorem ellVEquiv_baseChange {σ₁ : Gal(Q₁/ℚ)} {σ₂ : Gal(Q₂/ℚ)} (hσ : ∀ x, σ₂ (ι x) = ι (σ₁ x))
    (x : ℚ_[2] ⊗[ℤ_[2]] ellTate E Q₁) :
    ellVEquiv E ι (LinearMap.baseChange ℚ_[2] (ellTateRep E Q₁ σ₁).toLinearMap x) =
      LinearMap.baseChange ℚ_[2] (ellTateRep E Q₂ σ₂).toLinearMap (ellVEquiv E ι x) := by
  induction x using TensorProduct.inductionOn with
  | tmul q t =>
    rw [LinearMap.baseChange_tmul, ellVEquiv_tmul, ellVEquiv_tmul, LinearMap.baseChange_tmul]
    exact congrArg (q ⊗ₜ ·) (ellTateEquiv_ellTateRep hσ t)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end

end ZInQ.Manuscript.RC.Even
