import ZInQKernel.Contrib.OneProof.K16KatoLvl0Dy
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalContRat

/-!
# The `χ`-part of the induced representation: `U_χ`, `pr_χ`, and the pin to `T₂E′(χ)`

For a lattice `L` of `W.V`, a level `D` and a character `ψ : (ℤ/D)ˣ → ℤˣ` (`χ = ψ ∘ κ_D`):

* `katoL1RepTw L D ψ`: `L(1)(χ)`, `σ ↦ χ(σ) · ρ_{L(1)}(σ)`; `katoVf1Twist L D ψ := katoRVV (katoL1RepTw L D ψ)`
  (`U_χ`, a `TopRep ℚ₂ (GK 2 ⊥)`).
* `katoChiProjT L D ψ : katoShapT L.L D →ₗ[ℤ₂] L.L`, `v ⊗ [a] ↦ ψ(a) v` (Kato's coefficient map without the curve
  identification); `katoPhiLat_eq_comp` (rfl): `katoPhiLat L cE idx ψ = katoTateIncl L cE idx ∘ katoChiProjT L D ψ`,
  so the levelwise `katoChiPartLvl0` factors through `katoChiProjT`.
* `katoChiProjT_equivariant` (PROVED): `katoShapRho → katoL1RepTw`.
* `katoChiProj L D ψ := ℚ₂ ⊗ katoChiProjT : katoH1locNatV L D →ₗ[ℚ₂] katoVf1Twist L D ψ` (`pr_χ`), equivariant and
  continuous (C2's `katoRVMap_equivariant` / `_continuous`).
* `katoVf1TwistTatePin L cE idx D ψ := ℚ₂ ⊗ katoTateIncl : U_χ →ₗ[ℚ₂] ℚ₂ ⊗ T₂E′(χ)`, equivariant and continuous
  (the curve identification of `katoChiPartLvl0`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Contrib.K16CoeffSheaf
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}

/-- **`L(1)(χ)`**: `σ ↦ ψ(κ_D σ) · ρ_{L(1)}(σ)`. -/
def katoL1RepTw (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (L.L →ₗ[ℤ_[2]] L.L) where
  toFun σ := ((ψ (katoCycD D σ) : ℤˣ) : ℤ) • katoL1Rep W L σ
  map_one' := by rw [map_one, map_one, map_one, Units.val_one, one_smul]
  map_mul' σ τ := by
    rw [map_mul, map_mul, map_mul, Units.val_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]

theorem katoL1RepTw_apply (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (v : L.L) : katoL1RepTw L D ψ σ v = ((ψ (katoCycD D σ) : ℤˣ) : ℤ) • katoL1Rep W L σ v :=
  rfl

/-- **Kato's coefficient map without the curve identification**: `v ⊗ [a] ↦ ψ(a) v`. -/
def katoChiProjT (L : KatoLattice W) (D : ℕ) (ψ : (ZMod D)ˣ →* ℤˣ) : katoShapT L.L D →ₗ[ℤ_[2]] L.L :=
  ↑(TensorProduct.rid ℤ_[2] L.L) ∘ₗ TensorProduct.map LinearMap.id (katoPsiLift ψ).toLinearMap

theorem katoChiProjT_tmul (L : KatoLattice W) (D : ℕ) (ψ : (ZMod D)ˣ →* ℤˣ) (v : L.L) (y : katoShapGR D) :
    katoChiProjT L D ψ (v ⊗ₜ y) = katoPsiLift ψ y • v := by
  rw [katoChiProjT, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul]

/-- **`Φ_ψ = ι ∘ katoChiProjT`** (by definition). -/
theorem katoPhiLat_eq_comp [E'.IsElliptic] (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, 2 ^ cE • v ∈ katoTateLat W) {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoPhiLat L cE idx ψ = katoTateIncl L cE idx ∘ₗ katoChiProjT L D ψ :=
  rfl

/-- **`pr_χ` is equivariant at the integral level** (PROVED). -/
theorem katoChiProjT_equivariant (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    KatoEquivariant (katoChiProjT L D ψ) (katoShapRho L.L (katoL1Rep W L) D) (katoL1RepTw L D ψ) := by
  refine ⟨fun σ t => ?_⟩
  induction t using TensorProduct.inductionOn with
  | tmul v y =>
    change katoChiProjT L D ψ (TensorProduct.map (katoL1Rep W L σ) (katoShapGRMul D (katoCycD D σ)⁻¹)
      (v ⊗ₜ y)) = katoL1RepTw L D ψ σ (katoChiProjT L D ψ (v ⊗ₜ y))
    rw [TensorProduct.map_tmul, katoChiProjT_tmul, katoChiProjT_tmul, katoL1RepTw_apply, map_smul]
    change katoPsiLift ψ (MonoidAlgebra.of ℤ_[2] _ (katoCycD D σ)⁻¹ * y) • _ = _
    rw [map_mul, katoPsiLift_of, map_inv, Int.units_inv_eq_self, mul_smul, ← Int.cast_smul_eq_zsmul ℤ_[2]]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **`U_χ`**: `ℚ₂ ⊗ L(1)(χ)` as a `TopRep ℚ₂ (GK 2 ⊥)`. -/
def katoVf1Twist (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) : TopRep.{0} ℚ_[2] (GK 2 ⊥) :=
  katoRVV (katoL1RepTw L D ψ)

/-- **`pr_χ : V_D → U_χ`**: `ℚ₂ ⊗ katoChiProjT`. -/
def katoChiProj (L : KatoLattice W) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoH1locNatV L D →ₗ[ℚ_[2]] katoVf1Twist L D ψ :=
  katoRVMap (katoShapRho L.L (katoL1Rep W L) D) (katoL1RepTw L D ψ) (katoChiProjT L D ψ)

theorem katoChiProj_equivariant (L : KatoLattice W) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) :
    ∀ g x, katoChiProj L D ψ ((katoH1locNatV L D).ρ g x) = (katoVf1Twist L D ψ).ρ g (katoChiProj L D ψ x) :=
  katoRVMap_equivariant _ _ (katoChiProjT_equivariant L D ψ)

theorem katoChiProj_continuous (L : KatoLattice W) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) :
    Continuous (katoChiProj L D ψ) :=
  katoRVMap_continuous _ _

end ZInQ.Manuscript.RC.KatoSupport
