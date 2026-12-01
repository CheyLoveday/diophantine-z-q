import ZInQKernel.Contrib.OneProof.K16KatoChiPart
import ZInQKernel.Contrib.OneProof.K16KatoLatticeBC

/-!
# The pin `U_χ ≅ ℚ₂ ⊗ T₂E′(χ)` (the curve identification of `katoChiPartLvl0`)

* `katoTateIncl_tw_equivariant`, `katoTateIncl_tw_equivariant_of` (PROVED): `ι` intertwines `L(1)(χ)` with
  `T₂E′(χ)` (`katoRTTwistRep E' χ`),
  `χ = ψ ∘ κ_D`.
* `katoVf1TwistTatePin L cE idx D ψ := ℚ₂ ⊗ ι : U_χ →ₗ[ℚ₂] ℚ₂ ⊗ T₂E′(χ)` (`katoTateTwV E' χ`), equivariant
  and continuous; its bijectivity and the isomorphism `katoVf1TwistTateEquiv` are in `K16KatoDeRhamPin`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Contrib.K16CoeffSheaf
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}

/-- **`ι` is equivariant for the twists** (PROVED). -/
theorem katoTateIncl_tw_equivariant (L : KatoLattice W) (cE : ℕ) (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W)
    (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    KatoEquivariant (katoTateIncl L cE idx) (katoL1RepTw L D ψ) (katoRTTwistRep E' (ψ.comp (katoCycD D))) := by
  refine ⟨fun σ v => ?_⟩
  rw [katoL1RepTw_apply, map_zsmul, katoTateIncl_equivariant]
  simp only [katoRTTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply, LinearMap.smul_apply,
    LinearEquiv.coe_coe]
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]]

/-- **`ι` is equivariant for the twists**, `χ`-form (PROVED): for any `χ` with `χ = ψ ∘ κ_D` pointwise. -/
theorem katoTateIncl_tw_equivariant_of (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    KatoEquivariant (katoTateIncl L cE idx) (katoL1RepTw L D ψ) (katoRTTwistRep E' χ) := by
  obtain rfl : χ = ψ.comp (katoCycD D) := MonoidHom.ext hψ
  exact katoTateIncl_tw_equivariant L cE idx D ψ

/-- `ℚ₂ ⊗ T₂E′(χ)` as a `TopRep ℚ₂ (GK 2 ⊥)`. -/
def katoTateTwV (E' : WeierstrassCurve ℚ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) :
    TopRep.{0} ℚ_[2] (GK 2 ⊥) :=
  katoRVV (katoRTTwistRep E' χ)

/-- **The pin** `U_χ → ℚ₂ ⊗ T₂E′(χ)`, `ℚ₂ ⊗ ι`. -/
def katoVf1TwistTatePin (L : KatoLattice W) (cE : ℕ) (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W)
    (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoVf1Twist L D ψ →ₗ[ℚ_[2]] katoTateTwV E' (ψ.comp (katoCycD D)) :=
  katoRVMap (katoL1RepTw L D ψ) (katoRTTwistRep E' (ψ.comp (katoCycD D))) (katoTateIncl L cE idx)

theorem katoVf1TwistTatePin_equivariant (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    ∀ g x, katoVf1TwistTatePin L cE idx D ψ ((katoVf1Twist L D ψ).ρ g x) =
      (katoTateTwV E' (ψ.comp (katoCycD D))).ρ g (katoVf1TwistTatePin L cE idx D ψ x) :=
  katoRVMap_equivariant _ _ (katoTateIncl_tw_equivariant L cE idx D ψ)

theorem katoVf1TwistTatePin_continuous (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    Continuous (katoVf1TwistTatePin L cE idx D ψ) :=
  katoRVMap_continuous _ _

end ZInQ.Manuscript.RC.KatoSupport
