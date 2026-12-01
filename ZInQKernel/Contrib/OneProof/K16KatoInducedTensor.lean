import ZInQKernel.Contrib.OneProof.K16KatoCodPieces
import ZInQKernel.Contrib.OneProof.K16KatoArtinRep
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalContRat

/-!
# The induced representation as a tensor product: `V(f)(1) ⊗ W_m ≅ V_m`

`katoInducedTensor L m : katoVf1 L ⊗[ℚ₂] katoArtinRep m ≃ₗ[ℚ₂] katoH1locNatV L (toPNat' m)`, i.e.
`(ℚ₂ ⊗_{ℤ₂} L(1)) ⊗_{ℚ₂} ℚ₂[(ℤ/n)ˣ] ≅ ℚ₂ ⊗_{ℤ₂} (L(1) ⊗_{ℤ₂} ℤ₂[(ℤ/n)ˣ])` (`n = toPNat' m`), built from Mathlib's
`MonoidAlgebra.scalarTensorEquiv` and `AlgebraTensorModule.distribBaseChange`.

* `katoInducedTensor_tmul` (PROVED): `(q ⊗ l) ⊗ [a]c ↦ (q c) ⊗ (l ⊗ [a])`.
* `katoInducedTensor_equivariant` (PROVED): it intertwines `ρ_{V(f)(1)} ⊗ ρ_{W_m}` (lane (c)'s `[κσ]⁻¹`) with C2's
  `katoShapRho` (`ρ ⊗ [κσ]⁻¹`) — the `Ψ`/`hΨ` input of lane (a)'s `filZeroTensorEquiv` / `isDeRham_of_tensor`.
* `katoInducedTensor_mulG` (PROVED): `Ψ (v ⊗ [g] w) = ℚ₂ ⊗ (id ⊗ [g]) (Ψ (v ⊗ w))` — the `hcomm` input of
  `filZeroTensorMap_natural` at `f = [g]`, `F' = katoShapMulGQ g`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Contrib.PAdicHodge.ArtinDdR
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}

/-- The carrier of `katoArtinRep m` (by definition). -/
def katoArtinCarrier (m : ℕ) :
    katoArtinRep m ≃ₗ[ℚ_[2]] MonoidAlgebra ℚ_[2] (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ :=
  LinearEquiv.refl _ _

/-- The carrier of `katoH1locNatV L D` (by definition). -/
def katoH1locNatVCarrier (L : KatoLattice W) (D : ℕ+) :
    katoH1locNatV L D ≃ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ_[2]] katoShapT L.L D :=
  LinearEquiv.refl _ _

/-- `(ℚ₂ ⊗ L) ⊗_{ℚ₂} ℚ₂[G] ≅ ℚ₂ ⊗ (L ⊗ ℤ₂[G])`. -/
def katoInducedTensor₀ (L : KatoLattice W) (n : ℕ) :
    (ℚ_[2] ⊗[ℤ_[2]] L.L) ⊗[ℚ_[2]] MonoidAlgebra ℚ_[2] (ZMod n)ˣ ≃ₗ[ℚ_[2]]
      ℚ_[2] ⊗[ℤ_[2]] (L.L ⊗[ℤ_[2]] MonoidAlgebra ℤ_[2] (ZMod n)ˣ) :=
  (LinearEquiv.lTensor _ (MonoidAlgebra.scalarTensorEquiv ℤ_[2] (M := (ZMod n)ˣ) ℚ_[2]).symm.toLinearEquiv).trans
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ_[2] ℚ_[2] L.L
      (MonoidAlgebra ℤ_[2] (ZMod n)ˣ)).symm

theorem katoInducedTensor₀_tmul (L : KatoLattice W) (n : ℕ) (q : ℚ_[2]) (l : L.L) (a : (ZMod n)ˣ) (c : ℚ_[2]) :
    katoInducedTensor₀ L n ((q ⊗ₜ l) ⊗ₜ MonoidAlgebra.single a c) =
      (q * c) ⊗ₜ (l ⊗ₜ MonoidAlgebra.single a 1) := by
  simp only [katoInducedTensor₀, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    AlgEquiv.toLinearEquiv_apply, MonoidAlgebra.scalarTensorEquiv_symm_single,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]

/-- **`V(f)(1) ⊗ W_m ≅ V_m`.** -/
def katoInducedTensor (L : KatoLattice W) (m : ℕ) :
    katoVf1 L ⊗[ℚ_[2]] katoArtinRep m ≃ₗ[ℚ_[2]] katoH1locNatV L (Nat.toPNat' m) :=
  (TensorProduct.congr (katoVf1Carrier L) (katoArtinCarrier m)).trans
    ((katoInducedTensor₀ L _).trans (katoH1locNatVCarrier L _).symm)

theorem katoInducedTensor_tmul (L : KatoLattice W) (m : ℕ) (q : ℚ_[2]) (l : L.L)
    (a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) (c : ℚ_[2]) :
    katoH1locNatVCarrier L _ (katoInducedTensor L m
      ((katoVf1Carrier L).symm (q ⊗ₜ l) ⊗ₜ (katoArtinCarrier m).symm (MonoidAlgebra.single a c))) =
      (q * c) ⊗ₜ (l ⊗ₜ MonoidAlgebra.single a 1) :=
  katoInducedTensor₀_tmul L _ q l a c

/-- **`Ψ` is equivariant** (PROVED): `ρ_{V(f)(1)} ⊗ ρ_{W_m}` (with `[κσ]⁻¹`) goes to C2's `katoShapRho`. -/
theorem katoInducedTensor_equivariant (L : KatoLattice W) (m : ℕ) (g : GK 2 ⊥) (v : katoVf1 L)
    (w : katoArtinRep m) :
    katoInducedTensor L m ((katoVf1 L).ρ g v ⊗ₜ (katoArtinRep m).ρ g w) =
      (katoH1locNatV L (Nat.toPNat' m)).ρ g (katoInducedTensor L m (v ⊗ₜ w)) := by
  obtain ⟨v, rfl⟩ := (katoVf1Carrier L).symm.surjective v
  obtain ⟨w, rfl⟩ := (katoArtinCarrier m).symm.surjective w
  induction v using TensorProduct.inductionOn with
  | tmul q l =>
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | single a c =>
      apply (katoH1locNatVCarrier L _).injective
      change katoInducedTensor₀ L _ ((q ⊗ₜ katoL1Rep W L (katoLCIota (katoRGofGK g)) l) ⊗ₜ
          (MonoidAlgebra.of ℚ_[2] _ (katoArtinKappa m g)⁻¹ * MonoidAlgebra.single a c)) =
        (katoShapRho L.L (katoL1Rep W L) _ (katoLCIota (katoRGofGK g))).baseChange ℚ_[2]
          (katoInducedTensor₀ L _ ((q ⊗ₜ l) ⊗ₜ MonoidAlgebra.single a c))
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, katoInducedTensor₀_tmul,
        katoInducedTensor₀_tmul, LinearMap.baseChange_tmul]
      congr 1
      show _ = TensorProduct.map (katoL1Rep W L (katoLCIota (katoRGofGK g)))
        (katoShapGRMul _ (katoCycD _ (katoLCIota (katoRGofGK g)))⁻¹) (l ⊗ₜ MonoidAlgebra.single a 1)
      rw [TensorProduct.map_tmul]
      congr 1
      show _ = MonoidAlgebra.of ℤ_[2] _ (katoCycD _ (katoLCIota (katoRGofGK g)))⁻¹ * MonoidAlgebra.single a 1
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
      rfl
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

/-- `[g]` on `W_m`, as an endomorphism of the representation's carrier. -/
def katoArtinMulG (m : ℕ) (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) : katoArtinRep m →ₗ[ℚ_[2]] katoArtinRep m :=
  (katoArtinCarrier m).symm.toLinearMap ∘ₗ mulG ℚ_[2] _ g ∘ₗ (katoArtinCarrier m).toLinearMap

/-- **`Ψ` carries `[g]` on `W_m` to `ℚ₂ ⊗ (id ⊗ [g])`** (PROVED). -/
theorem katoInducedTensor_mulG (L : KatoLattice W) (m : ℕ) (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)
    (v : katoVf1 L) (w : katoArtinRep m) :
    katoShapMulGQ L (Nat.toPNat' m) g (katoInducedTensor L m (v ⊗ₜ w)) =
      katoInducedTensor L m (v ⊗ₜ katoArtinMulG m g w) := by
  obtain ⟨v, rfl⟩ := (katoVf1Carrier L).symm.surjective v
  obtain ⟨w, rfl⟩ := (katoArtinCarrier m).symm.surjective w
  induction v using TensorProduct.inductionOn with
  | tmul q l =>
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | single a c =>
      apply (katoH1locNatVCarrier L _).injective
      change (katoShapMulG L.L _ g).baseChange ℚ_[2]
          (katoInducedTensor₀ L _ ((q ⊗ₜ l) ⊗ₜ MonoidAlgebra.single a c)) =
        katoInducedTensor₀ L _ ((q ⊗ₜ l) ⊗ₜ (MonoidAlgebra.of ℚ_[2] _ g * MonoidAlgebra.single a c))
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, katoInducedTensor₀_tmul,
        katoInducedTensor₀_tmul, LinearMap.baseChange_tmul]
      congr 1
      show TensorProduct.map LinearMap.id (katoShapGRMul _ g) (l ⊗ₜ MonoidAlgebra.single a 1) = _
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      show MonoidAlgebra.of ℤ_[2] _ g * MonoidAlgebra.single a 1 = _
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

end ZInQ.Manuscript.RC.KatoSupport
