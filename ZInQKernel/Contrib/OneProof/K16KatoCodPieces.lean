import ZInQKernel.Contrib.OneProof.K16KatoPeriodDatumDR
import ZInQKernel.Contrib.OneProof.K16KatoLatticeBC

/-!
# Pieces of the bridge's target identification: lattice transport of `Fil⁰ D_dR(V(f)(1))` and `cmpF` at a lattice

* `katoFilEquivOfEquiv e he i` (PROVED): an equivariant `ℚ₂`-linear isomorphism of representations induces
  `Fil V i ≃ₗ Fil W i` (P1's `DdR.mapFil` of `e` and of `e⁻¹`).
* `KatoLattice.baseChangeEquiv_rho` (PROVED): `ℚ₂ ⊗ L(1) ≅ W.V` carries `katoVf1 L`'s action to `κ · W.ρ`.
* `katoVf1Equiv L L'` (PROVED equivariant): `katoVf1 L ≃ₗ katoVf1 L'` through `W.V`; `katoFilVf1Equiv L L' i`.
* `KatoPeriodDatumDR.cmpFAt Pd L : ℚ₂ ⊗_ℚ Sf ≃ₗ Fil (katoVf1 L) 0` (Kato's comparison transported to any lattice).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

section Generic

variable {V W : TopRep.{0} ℚ_[2] (GK 2 ⊥)}

theorem katoTensorMap_symm_apply (e : V ≃ₗ[ℚ_[2]] W) (y : BdR 2 ⊗[ℚ_[2]] W) :
    tensorMap e.toLinearMap (tensorMap e.symm.toLinearMap y) = y := by
  induction y using TensorProduct.inductionOn with
  | tmul b w => rw [tensorMap_tmul, tensorMap_tmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem katoEquiv_symm_equivariant (e : V ≃ₗ[ℚ_[2]] W) (he : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) :
    ∀ g w, e.symm (W.ρ g w) = V.ρ g (e.symm w) := fun g w => by
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]

/-- **An equivariant isomorphism induces `Fil V i ≃ₗ Fil W i`** (PROVED). -/
def katoFilEquivOfEquiv (e : V ≃ₗ[ℚ_[2]] W) (he : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) (i : ℤ) :
    Fil V i ≃ₗ[ℚ_[2]] Fil W i :=
  LinearEquiv.ofLinearMap (DdR.mapFil e.toLinearMap he i)
    (DdR.mapFil e.symm.toLinearMap (katoEquiv_symm_equivariant e he) i)
    (LinearMap.ext fun _ => Subtype.ext (Subtype.ext (katoTensorMap_symm_apply e _)))
    (LinearMap.ext fun _ => Subtype.ext (Subtype.ext (katoTensorMap_symm_apply e.symm _)))

theorem katoFilEquivOfEquiv_apply (e : V ≃ₗ[ℚ_[2]] W) (he : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) (i : ℤ)
    (x : Fil V i) : katoFilEquivOfEquiv e he i x = DdR.mapFil e.toLinearMap he i x :=
  rfl

end Generic

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}

/-- The carrier of `katoVf1 L` is `ℚ₂ ⊗_{ℤ₂} L.L` (by definition). -/
def katoVf1Carrier (L : KatoLattice W) : katoVf1 L ≃ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ_[2]] L.L :=
  LinearEquiv.refl _ _

theorem katoVf1_ρ_tmul (L : KatoLattice W) (g : GK 2 ⊥) (q : ℚ_[2]) (l : L.L) :
    katoVf1Carrier L ((katoVf1 L).ρ g ((katoVf1Carrier L).symm (q ⊗ₜ l))) =
      q ⊗ₜ katoL1Rep W L (katoLCIota (katoRGofGK g)) l :=
  rfl

/-- **`ℚ₂ ⊗ L(1) ≅ W.V` carries `katoVf1 L`'s action to `κ · W.ρ`** (PROVED). -/
theorem KatoLattice.baseChangeEquiv_rho (L : KatoLattice W) (g : GK 2 ⊥) (y : katoVf1 L) :
    L.baseChangeEquiv (katoVf1Carrier L ((katoVf1 L).ρ g y)) =
      ((katoKappa (katoLCIota (katoRGofGK g)) : ℤ_[2]ˣ) : ℤ_[2]) •
        W.ρ (katoLCIota (katoRGofGK g)) (L.baseChangeEquiv (katoVf1Carrier L y)) := by
  obtain ⟨y, rfl⟩ := (katoVf1Carrier L).symm.surjective y
  rw [LinearEquiv.apply_symm_apply]
  induction y using TensorProduct.inductionOn with
  | tmul q l =>
    rw [katoVf1_ρ_tmul, KatoLattice.baseChangeEquiv_tmul, KatoLattice.baseChangeEquiv_tmul, map_smul,
      smul_comm]
    congr 1
  | add x y hx hy =>
    have e : (katoVf1Carrier L).symm (x + y) = (katoVf1Carrier L).symm x + (katoVf1Carrier L).symm y :=
      map_add _ x y
    rw [e, map_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]

/-- **`katoVf1 L ≃ₗ katoVf1 L'` through `W.V`.** -/
def katoVf1Equiv (L L' : KatoLattice W) : katoVf1 L ≃ₗ[ℚ_[2]] katoVf1 L' :=
  ((katoVf1Carrier L).trans L.baseChangeEquiv).trans ((katoVf1Carrier L').trans L'.baseChangeEquiv).symm

/-- It is equivariant (PROVED). -/
theorem katoVf1Equiv_equivariant (L L' : KatoLattice W) :
    ∀ g v, katoVf1Equiv L L' ((katoVf1 L).ρ g v) = (katoVf1 L').ρ g (katoVf1Equiv L L' v) := by
  intro g v
  have h : ∀ z, L'.baseChangeEquiv (katoVf1Carrier L' (((katoVf1Carrier L').trans L'.baseChangeEquiv).symm z)) = z :=
    fun z => ((katoVf1Carrier L').trans L'.baseChangeEquiv).apply_symm_apply z
  apply ((katoVf1Carrier L').trans L'.baseChangeEquiv).injective
  change L'.baseChangeEquiv (katoVf1Carrier L' (((katoVf1Carrier L').trans L'.baseChangeEquiv).symm
      (L.baseChangeEquiv (katoVf1Carrier L ((katoVf1 L).ρ g v))))) = L'.baseChangeEquiv (katoVf1Carrier L'
        ((katoVf1 L').ρ g (((katoVf1Carrier L').trans L'.baseChangeEquiv).symm
          (L.baseChangeEquiv (katoVf1Carrier L v)))))
  rw [h, KatoLattice.baseChangeEquiv_rho L, KatoLattice.baseChangeEquiv_rho L', h]

/-- `Fil (katoVf1 L) i ≃ₗ Fil (katoVf1 L') i`. -/
def katoFilVf1Equiv (L L' : KatoLattice W) (i : ℤ) : Fil (katoVf1 L) i ≃ₗ[ℚ_[2]] Fil (katoVf1 L') i :=
  katoFilEquivOfEquiv (katoVf1Equiv L L') (katoVf1Equiv_equivariant L L') i

/-- **Kato's comparison at a lattice**: `ℚ₂ ⊗_ℚ Sf ≃ₗ Fil⁰ D_dR(katoVf1 L)`. -/
def KatoPeriodDatumDR.cmpFAt (Pd : KatoPeriodDatumDR W) (L : KatoLattice W) :
    TensorProduct ℚ ℚ_[2] Pd.Sf ≃ₗ[ℚ_[2]] Fil (katoVf1 L) 0 :=
  Pd.cmpF.trans (katoFilVf1Equiv Pd.L₀ L 0)

end ZInQ.Manuscript.RC.KatoSupport
