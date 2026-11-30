import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalContTate
import ZInQKernel.Contrib.OneProof.K16KatoSpAct
import ZInQKernel.Contrib.PAdicHodge.ContH1

/-! # Kato's local `H¹` at `2` as continuous `H¹` of the rational representation

`G₂ = Gal(Ω₂/ℚ₂)` (`katoLCOmega2 = AlgebraicClosure ℚ₂`) is the group `GQp 2` of the local `p`-adic Hodge
interface, and `G_{ℚ₂} = GK 2 ⊥` is all of it (`IntermediateField.fixingSubgroup_bot`); the identification is the
identity (`katoRGtoGK`, `katoRGofGK`). For a finite free `ℤ₂`-module `T` with a `KatoContinuous` action `ρ` of
`Gal(ℚ̄/ℚ)`, restricted to `G₂` through `katoLCIota`:

* `katoRTT ρ`: `T` as a topological `ℤ₂`-representation of `GK 2 ⊥` (module topology);
* `katoRH1Transport ρ hact hc : H¹(G₂, T) ≃+ H1Z (katoRTT ρ)` (TauCeti's explicit model to the interface's);
* `katoRPhi ρ hc : lim_k H¹(Spec ℚ₂, (Res_ι (T/2^k T))~) ≃ₗ[ℤ₂] H1Z (katoRTT ρ)`, `katoRPhi_map`: it carries the
  map induced by an equivariant `u : T → T` to `H1Z.map u`;
* `katoRVV ρ`: `V = ℚ₂ ⊗_{ℤ₂} T` as a topological `ℚ₂`-representation of `GK 2 ⊥`, with `katoRVV_isContAct` and
  `katoRVV_t2Space`; `katoRι ρ : T → V`, `t ↦ 1 ⊗ t`, an open embedding with `V = ⋃ 2^{-n} ι(T)`;
* **`katoRCont ρ hc : ℚ₂ ⊗_{ℤ₂} lim_k H¹(Spec ℚ₂, (Res_ι (T/2^k T))~) ≃ₗ[ℚ₂] H1 (katoRVV ρ)`**, through the
  integral classes (`rat`): their kernel is torsion and they span after inverting `2`; `katoRCont_tmul`.

For `T = katoShapT L.L D` (`katoShapT_free`, `katoShapT_finite`) this gives **`katoH1locNatLCont L D :
katoH1locNatL L D ≃ₗ[ℚ₂] H1 (katoH1locNatV L D)`**, and `katoLocAct_cont`: the node's action `katoLocAct L D g` is
`H1.map` of `katoShapMulGQ L D g = ℚ₂ ⊗ (id ⊗ [g])`. -/

open CategoryTheory TauCeti.ContCohomology ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.Tate22 IsLocalRing
open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleFieldGalois ZInQ.Manuscript.RC.Even.AppE

section Group

/-- `Gal(Ω₂/ℚ₂) → GK 2 ⊥`: every element fixes `ℚ₂`. -/
def katoRGtoGK : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* GK 2 ⊥ where
  toFun σ := ⟨σ, by
    rw [show GK 2 ⊥ = ⊤ from IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `GK 2 ⊥ → Gal(Ω₂/ℚ₂)`, the inclusion. -/
abbrev katoRGofGK : GK 2 ⊥ →* (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) := (GK 2 ⊥).subtype

theorem katoRGtoGK_continuous : Continuous katoRGtoGK := continuous_id.subtype_mk _

theorem katoRGofGK_continuous : Continuous katoRGofGK := continuous_subtype_val

theorem katoRGofGK_toGK (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) : katoRGofGK (katoRGtoGK σ) = σ := rfl

theorem katoRGtoGK_ofGK (g : GK 2 ⊥) : katoRGtoGK (katoRGofGK g) = g := rfl

end Group

attribute [local instance] katoLTLevelAddCommGroup katoLTLevelTop katoLTLevelAction katoLTLevel_discreteTopology
  katoLTLevel_isTopologicalAddGroup katoLTLevel_continuousSMul katoLT_isTopologicalAddGroup
  IsModuleTopology.toContinuousSMul

section Integral

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
  [TopologicalSpace T] [IsModuleTopology ℤ_[2] T]

/-- The action of `GK 2 ⊥` on `T` through `ρ ∘ ι`, by continuous linear maps. -/
def katoRTρ : ContRepresentation ℤ_[2] (GK 2 ⊥) T :=
  .ofMonoidHom
    { toFun g := ⟨ρ (katoLCIota (katoRGofGK g)), IsModuleTopology.continuous_of_linearMap _⟩
      map_one' := ContinuousLinearMap.ext fun x => by
        change ρ (katoLCIota (katoRGofGK 1)) x = x
        rw [map_one, map_one, map_one, Module.End.one_apply]
      map_mul' g h := ContinuousLinearMap.ext fun x => by
        change ρ (katoLCIota (katoRGofGK (g * h))) x = ρ (katoLCIota (katoRGofGK g)) (ρ (katoLCIota (katoRGofGK h)) x)
        rw [map_mul, map_mul, map_mul, Module.End.mul_apply] }

/-- **`T` as a topological `ℤ₂`-representation of `GK 2 ⊥`.** -/
abbrev katoRTT : TopRep.{0} ℤ_[2] (GK 2 ⊥) := TopRep.of (katoRTρ ρ)

theorem katoRTT_ρ (g : GK 2 ⊥) (x : T) : (katoRTT ρ).ρ g x = ρ (katoLCIota (katoRGofGK g)) x := rfl

variable [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)

include hact

/-- Explicit cocycles of `G₂` as interface cocycles of `GK 2 ⊥`. -/
def katoRZ1toR : TauCeti.ContCohomology.Z1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T ≃+ Z1R (katoRTT ρ) where
  toFun c := ⟨fun g => (c : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) → T) (katoRGofGK g),
    (TauCeti.ContCohomology.mem_Z1_iff.1 c.2).1.comp katoRGofGK_continuous, fun g h => by
      have h1 := (TauCeti.ContCohomology.mem_Z1_iff.1 c.2).2 (katoRGofGK g) (katoRGofGK h)
      change (c : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) → T) (katoRGofGK g * katoRGofGK h) = _
      rw [h1, add_comm, hact]
      rfl⟩
  invFun c := ⟨fun σ => (c : GK 2 ⊥ → T) (katoRGtoGK σ), TauCeti.ContCohomology.mem_Z1_iff.2
    ⟨c.2.1.comp katoRGtoGK_continuous, fun σ τ => by
      have h1 := c.2.2 (katoRGtoGK σ) (katoRGtoGK τ)
      change (c : GK 2 ⊥ → T) (katoRGtoGK σ * katoRGtoGK τ) = _
      rw [h1, add_comm, hact]
      rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem katoRZ1toR_apply (c : TauCeti.ContCohomology.Z1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T) (g : GK 2 ⊥) :
    ((katoRZ1toR ρ hact c : Z1R (katoRTT ρ)) : GK 2 ⊥ → T) g =
      (c : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) → T) (katoRGofGK g) :=
  rfl

theorem katoRZ1toR_B1 :
    ((TauCeti.ContCohomology.B1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T).addSubgroupOf
      (TauCeti.ContCohomology.Z1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T)).map (katoRZ1toR ρ hact).toAddMonoidHom =
      (B1R (katoRTT ρ)).toAddSubgroup := by
  ext c
  rw [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨c', hc', rfl⟩
    rw [AddSubgroup.mem_addSubgroupOf] at hc'
    obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 hc'
    exact ⟨m, fun g => by
      change (c' : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) → T) (katoRGofGK g) = _
      rw [← hm, TauCeti.ContCohomology.d0_apply, hact]
      rfl⟩
  · rintro ⟨v, hv⟩
    refine ⟨(katoRZ1toR ρ hact).symm c, ?_, (katoRZ1toR ρ hact).apply_symm_apply c⟩
    rw [AddSubgroup.mem_addSubgroupOf]
    refine AddMonoidHom.mem_range.2 ⟨v, funext fun σ => ?_⟩
    rw [TauCeti.ContCohomology.d0_apply, hact]
    exact (hv (katoRGtoGK σ)).symm

variable [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]

/-- **The explicit `H¹(G₂, T)` is the interface's `H1Z`.** -/
def katoRH1Transport : TauCeti.ContCohomology.H1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T ≃+ H1Z (katoRTT ρ) :=
  QuotientAddGroup.congr _ (B1R (katoRTT ρ)).toAddSubgroup (katoRZ1toR ρ hact) (katoRZ1toR_B1 ρ hact)

theorem katoRH1Transport_symm_mk (c : Z1R (katoRTT ρ)) :
    (katoRH1Transport ρ hact).symm (Submodule.Quotient.mk c : H1Z (katoRTT ρ)) =
      (((katoRZ1toR ρ hact).symm c : TauCeti.ContCohomology.Z1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T) :
        TauCeti.ContCohomology.H1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T) :=
  rfl

variable [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]

/-- The `k`-th reduction of a class of `H1Z`, in the explicit model. -/
def katoRRed (k : ℕ) : H1Z (katoRTT ρ) →+ TauCeti.ContCohomology.H1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
    (katoLTLevel ρ hc k) :=
  (explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T (katoLTPi ρ hc hact k)
    (tate22_continuous_of_free (katoLTPi_ker ρ hc hact) k)).comp
    (katoRH1Transport ρ hact).symm.toAddMonoidHom

/-- **A class of `H1Z` is determined by its reductions** (Tate (2.2)). -/
theorem katoRRed_injective {z z' : H1Z (katoRTT ρ)} (h : ∀ k, katoRRed ρ hc hact k z = katoRRed ρ hc hact k z') :
    z = z' := by
  apply (katoRH1Transport ρ hact).symm.injective
  apply (tate22H1FreeCont (π := katoLTPi ρ hc hact) (katoLTPi_trans ρ hc hact)
    (katoLTPi_surjective ρ hc hact) (katoLTPi_ker ρ hc hact) (katoLTLevel_finite ρ hc)).injective
  refine Subtype.ext (funext fun k => ?_)
  rw [tate22H1FreeCont_apply, tate22H1FreeCont_apply]
  exact congrArg _ (h k)

theorem katoRRed_smul (a : ℤ_[2]) (z : H1Z (katoRTT ρ)) (k : ℕ) :
    katoRRed ρ hc hact k (a • z) = katoV k a • katoRRed ρ hc hact k z := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    rw [← Submodule.Quotient.mk_smul]
    unfold katoRRed
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change explicitCoeff1 _ T _ _ ((katoRH1Transport ρ hact).symm _) =
      katoV k a • explicitCoeff1 _ T _ _ ((katoRH1Transport ρ hact).symm _)
    rw [katoRH1Transport_symm_mk, katoRH1Transport_symm_mk, explicitCoeff1_mk, explicitCoeff1_mk,
      ← QuotientAddGroup.mk_nsmul]
    congr 1
    refine Subtype.ext (funext fun σ => ?_)
    change katoNATMk T ρ k (a • (c : GK 2 ⊥ → T) (katoRGtoGK σ)) =
      katoV k a • katoNATMk T ρ k ((c : GK 2 ⊥ → T) (katoRGtoGK σ))
    change (Submodule.Quotient.mk _ : T ⧸ katoNATPow T k) = katoV k a • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← Nat.cast_smul_eq_nsmul ℤ_[2], ← sub_smul]
    have hmem : a - ((katoV k a : ℕ) : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow k) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, katoV_cast, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
    obtain ⟨d, hd⟩ := hmem
    rw [hd, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- **The integral comparison** `lim_k H¹(Spec ℚ₂, (Res_ι (T/2^k T))~) ≃+ H1Z (katoRTT ρ)`. -/
def katoRPhiAdd : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc) ≃+ H1Z (katoRTT ρ) :=
  (katoLocLimH1Equiv ρ hc hact).trans (katoRH1Transport ρ hact)

theorem katoRRed_phi (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) (k : ℕ) :
    katoRRed ρ hc hact k (katoRPhiAdd ρ hc hact x) =
      explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T (katoLTPi ρ hc hact k)
        (tate22_continuous_of_free (katoLTPi_ker ρ hc hact) k) (katoLocLimH1Equiv ρ hc hact x) := by
  unfold katoRRed katoRPhiAdd
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

/-- **The integral comparison is `ℤ₂`-linear.** -/
def katoRPhi : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc) ≃ₗ[ℤ_[2]]
    H1Z (katoRTT ρ) :=
  (katoRPhiAdd ρ hc hact).toLinearEquiv fun a x => katoRRed_injective ρ hc hact fun k => by
    rw [katoRRed_smul, katoRRed_phi, katoRRed_phi, katoLocLimH1Equiv_smul]

theorem katoRPhi_apply (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) :
    katoRPhi ρ hc hact x = katoRH1Transport ρ hact (katoLocLimH1Equiv ρ hc hact x) :=
  rfl


end Integral

section Map

/-! ### Maps of lattices

A `Gal(ℚ̄/ℚ)`-equivariant `ℤ₂`-linear `u : T → T'` between two lattices, each with its own action, continuity
datum and levels: the comparison carries the induced map of the limits to `H1Z.map u`. -/

variable {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
  (ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')) (hc' : KatoContinuous T' ρ')
  {u : T →ₗ[ℤ_[2]] T'}

theorem katoRTT_equivariant [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] [TopologicalSpace T']
    [IsModuleTopology ℤ_[2] T'] (hu : KatoEquivariant u ρ ρ') (g : GK 2 ⊥) (t : T) :
    u ((katoRTT ρ).ρ g t) = (katoRTT ρ').ρ g (u t) :=
  hu.comm _ t

/-- `u` on the `k`-th levels, as a map of discrete `G₂`-modules. -/
def katoRLevelMap (hu : KatoEquivariant u ρ ρ') (k : ℕ) :
    katoLTLevel ρ hc k →+[katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2] katoLTLevel ρ' hc' k where
  toFun := discModCarrierMap (katoLCResDecomp.map (katoNATAHom hc hc' hu k))
  map_smul' := discModCarrierMap_smul (katoLCResDecomp.map (katoNATAHom hc hc' hu k))
  map_zero' := map_zero (discModCarrierMap (katoLCResDecomp.map (katoNATAHom hc hc' hu k)))
  map_add' := map_add (discModCarrierMap (katoLCResDecomp.map (katoNATAHom hc hc' hu k)))

variable [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  [TopologicalSpace T'] [IsModuleTopology ℤ_[2] T'] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T']
  (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T'), σ • x = ρ' (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T'] [Module.Free ℤ_[2] T'] [Module.Finite ℤ_[2] T']

theorem katoRRed_map (hu : KatoEquivariant u ρ ρ') (z : H1Z (katoRTT ρ)) (k : ℕ) :
    katoRRed ρ' hc' hact' k
        (H1Z.map (T := katoRTT ρ) (T' := katoRTT ρ') u (katoRTT_equivariant ρ ρ' hu)
          (IsModuleTopology.continuous_of_linearMap u) z) =
      explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k) (katoRLevelMap ρ hc ρ' hc' hu k)
        continuous_of_discreteTopology (katoRRed ρ hc hact k z) := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    unfold katoRRed
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change explicitCoeff1 _ T' _ _ ((katoRH1Transport ρ' hact').symm (Submodule.Quotient.mk _)) =
      explicitCoeff1 _ _ _ _ (explicitCoeff1 _ T _ _ ((katoRH1Transport ρ hact).symm (Submodule.Quotient.mk c)))
    rw [katoRH1Transport_symm_mk, katoRH1Transport_symm_mk, explicitCoeff1_mk, explicitCoeff1_mk, explicitCoeff1_mk]
    rfl

/-- **The integral comparison carries the map induced by `u` to `H1Z.map u`** (cross-lattice). -/
theorem katoRPhi_map (hu : KatoEquivariant u ρ ρ')
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) :
    katoRPhi ρ' hc' hact' (katoLocLimMap (katoNATAHom hc hc' hu) (katoNATAHom_comm hc hc' hu) x) =
      H1Z.map (T := katoRTT ρ) (T' := katoRTT ρ') u (katoRTT_equivariant ρ ρ' hu)
        (IsModuleTopology.continuous_of_linearMap u) (katoRPhi ρ hc hact x) :=
  katoRRed_injective ρ' hc' hact' fun k => by
    change katoRRed ρ' hc' hact' k (katoRPhiAdd ρ' hc' hact' _) =
      katoRRed ρ' hc' hact' k (H1Z.map u _ _ (katoRPhiAdd ρ hc hact x))
    rw [katoRRed_map ρ hc ρ' hc' hact hact' hu, katoRRed_phi, katoRRed_phi]
    apply (explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ' hc' k)).injective
    rw [katoLocLimH1Equiv_layer, ← explicitH1AddEquivContinuousCohomology_coeffMap, katoLocLimH1Equiv_layer,
      katoLocLimMap_apply]
    exact katoKLHqContEquiv_natural 1 (katoLCResDecomp.map (katoNATAHom hc hc' hu k)) _

end Map

section Rational

theorem katoR_exists_pow_mul (x : ℚ_[2]) : ∃ (n : ℕ) (y : ℤ_[2]), ((2 : ℕ) : ℚ_[2]) ^ n * x = y := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[2]) x
  have hs : (s : ℤ_[2]) ≠ 0 := nonZeroDivisors.ne_zero s.2
  refine ⟨(s : ℤ_[2]).valuation, a * ↑(PadicInt.unitCoeff hs)⁻¹, ?_⟩
  have h1 := PadicInt.unitCoeff_spec hs
  have hu : ((PadicInt.unitCoeff hs : ℤ_[2]) : ℚ_[2]) * ((↑(PadicInt.unitCoeff hs)⁻¹ : ℤ_[2]) : ℚ_[2]) = 1 := by
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
  change x * algebraMap ℤ_[2] ℚ_[2] (s : ℤ_[2]) = algebraMap ℤ_[2] ℚ_[2] a at h
  rw [PadicInt.algebraMap_apply, PadicInt.algebraMap_apply, h1, PadicInt.coe_mul, PadicInt.coe_pow,
    PadicInt.coe_natCast] at h
  rw [PadicInt.coe_mul]
  linear_combination ((↑(PadicInt.unitCoeff hs)⁻¹ : ℤ_[2]) : ℚ_[2]) * h -
    (((2 : ℕ) : ℚ_[2]) ^ (s : ℤ_[2]).valuation * x) * hu

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
  [TopologicalSpace T] [IsModuleTopology ℤ_[2] T]

/-- The module topology on `V = ℚ₂ ⊗_{ℤ₂} T` (a definition, used locally). -/
abbrev katoRVTop : TopologicalSpace (ℚ_[2] ⊗[ℤ_[2]] T) := moduleTopology ℚ_[2] _

attribute [local instance] katoRVTop

omit [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] in
theorem katoRV_isModuleTopology : IsModuleTopology ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] T) := ⟨rfl⟩

attribute [local instance] katoRV_isModuleTopology

omit [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] in
theorem katoRV_isTopologicalAddGroup : IsTopologicalAddGroup (ℚ_[2] ⊗[ℤ_[2]] T) :=
  IsModuleTopology.isTopologicalAddGroup ℚ_[2] _

attribute [local instance] katoRV_isTopologicalAddGroup

/-- The action of `GK 2 ⊥` on `V = ℚ₂ ⊗ T`, `σ ↦ ℚ₂ ⊗ ρ(ι σ)`. -/
def katoRVρ : ContRepresentation ℚ_[2] (GK 2 ⊥) (ℚ_[2] ⊗[ℤ_[2]] T) :=
  .ofMonoidHom
    { toFun g := ⟨(ρ (katoLCIota (katoRGofGK g))).baseChange ℚ_[2], IsModuleTopology.continuous_of_linearMap _⟩
      map_one' := ContinuousLinearMap.ext fun x => by
        change ((ρ (katoLCIota (katoRGofGK 1))).baseChange ℚ_[2]) x = x
        rw [map_one, map_one, map_one, Module.End.one_eq_id, LinearMap.baseChange_id, LinearMap.id_apply]
      map_mul' g h := ContinuousLinearMap.ext fun x => by
        change ((ρ (katoLCIota (katoRGofGK (g * h)))).baseChange ℚ_[2]) x =
          ((ρ (katoLCIota (katoRGofGK g))).baseChange ℚ_[2]) (((ρ (katoLCIota (katoRGofGK h))).baseChange ℚ_[2]) x)
        rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, LinearMap.baseChange_comp, LinearMap.comp_apply] }

/-- **`V = ℚ₂ ⊗_{ℤ₂} T` as a topological `ℚ₂`-representation of `GK 2 ⊥`.** -/
abbrev katoRVV : TopRep.{0} ℚ_[2] (GK 2 ⊥) := TopRep.of (katoRVρ ρ)

omit [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] in
theorem katoRVV_ρ (g : GK 2 ⊥) (x : ℚ_[2] ⊗[ℤ_[2]] T) :
    (katoRVV ρ).ρ g x = (ρ (katoLCIota (katoRGofGK g))).baseChange ℚ_[2] x :=
  rfl

/-- `ι : T → V`, `t ↦ 1 ⊗ t`. -/
def katoRι : katoRTT ρ →+ katoRVV ρ := (TensorProduct.mk ℤ_[2] ℚ_[2] T 1).toAddMonoidHom

theorem katoRι_apply (t : T) : katoRι ρ t = (1 : ℚ_[2]) ⊗ₜ t := rfl

theorem katoRι_smul (c : ℤ_[2]) (t : T) : katoRι ρ (c • t) = (c : ℚ_[2]) • katoRι ρ t := by
  rw [katoRι_apply, katoRι_apply, TensorProduct.tmul_smul, ← PadicInt.algebraMap_apply, algebraMap_smul]

theorem katoRι_equivariant (g : GK 2 ⊥) (t : T) : katoRι ρ ((katoRTT ρ).ρ g t) = (katoRVV ρ).ρ g (katoRι ρ t) :=
  (LinearMap.baseChange_tmul _ _ _).symm

variable [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]

/-- Coordinates on `T` in a chosen basis, as a homeomorphism. -/
def katoReT : T ≃L[ℤ_[2]] (Module.Free.ChooseBasisIndex ℤ_[2] T → ℤ_[2]) :=
  { (Module.Free.chooseBasis ℤ_[2] T).equivFun with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap (Module.Free.chooseBasis ℤ_[2] T).equivFun.toLinearMap
    continuous_invFun :=
      IsModuleTopology.continuous_of_linearMap (Module.Free.chooseBasis ℤ_[2] T).equivFun.symm.toLinearMap }

/-- The same coordinates on `V`, as a homeomorphism. -/
def katoReV : (ℚ_[2] ⊗[ℤ_[2]] T) ≃L[ℚ_[2]] (Module.Free.ChooseBasisIndex ℤ_[2] T → ℚ_[2]) :=
  { ((Module.Free.chooseBasis ℤ_[2] T).baseChange ℚ_[2]).equivFun with
    continuous_toFun :=
      IsModuleTopology.continuous_of_linearMap ((Module.Free.chooseBasis ℤ_[2] T).baseChange ℚ_[2]).equivFun.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap
      ((Module.Free.chooseBasis ℤ_[2] T).baseChange ℚ_[2]).equivFun.symm.toLinearMap }

theorem katoReV_ι (t : T) (i : Module.Free.ChooseBasisIndex ℤ_[2] T) :
    katoReV (katoRι ρ t) i = ((katoReT t i : ℤ_[2]) : ℚ_[2]) := by
  change ((Module.Free.chooseBasis ℤ_[2] T).baseChange ℚ_[2]).equivFun ((1 : ℚ_[2]) ⊗ₜ t) i =
    (((Module.Free.chooseBasis ℤ_[2] T).equivFun t i : ℤ_[2]) : ℚ_[2])
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def,
    mul_one, PadicInt.algebraMap_apply]

theorem katoRι_eq : (katoRι ρ : T → ℚ_[2] ⊗[ℤ_[2]] T) =
    katoReV.symm ∘ Pi.map (fun _ (c : ℤ_[2]) => (c : ℚ_[2])) ∘ katoReT := by
  funext t
  apply katoReV.injective
  rw [Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  funext i
  rw [katoReV_ι]
  rfl

/-- **`ι` is an open embedding.** -/
theorem katoRι_isOpenEmbedding : Topology.IsOpenEmbedding (katoRι ρ) := by
  rw [katoRι_eq]
  exact katoReV.symm.toHomeomorph.isOpenEmbedding.comp
    ((Topology.IsOpenEmbedding.piMap fun _ => PadicInt.isOpenEmbedding_coe).comp katoReT.toHomeomorph.isOpenEmbedding)

/-- **`V = ⋃ 2^{-n} ι(T)`.** -/
theorem katoRι_span (v : ℚ_[2] ⊗[ℤ_[2]] T) : ∃ (n : ℕ) (t : T), ((2 : ℕ) : ℚ_[2]) ^ n • v = katoRι ρ t := by
  choose n y hy using fun i => katoR_exists_pow_mul (katoReV v i)
  refine ⟨∑ i, n i, katoReT.symm fun i => ((2 : ℕ) : ℤ_[2]) ^ (∑ j, n j - n i) * y i, katoReV.injective (funext fun i => ?_)⟩
  have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  have hpow : ((((2 : ℕ) : ℤ_[2]) ^ (∑ j, n j - n i) : ℤ_[2]) : ℚ_[2]) * ((2 : ℕ) : ℚ_[2]) ^ n i =
      ((2 : ℕ) : ℚ_[2]) ^ ∑ j, n j := by
    rw [PadicInt.coe_pow, PadicInt.coe_natCast, ← pow_add, Nat.sub_add_cancel hle]
  rw [katoReV_ι, ContinuousLinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul,
    ← hy, ← mul_assoc, hpow]

omit [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] in
/-- `V` is Hausdorff. -/
theorem katoRVV_t2Space : T2Space (katoRVV ρ) := katoReV.symm.toHomeomorph.t2Space

variable [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]

include hact in
/-- **The action of `GK 2 ⊥` on `V` is jointly continuous.** -/
theorem katoRVV_isContAct : IsContAct (katoRVV ρ) := by
  have key : ∀ (g : GK 2 ⊥) (v : ℚ_[2] ⊗[ℤ_[2]] T), (katoRVV ρ).ρ g v =
      ∑ i, ((Module.Free.chooseBasis ℤ_[2] T).baseChange ℚ_[2]).repr v i •
        katoRι ρ (katoRGofGK g • Module.Free.chooseBasis ℤ_[2] T i) := by
    intro g v
    conv_lhs => rw [← ((Module.Free.chooseBasis ℤ_[2] T).baseChange ℚ_[2]).sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Module.Basis.baseChange_apply, hact]
    rfl
  change Continuous fun x : GK 2 ⊥ × (ℚ_[2] ⊗[ℤ_[2]] T) => (katoRVV ρ).ρ x.1 x.2
  simp_rw [key]
  refine continuous_finsetSum _ fun i _ => Continuous.fun_smul ?_ ?_
  · exact (IsModuleTopology.continuous_of_linearMap
      (((Module.Free.chooseBasis ℤ_[2] T).baseChange ℚ_[2]).coord i)).comp continuous_snd
  · exact (katoRι_isOpenEmbedding ρ).continuous.comp
      (continuous_smul.comp ((katoRGofGK_continuous.comp continuous_fst).prodMk continuous_const))

/-- `rat : H1Z T → H1 V` along `ι`, as a `ℤ₂`-linear map. -/
def katoRRat : H1Z (katoRTT ρ) →ₗ[ℤ_[2]] H1 (katoRVV ρ) where
  toFun := rat (katoRι ρ) (katoRι_smul ρ) (katoRι_isOpenEmbedding ρ).continuous (katoRι_equivariant ρ)
  map_add' := map_add _
  map_smul' c x := by
    rw [rat_smul, RingHom.id_apply, ← PadicInt.algebraMap_apply, algebraMap_smul]

/-- The integral classes in `H1 V`, from the limit of the local `H¹`s. -/
def katoRRatPhi : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc) →ₗ[ℤ_[2]]
    H1 (katoRVV ρ) :=
  katoRRat ρ ∘ₗ (katoRPhi ρ hc hact).toLinearMap

theorem katoR_two_pow_mem (n : ℕ) : ((2 : ℕ) : ℤ_[2]) ^ n ∈ nonZeroDivisors ℤ_[2] :=
  pow_mem (mem_nonZeroDivisors_of_ne_zero (by norm_num)) n

omit [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] in
theorem katoRRat_apply (z : H1Z (katoRTT ρ)) :
    katoRRat ρ z = rat (katoRι ρ) (katoRι_smul ρ) (katoRι_isOpenEmbedding ρ).continuous (katoRι_equivariant ρ) z :=
  rfl

theorem katoRRatPhi_apply (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) :
    katoRRatPhi ρ hc hact x = katoRRat ρ (katoRPhi ρ hc hact x) :=
  rfl

omit [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] in
theorem katoRH1V_smul_injective {c : ℤ_[2]} (hc0 : c ≠ 0) {y y' : H1 (katoRVV ρ)} (h : c • y = c • y') : y = y' := by
  have hs : (c : ℚ_[2]) ≠ 0 := by
    rw [← PadicInt.algebraMap_apply]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).2 hc0
  rw [← algebraMap_smul ℚ_[2] c y, ← algebraMap_smul ℚ_[2] c y', PadicInt.algebraMap_apply] at h
  exact smul_right_injective _ hs h

omit [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] in
theorem katoRH1V_smul_surjective {c : ℤ_[2]} (hc0 : c ≠ 0) (y : H1 (katoRVV ρ)) :
    c • ((c : ℚ_[2])⁻¹ • y) = y := by
  have hs : (c : ℚ_[2]) ≠ 0 := by
    rw [← PadicInt.algebraMap_apply]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).2 hc0
  rw [← algebraMap_smul ℚ_[2] c, smul_smul, PadicInt.algebraMap_apply, mul_inv_cancel₀ hs, one_smul]

theorem katoRRatPhi_eq {x₁ x₂ : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)}
    (h : katoRRatPhi ρ hc hact x₁ = katoRRatPhi ρ hc hact x₂) :
    ∃ n : ℕ, ((2 : ℕ) : ℤ_[2]) ^ n • x₁ = ((2 : ℕ) : ℤ_[2]) ^ n • x₂ := by
  rw [katoRRatPhi_apply, katoRRatPhi_apply, ← sub_eq_zero, ← map_sub, ← map_sub, katoRRat_apply] at h
  obtain ⟨n, hn⟩ := rat_ker_torsion (katoRι ρ) (katoRι_smul ρ) (katoRι_isOpenEmbedding ρ).continuous
    (katoRι_equivariant ρ) (katoRι_isOpenEmbedding ρ).injective (katoRι_span ρ) _ h
  refine ⟨n, ?_⟩
  rw [← sub_eq_zero, ← smul_sub, ← (katoRPhi ρ hc hact).map_eq_zero_iff, map_smul]
  exact hn

/-- **`H1 V` is the localization of the integral classes at `ℤ₂ ∖ 0`**: their kernel is torsion and they span
after inverting `2` (`rat_ker_torsion`, `rat_span`). -/
theorem katoRRatPhi_isLocalizedModule : IsLocalizedModule (nonZeroDivisors ℤ_[2]) (katoRRatPhi ρ hc hact) where
  map_units s := (Module.End.isUnit_iff _).2
    ⟨fun _ _ h => katoRH1V_smul_injective ρ (nonZeroDivisors.ne_zero s.2) h,
      fun y => ⟨_, katoRH1V_smul_surjective ρ (nonZeroDivisors.ne_zero s.2) y⟩⟩
  surj y := by
    obtain ⟨n, z, hz⟩ := rat_span (katoRι ρ) (katoRι_smul ρ) (katoRι_isOpenEmbedding ρ).continuous
      (katoRι_equivariant ρ) (katoRι_isOpenEmbedding ρ).isEmbedding (katoRι_isOpenEmbedding ρ).isOpen_range
      (katoRι_span ρ) y
    refine ⟨⟨(katoRPhi ρ hc hact).symm z, ⟨_, katoR_two_pow_mem n⟩⟩, ?_⟩
    rw [Submonoid.smul_def, katoRRatPhi_apply, LinearEquiv.apply_symm_apply, katoRRat_apply, ← hz,
      ← algebraMap_smul ℚ_[2], map_pow, map_natCast]
  exists_of_eq h := by
    obtain ⟨n, hn⟩ := katoRRatPhi_eq ρ hc hact h
    exact ⟨⟨_, katoR_two_pow_mem n⟩, hn⟩

/-- **The rational comparison** `ℚ₂ ⊗_{ℤ₂} lim_k H¹(Spec ℚ₂, (Res_ι (T/2^k T))~) ≃ₗ[ℚ₂] H1 V`. -/
def katoRCont : ℚ_[2] ⊗[ℤ_[2]] katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc) ≃ₗ[ℚ_[2]]
    H1 (katoRVV ρ) :=
  haveI := katoRRatPhi_isLocalizedModule ρ hc hact
  haveI : IsLocalizedModule (nonZeroDivisors ℤ_[2])
      (TensorProduct.mk ℤ_[2] ℚ_[2] (katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ_[2]) ℚ_[2] _).2 (TensorProduct.isBaseChange ℤ_[2] _ ℚ_[2])
  (IsLocalizedModule.linearEquiv (nonZeroDivisors ℤ_[2]) (TensorProduct.mk ℤ_[2] ℚ_[2] _ 1)
    (katoRRatPhi ρ hc hact)).extendScalarsOfIsLocalization (nonZeroDivisors ℤ_[2]) ℚ_[2]

theorem katoRCont_tmul (q : ℚ_[2])
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) :
    katoRCont ρ hc hact (q ⊗ₜ x) = q • katoRRat ρ (katoRPhi ρ hc hact x) := by
  have hq : q ⊗ₜ[ℤ_[2]] x = q • TensorProduct.mk ℤ_[2] ℚ_[2] _ 1 x := by
    rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hq, map_smul]
  unfold katoRCont
  rw [LinearEquiv.extendScalarsOfIsLocalization_apply, IsLocalizedModule.linearEquiv_apply]
  rfl


end Rational

section MapQ

attribute [local instance] katoRVTop katoRV_isModuleTopology katoRV_isTopologicalAddGroup

variable {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
  (ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')) (hc' : KatoContinuous T' ρ')
  {u : T →ₗ[ℤ_[2]] T'}

/-- `ℚ₂ ⊗ u : V → V'`. -/
abbrev katoRVMap (u : T →ₗ[ℤ_[2]] T') : katoRVV ρ →ₗ[ℚ_[2]] katoRVV ρ' := u.baseChange ℚ_[2]

/-- `ℚ₂ ⊗ u` is equivariant (in the argument order of `H1.map`). -/
theorem katoRVMap_equivariant (hu : KatoEquivariant u ρ ρ') (g : GK 2 ⊥) (x : katoRVV ρ) :
    katoRVMap ρ ρ' u ((katoRVV ρ).ρ g x) = (katoRVV ρ').ρ g (katoRVMap ρ ρ' u x) := by
  change (u.baseChange ℚ_[2] ∘ₗ (ρ (katoLCIota (katoRGofGK g))).baseChange ℚ_[2]) x =
    ((ρ' (katoLCIota (katoRGofGK g))).baseChange ℚ_[2] ∘ₗ u.baseChange ℚ_[2]) x
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    show u ∘ₗ ρ (katoLCIota (katoRGofGK g)) = ρ' (katoLCIota (katoRGofGK g)) ∘ₗ u from
      LinearMap.ext fun t => hu.comm _ t]

theorem katoRVMap_continuous : Continuous (katoRVMap ρ ρ' u) :=
  IsModuleTopology.continuous_of_linearMap (u.baseChange ℚ_[2])

variable [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  [TopologicalSpace T'] [IsModuleTopology ℤ_[2] T'] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T']
  (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T'), σ • x = ρ' (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T'] [Module.Free ℤ_[2] T'] [Module.Finite ℤ_[2] T']

/-- **The rational comparison carries the map induced by `u` to `H1.map (ℚ₂ ⊗ u)`** (cross-lattice). -/
theorem katoRCont_map (hu : KatoEquivariant u ρ ρ')
    (x : ℚ_[2] ⊗[ℤ_[2]] katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) :
    katoRCont ρ' hc' hact' (LinearMap.baseChange ℚ_[2] (katoLocLimMap (katoNATAHom hc hc' hu)
        (katoNATAHom_comm hc hc' hu)) x) =
      H1.map (V := katoRVV ρ) (W := katoRVV ρ') (katoRVMap ρ ρ' u) (katoRVMap_equivariant ρ ρ' hu)
        (katoRVMap_continuous ρ ρ') (katoRCont ρ hc hact x) := by
  induction x using TensorProduct.inductionOn with
  | tmul q m =>
    have h2 : katoRRat ρ' (H1Z.map (T := katoRTT ρ) (T' := katoRTT ρ') u (katoRTT_equivariant ρ ρ' hu)
        (IsModuleTopology.continuous_of_linearMap u) (katoRPhi ρ hc hact m)) =
        H1.map (V := katoRVV ρ) (W := katoRVV ρ') (katoRVMap ρ ρ' u) (katoRVMap_equivariant ρ ρ' hu)
          (katoRVMap_continuous ρ ρ') (katoRRat ρ (katoRPhi ρ hc hact m)) :=
      rat_natural (katoRι ρ) (katoRι_smul ρ) (katoRι_isOpenEmbedding ρ).continuous (katoRι_equivariant ρ)
        (katoRι ρ') (katoRι_smul ρ') (katoRι_isOpenEmbedding ρ').continuous (katoRι_equivariant ρ') u
        (katoRTT_equivariant ρ ρ' hu) (IsModuleTopology.continuous_of_linearMap u) (katoRVMap ρ ρ' u)
        (katoRVMap_equivariant ρ ρ' hu) (katoRVMap_continuous ρ ρ')
        (fun t => (LinearMap.baseChange_tmul u (1 : ℚ_[2]) t).symm) _
    rw [LinearMap.baseChange_tmul, katoRCont_tmul, katoRCont_tmul, map_smul, katoRPhi_map ρ hc ρ' hc' hact hact' hu, h2]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

end MapQ

section Shap

/-! ### The node's lattice `T = katoShapT L.L D` -/

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} (L : KatoLattice W) (D : ℕ+)

omit [E'.IsElliptic] in
theorem katoShapL_finite : Module.Finite ℤ_[2] L.L := Module.Finite.iff_fg.2 L.fg

omit [E'.IsElliptic] in
theorem katoShapL_isTorsionFree : Module.IsTorsionFree ℤ_[2] L.L := by
  refine Module.isTorsionFree_iff_smul_eq_zero.2 fun r m h => ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · refine Or.inr (Subtype.ext ?_)
    have h1 : r • (m : W.V) = 0 := congrArg Subtype.val h
    rw [← algebraMap_smul ℚ_[2] r (m : W.V)] at h1
    exact (smul_eq_zero.1 h1).resolve_left ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).2 hr)

omit [E'.IsElliptic] in
/-- `L.L` is free: finitely generated and torsion-free over the PID `ℤ₂`. -/
theorem katoShapL_free : Module.Free ℤ_[2] L.L :=
  haveI := katoShapL_finite L
  haveI := katoShapL_isTorsionFree L
  Module.free_of_finite_type_torsion_free'

omit [E'.IsElliptic] in
/-- **`katoShapT L.L D = L.L ⊗ ℤ₂[(ℤ/D)ˣ]` is free over `ℤ₂`.** -/
theorem katoShapT_free : Module.Free ℤ_[2] (katoShapT L.L D) :=
  haveI := katoShapL_free L
  inferInstance

omit [E'.IsElliptic] in
/-- **`katoShapT L.L D` is finite over `ℤ₂`.** -/
theorem katoShapT_finite : Module.Finite ℤ_[2] (katoShapT L.L D) :=
  haveI := katoShapL_finite L
  inferInstance

/-- The module topology on `katoShapT L.L D` (a definition, used locally). -/
abbrev katoShapTTop : TopologicalSpace (katoShapT L.L D) := moduleTopology ℤ_[2] _

omit [E'.IsElliptic] in
theorem katoShapT_isModuleTopology : @IsModuleTopology ℤ_[2] _ (katoShapT L.L D) _ _ (katoShapTTop L D) :=
  @IsModuleTopology.mk ℤ_[2] _ (katoShapT L.L D) _ _ (katoShapTTop L D) rfl

/-- The action of `G₂` on `katoShapT L.L D` through `katoShapRho ∘ ι` (a definition, used locally). -/
abbrev katoShapAction : DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoShapT L.L D) :=
  katoLTAction (katoShapRho L.L (katoL1Rep W L) D)

attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology katoShapAction

theorem katoShapT_continuousSMul : ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoShapT L.L D) :=
  katoLT_continuousSMul (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont (D : ℕ) (katoL1Cont L)) fun _ _ => rfl

attribute [local instance] katoShapT_continuousSMul

/-- **(1) The fully discharged comparison for the node's lattice**:
`lim_k H¹(Spec ℚ₂, (Res_ι (T/2^k T))~) ≃+ H¹_cont(G₂, T)` for `T = katoShapT L.L D`. -/
def katoLocLimH1EquivShap : katoLocLim 1 (katoLA L D) (katoNATτ (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D)
    (katoShapCont (D : ℕ) (katoL1Cont L))) (katoNATA_tors _ _ _) ≃+
    TauCeti.ContCohomology.H1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoShapT L.L D) :=
  katoLocLimH1Equiv (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont (D : ℕ) (katoL1Cont L)) fun _ _ => rfl

/-- **`V = ℚ₂ ⊗_{ℤ₂} katoShapT L.L D` as a topological `ℚ₂`-representation of `G_{ℚ₂} = GK 2 ⊥`.** -/
def katoH1locNatV : TopRep.{0} ℚ_[2] (GK 2 ⊥) := katoRVV (katoShapRho L.L (katoL1Rep W L) D)

/-- **(2) `katoH1locNatL L D ≃ₗ[ℚ₂] H¹_cont(G_{ℚ₂}, V)`.** -/
def katoH1locNatLCont : katoH1locNatL L D ≃ₗ[ℚ_[2]] H1 (katoH1locNatV L D) :=
  katoRCont (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont (D : ℕ) (katoL1Cont L)) fun _ _ => rfl

omit [E'.IsElliptic] in
/-- `V` is Hausdorff. -/
theorem katoH1locNatV_t2Space : T2Space (katoH1locNatV L D) := katoRVV_t2Space _

/-- The action of `G_{ℚ₂}` on `V` is jointly continuous. -/
theorem katoH1locNatV_isContAct : IsContAct (katoH1locNatV L D) :=
  katoRVV_isContAct (katoShapRho L.L (katoL1Rep W L) D) fun _ _ => rfl

omit [E'.IsElliptic] in
/-- `V` is finite-dimensional over `ℚ₂`. -/
theorem katoH1locNatV_finiteDimensional : FiniteDimensional ℚ_[2] (katoH1locNatV L D) :=
  inferInstanceAs (Module.Finite ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] katoShapT L.L D))

/-- **The coefficient map `ℚ₂ ⊗ (id ⊗ [g])` on `V`.** -/
abbrev katoShapMulGQ (g : (ZMod D)ˣ) : katoH1locNatV L D →ₗ[ℚ_[2]] katoH1locNatV L D :=
  LinearMap.baseChange ℚ_[2] (katoShapMulG L.L D g)

omit [E'.IsElliptic] in
theorem katoShapMulGQ_equivariant (g : (ZMod D)ˣ) (σ : GK 2 ⊥) (x : katoH1locNatV L D) :
    katoShapMulGQ L D g ((katoH1locNatV L D).ρ σ x) = (katoH1locNatV L D).ρ σ (katoShapMulGQ L D g x) :=
  katoRVMap_equivariant _ _ (katoShapMulG_equivariant L.L (katoL1Rep W L) D g) σ x

omit [E'.IsElliptic] in
theorem katoShapMulGQ_continuous (g : (ZMod D)ˣ) : Continuous (katoShapMulGQ L D g) :=
  katoRVMap_continuous _ _

/-- **(3) S5: the node's action `katoLocAct L D g` is `H1.map` of `ℚ₂ ⊗ (id ⊗ [g])`.** -/
theorem katoLocAct_cont (g : (ZMod D)ˣ) (x : katoH1locNatL L D) :
    katoH1locNatLCont L D (katoLocAct L D g x) =
      H1.map (katoShapMulGQ L D g) (katoShapMulGQ_equivariant L D g) (katoShapMulGQ_continuous L D g)
        (katoH1locNatLCont L D x) :=
  katoRCont_map _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (katoShapMulG_equivariant L.L (katoL1Rep W L) D g) x

end Shap

end ZInQ.Manuscript.RC.KatoSupport
