import ZInQKernel.Contrib.OneProof.KatoEtaleKatoBetaHTwist
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNodeS2
import ZInQKernel.Contrib.OneProof.K16KatoChiPin

/-! # `β` and maps of lattices at the layers

For an elliptic curve `E` over `ℚ` and a lattice `T'` with a `KatoContinuous` action `ρ'` of `Gal(ℚ̄/ℚ)`
(restricted to `G₂` through `katoLCIota`), let `u : T₂(E) → T'` be `ℤ₂`-linear, continuous and equivariant for
`G_{ℚ₂}`, and let `u_k : E[2^k](ℚ̄₂) ⟶ Res_ι (T'/2^k T')` be level maps compatible with the reductions
(`u_k ∘ π_k = π'_k ∘ u`).

* `katoBetaHRed_map`: the `k`-th reduction (`katoRRed`) of `H1Z.map u (katoBetaH E hfin y)` is `u_k` on the
  comparison `ext1Equiv` of the `k`-th layer of `y`; this is the `β`-side analogue of `katoNodeRed_map`.
* `katoBHRed_map_layer`: the same for any class `z` of `H1Z (T2E E)`, read through `katoBHTransport` and the
  reduction `katoBHπ E k`.
* `katoBetaHRed_map'`, `katoBHRed_map_layer'`: the same with the level map an equivariant additive map
  `E[2^k](ℚ̄₂) →+[G₂] Res_ι (T'/2^k T')`.
* `katoL1RepTw_cont`: `L(1)(χ)` is continuous; `katoTateIncl_tw_equivariant_chi`; and
  `katoChiPartLvl0_factor'`, the factorization of `katoChiPartLvl0` with its hypotheses discharged. -/

open CategoryTheory TauCeti.ContCohomology ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.Tate22 IsLocalRing
open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.GaloisPT ZInQ.Contrib.HochschildSerre
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleFieldGalois ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] hasExt_gp2 decEqQ2bar FinSys.md katoBHAction katoBH_continuousSMul katoBH_free
  katoBH_finite

attribute [local instance] katoLTLevelAddCommGroup katoLTLevelTop katoLTLevelAction katoLTLevel_discreteTopology
  katoLTLevel_isTopologicalAddGroup katoLTLevel_continuousSMul katoLT_isTopologicalAddGroup
  IsModuleTopology.toContinuousSMul

section BetaMap

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] [IsModuleTopology ℤ_[2] (T2Carrier E)]
  {T' : Type} [AddCommGroup T'] [Module ℤ_[2] T']
  (ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')) (hc' : KatoContinuous T' ρ')
  [TopologicalSpace T'] [IsModuleTopology ℤ_[2] T'] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T']
  (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T'), σ • x = ρ' (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T'] [Module.Free ℤ_[2] T'] [Module.Finite ℤ_[2] T']
  (u : T2Carrier E →ₗ[ℤ_[2]] T')
  (hueq : ∀ (g : GK 2 ⊥) (t : T2Carrier E), u ((T2E E).ρ g t) = (katoRTT ρ').ρ g (u t)) (huc : Continuous u)
  (k : ℕ) (uk : torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 k ⟶ katoLCResDecomp.obj (katoNATA T' ρ' hc' k))
  (huk : ∀ t : T2Carrier E, uk.hom.hom.hom (katoBHπ E k t) = katoLTPi ρ' hc' hact' k (u t))

include huk in
/-- **Maps of lattices at the layers, for any class of `H1Z (T2E E)`.** -/
theorem katoBHRed_map_layer (z : H1Z (T2E E)) :
    katoRRed ρ' hc' hact' k (H1Z.map (T := T2E E) (T' := katoRTT ρ') u hueq huc z) =
      DiscMod.H1Map uk (explicitCoeff1 (Gp 2) (T2Carrier E) (katoBHπ E k)
        (tate22_continuous_of_free (katoBHπ_ker E) k) ((katoBHTransport E).symm z)) := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    unfold katoRRed DiscMod.H1Map
    rw [AddMonoidHom.comp_apply]
    change explicitCoeff1 _ T' _ _ ((katoRH1Transport ρ' hact').symm (H1R.map u hueq huc (Submodule.Quotient.mk c))) =
      explicitCoeff1 _ _ _ _ (explicitCoeff1 _ _ _ _ ((katoBHTransport E).symm (Submodule.Quotient.mk c)))
    erw [H1R.map_mk]
    rw [katoRH1Transport_symm_mk, katoBHTransport_symm_mk, explicitCoeff1_mk, explicitCoeff1_mk]
    erw [explicitCoeff1_mk]
    refine congrArg _ (Subtype.ext (funext fun σ => ?_))
    exact (huk _).symm

include huk in
/-- **`β` and maps of lattices at the layers**: the `k`-th reduction of `H1Z.map u (katoBetaH E hfin y)` is
`u_k` on the comparison `ext1Equiv` of the `k`-th layer of `y`. -/
theorem katoBetaHRed_map
    (hfin : ∀ n, Finite (Abelian.Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (y : (sysΩ2 E hfin).L) :
    katoRRed ρ' hc' hact' k (H1Z.map (T := T2E E) (T' := katoRTT ρ') u hueq huc (katoBetaH E hfin y)) =
      DiscMod.H1Map uk (ext1Equiv (Gp 2) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 k) (y.1 k)) := by
  rw [katoBHRed_map_layer E ρ' hc' hact' u hueq huc k uk huk, katoBetaH_layer]

end BetaMap

section BetaMap'

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] [IsModuleTopology ℤ_[2] (T2Carrier E)]
  {T' : Type} [AddCommGroup T'] [Module ℤ_[2] T']
  (ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')) (hc' : KatoContinuous T' ρ')
  [TopologicalSpace T'] [IsModuleTopology ℤ_[2] T'] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T']
  (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T'), σ • x = ρ' (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T'] [Module.Free ℤ_[2] T'] [Module.Finite ℤ_[2] T']
  (u : T2Carrier E →ₗ[ℤ_[2]] T')
  (hueq : ∀ (g : GK 2 ⊥) (t : T2Carrier E), u ((T2E E).ρ g t) = (katoRTT ρ').ρ g (u t)) (huc : Continuous u)
  (k : ℕ) (uk : DiscMod.tauV (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 k) →+[Gp 2] katoLTLevel ρ' hc' k)
  (huk : ∀ t : T2Carrier E, uk (katoBHπ E k t) = katoLTPi ρ' hc' hact' k (u t))

include huk in
/-- `katoBHRed_map_layer` with the level map an equivariant additive map. -/
theorem katoBHRed_map_layer' (z : H1Z (T2E E)) :
    katoRRed ρ' hc' hact' k (H1Z.map (T := T2E E) (T' := katoRTT ρ') u hueq huc z) =
      explicitCoeff1 (Gp 2) _ uk continuous_of_discreteTopology (explicitCoeff1 (Gp 2) (T2Carrier E) (katoBHπ E k)
        (tate22_continuous_of_free (katoBHπ_ker E) k) ((katoBHTransport E).symm z)) := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    unfold katoRRed
    rw [AddMonoidHom.comp_apply]
    change explicitCoeff1 _ T' _ _ ((katoRH1Transport ρ' hact').symm (H1R.map u hueq huc (Submodule.Quotient.mk c))) =
      explicitCoeff1 _ _ _ _ (explicitCoeff1 _ _ _ _ ((katoBHTransport E).symm (Submodule.Quotient.mk c)))
    erw [H1R.map_mk]
    rw [katoRH1Transport_symm_mk, katoBHTransport_symm_mk, explicitCoeff1_mk, explicitCoeff1_mk]
    erw [explicitCoeff1_mk]
    refine congrArg _ (Subtype.ext (funext fun σ => ?_))
    exact (huk _).symm

include huk in
/-- **`β` and maps of lattices at the layers**, with the level map an equivariant additive map `u_k`. -/
theorem katoBetaHRed_map'
    (hfin : ∀ n, Finite (Abelian.Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (y : (sysΩ2 E hfin).L) :
    katoRRed ρ' hc' hact' k (H1Z.map (T := T2E E) (T' := katoRTT ρ') u hueq huc (katoBetaH E hfin y)) =
      explicitCoeff1 (Gp 2) _ uk continuous_of_discreteTopology
        (ext1Equiv (Gp 2) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 k) (y.1 k)) := by
  rw [katoBHRed_map_layer' E ρ' hc' hact' u hueq huc k uk huk, katoBetaH_layer]

end BetaMap'

section TwCont

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}

/-- **`L(1)(χ)` is continuous**: `χ = ψ ∘ κ_D` has open kernel and `L(1)` is continuous. -/
theorem katoL1RepTw_cont (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    KatoContinuous L.L (katoL1RepTw L D ψ) := by
  intro n t
  rw [isOpen_iff_forall_mem_open]
  rintro σ0 ⟨u0, hu0⟩
  refine ⟨(σ0 * ·) '' ({τ | ∃ u, katoL1Rep W L τ t - t = 2 ^ n • u} ∩ ((katoCycD D).ker : Set _)), ?_,
    (isOpenMap_mul_left σ0) _ ((katoL1Cont L n t).inter (isOpen_ker_katoCycD D)),
    ⟨1, ⟨⟨0, by simp⟩, one_mem _⟩, mul_one σ0⟩⟩
  rintro _ ⟨τ, ⟨⟨u, hu⟩, hτ⟩, rfl⟩
  have hk : katoCycD D τ = 1 := hτ
  have ht : katoL1Rep W L τ t = t + (2 : ℤ_[2]) ^ n • u := sub_eq_iff_eq_add'.1 hu
  refine ⟨((ψ (katoCycD D σ0) : ℤˣ) : ℤ) • katoL1Rep W L σ0 u + u0, ?_⟩
  rw [katoL1RepTw_apply] at hu0 ⊢
  rw [map_mul, hk, mul_one, map_mul, Module.End.mul_apply, ht, map_add, smul_add, add_sub_right_comm, hu0,
    map_smul, smul_comm, smul_add, add_comm]

end TwCont

section ChiPartU

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- The curve identification is equivariant into `T₂E′(χ)` when `χ = ψ_N ∘ κ_N`. -/
theorem katoTateIncl_tw_equivariant_chi (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    KatoEquivariant (katoTateIncl L cE idx) (katoL1RepTw L D ψ) (katoRTTwistRep E' χ) := by
  rw [show χ = ψ.comp (katoCycD D) from MonoidHom.ext hχψ]
  exact katoTateIncl_tw_equivariant L cE idx D ψ

/-- **Kato's levelwise `χ`-part factors** (hypotheses discharged): `katoChiPartLvl0` is `H¹` of the
`χ`-projection `katoChiProjT` followed by `H¹` of the curve identification `katoTateIncl`. -/
theorem katoChiPartLvl0_factor' (Z : KatoZetaData W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D' : ℕ+) (hodd : Odd (D' : ℕ))
    (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (ψ : (ZMod D')ˣ →* ℤˣ)
    (hψN : ∀ σ, χ σ = katoCrtChar (Nat.toPNat' (4 * (D' : ℕ))) D' (katoToPNat'_four D') hodd ψ₄ ψ
      (katoCycD (Nat.toPNat' (4 * (D' : ℕ))) σ)) (m : ℕ) :
    katoChiPartLvl0 Z χ hχ D' hodd ψ₄ ψ hψN m =
      (katoKLHq 1).map (katoLCResDecomp.map (katoNATAHom (katoShapCont (Nat.toPNat' (4 * (D' : ℕ)))
        (katoL1Cont Z.L)) (katoL1RepTw_cont Z.L _ _) (katoChiProjT_equivariant Z.L _ _) m)) ≫
      (katoKLHq 1).map (katoLCResDecomp.map (katoNATAHom (katoL1RepTw_cont Z.L _ _) (katoRTTwistRep_cont χ hχ)
        (katoTateIncl_tw_equivariant_chi Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) _ _ χ hψN) m)) :=
  katoChiPartLvl0_factor Z χ hχ D' hodd ψ₄ ψ hψN (katoL1RepTw_cont Z.L _ _)
    (katoTateIncl_tw_equivariant_chi Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) _ _ χ hψN) m

end ChiPartU

end ZInQ.Manuscript.RC.KatoSupport
