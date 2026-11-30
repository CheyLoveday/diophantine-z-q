import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiWiring
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalContTate
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalContRat
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNodeS2
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoBetaHMap

/-! # S4 glue: the level maps `τₖ` of the integral meeting map `τ′`

For `τ′ = (tateBridge E′)⁻¹ ∘ (twist by r)⁻¹ : T₂(E^h) → T₂E′(χ)` (PK-F ed8), the `k`-th level map
`τₖ : E^h[2ᵏ](ℚ̄₂) → T₂E′ / 2ᵏ` is `τₖ (πₖ t) = katoLTPi k (τ′ t)`:

* `tauLevelFun` (through a section of `πₖ`), `tauLevelFun_katoBHπ` (independent of the section),
  `tauLevelFun_add` / `tauLevelFun_smul` (additive, `G₂`-equivariant), packaged as `tauLevel`;
* `tauLevelFun_of_point` (S3 at level `k`): at the local coefficient image `qbarEmb (scale_s P)` of the level-`k` point
  `P` of `u ∈ T₂E′`, `τₖ` takes the value `katoLTPi k u`. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open WeierstrassCurve ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4

attribute [local instance] decEqQ2bar hasExt_gp2 FinSys.md katoLTLevelAddCommGroup katoLTLevelAction katoBHAction
  katoLTLevelTop katoLTLevel_discreteTopology katoLTLevel_isTopologicalAddGroup katoLTLevel_continuousSMul

section Levels

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) [(ellE ℓ h).IsElliptic] {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) ((h : ℤ) : ℚ))
  {s : katoGTOmega} (hs : s ^ 2 = (((h : ℤ) : ℚ) : katoGTOmega)) (hs0 : s ≠ 0) (hrs : r = katoQbarEquiv s)
  [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
  (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : ellTate (Ecurve ℓ) katoGTOmega),
    σ • x = katoRTTwistRep (Ecurve ℓ) (quadChar s hs hs0) (katoLCIota σ) x)

/-- The twisted Tate representation of the meeting object, with its continuity. -/
abbrev rhoPrime : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (ellTate (Ecurve ℓ) katoGTOmega →ₗ[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega) :=
  katoRTTwistRep (Ecurve ℓ) (quadChar s hs hs0)

omit [(ellE ℓ h).IsElliptic] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)] in
theorem rhoPrime_cont : KatoContinuous (ellTate (Ecurve ℓ) katoGTOmega) (rhoPrime (ℓ := ℓ) hs hs0) :=
  katoRTTwistRep_cont _ (isOpen_ker_quadChar s hs hs0)

/-- **The level map `τₖ`** as a function, through a section of the surjection `πₖ`. -/
def tauLevelFun (k : ℕ) (Q : DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k)) :
    katoLTLevel (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) k :=
  katoLTPi (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hact' k
    (tauPrime hh hr (Function.surjInv (katoBHπ_surjective (ellE ℓ h) k) Q))

omit [(ellE ℓ h).IsElliptic] in
/-- `katoLTPi k` identifies elements with the same level-`k` component. -/
theorem katoLTPi_eq_of_sub_mem (k : ℕ) {x y : ellTate (Ecurve ℓ) katoGTOmega}
    (hxy : x - y ∈ (ellTateProj (Ecurve ℓ) katoGTOmega k).ker) :
    katoLTPi (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hact' k x =
      katoLTPi (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hact' k y := by
  change (Submodule.Quotient.mk x : ellTate (Ecurve ℓ) katoGTOmega ⧸ katoNATPow (ellTate (Ecurve ℓ) katoGTOmega) k) =
    Submodule.Quotient.mk y
  refine (Submodule.Quotient.eq _).2 ?_
  rw [ker_ellTateProj_eq_two_pow_smul_top, Submodule.mem_toAddSubgroup] at hxy
  exact hxy

/-- **`τₖ (πₖ t) = katoLTPi k (τ′ t)`**, independently of the section. -/
theorem tauLevelFun_katoBHπ (k : ℕ) (t : T2Carrier (ellE ℓ h)) :
    tauLevelFun hh hr hs hs0 hact' k (katoBHπ (ellE ℓ h) k t) =
      katoLTPi (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hact' k (tauPrime hh hr t) :=
  katoLTPi_eq_of_sub_mem hs hs0 hact' k (tauPrime_sub_mem_of_katoBHπ_eq hh hr k _ _
    (Function.surjInv_eq (katoBHπ_surjective (ellE ℓ h) k) _))

theorem tauLevelFun_add (k : ℕ) (Q Q' : DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k)) :
    tauLevelFun hh hr hs hs0 hact' k (Q + Q') =
      tauLevelFun hh hr hs hs0 hact' k Q + tauLevelFun hh hr hs hs0 hact' k Q' := by
  obtain ⟨t, rfl⟩ := katoBHπ_surjective (ellE ℓ h) k Q
  obtain ⟨t', rfl⟩ := katoBHπ_surjective (ellE ℓ h) k Q'
  rw [← map_add, tauLevelFun_katoBHπ, tauLevelFun_katoBHπ, tauLevelFun_katoBHπ, map_add, map_add]

/-- `G₂` lies in `GK 2 ⊥`. -/
theorem mem_GK_bot (σ : Gp 2) : σ ∈ GK 2 ⊥ := by
  rw [GK, IntermediateField.fixingSubgroup_bot]
  exact Subgroup.mem_top σ

include hrs in
/-- **`τₖ` is `G₂`-equivariant.** -/
theorem tauLevelFun_smul (k : ℕ) (σ : Gp 2)
    (Q : DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k)) :
    tauLevelFun hh hr hs hs0 hact' k (σ • Q) = σ • tauLevelFun hh hr hs hs0 hact' k Q := by
  obtain ⟨t, rfl⟩ := katoBHπ_surjective (ellE ℓ h) k Q
  rw [← map_smul, tauLevelFun_katoBHπ, tauLevelFun_katoBHπ, ← map_smul]
  congr 1
  rw [katoBH_smul, hact', katoRTTwistRep_apply]
  have := tauPrime_equivariant hh hr hs hs0 hrs ⟨σ, mem_GK_bot σ⟩ t
  rw [tateRho_apply] at this
  exact this

include hrs in
/-- **S3 at level `k`**: at the local coefficient image of the level-`k` point of `u ∈ T₂E′`, `τₖ` is `katoLTPi k u`. -/
theorem tauLevelFun_of_point (k : ℕ) (u : ellTate (Ecurve ℓ) katoGTOmega)
    (Q : DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k))
    (hQ : ((show ellTorsion (ellE ℓ h) (Ωp 2) k from Q) : ellPoints (ellE ℓ h) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
          (ellTateProj (Ecurve ℓ) katoGTOmega k u : ellPoints (Ecurve ℓ) katoGTOmega))) :
    tauLevelFun hh hr hs hs0 hact' k Q =
      katoLTPi (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hact' k u := by
  have hsec := Function.surjInv_eq (katoBHπ_surjective (ellE ℓ h) k) Q
  refine katoLTPi_eq_of_sub_mem hs hs0 hact' k (tauPrime_sub_mem_of_katoBHπ hh hr hs hs0 hrs k _ u ?_)
  rw [hsec]
  exact hQ

include hrs in
/-- **`τₖ`** as a `G₂`-equivariant additive map `E^h[2ᵏ](ℚ̄₂) → T₂E′ / 2ᵏ`. -/
def tauLevel (k : ℕ) : DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) →+[Gp 2]
    katoLTLevel (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) k where
  toFun := tauLevelFun hh hr hs hs0 hact' k
  map_smul' σ Q := tauLevelFun_smul hh hr hs hs0 hrs hact' k σ Q
  map_zero' := by
    rw [← map_zero (katoBHπ (ellE ℓ h) k), tauLevelFun_katoBHπ, map_zero, map_zero]
  map_add' := tauLevelFun_add hh hr hs hs0 hact' k

theorem tauLevel_apply (k : ℕ) (Q : DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k)) :
    tauLevel hh hr hs hs0 hrs hact' k Q = tauLevelFun hh hr hs hs0 hact' k Q := rfl

omit [(ellE ℓ h).IsElliptic] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)] in
include hrs in
/-- **`τ′` is a map of representations `T₂(E^h) → T₂E′(χ)`** (the `H1Z.map` input). -/
theorem tauPrime_rtt_equivariant [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)] (g : GK 2 ⊥)
    (t : T2Carrier (ellE ℓ h)) :
    tauPrime hh hr ((T2E (ellE ℓ h)).ρ g t) = ((katoRTT (rhoPrime (ℓ := ℓ) hs hs0)).ρ g) (tauPrime hh hr t) := by
  rw [katoRTT_ρ, katoRTTwistRep_apply]
  exact tauPrime_equivariant hh hr hs hs0 hrs g t

omit [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)] in
/-- `τ′` is continuous (both sides carry the module topology). -/
theorem continuous_tauPrime [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)] :
    Continuous (tauPrime (ℓ := ℓ) hh hr) := by
  have := isModuleTopology_T2E (ellE ℓ h)
  exact IsModuleTopology.continuous_of_linearMap _

section Compose

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hc : KatoContinuous T ρ) [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)
  {Φ : T →ₗ[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega} (hΦ : KatoEquivariant Φ ρ (rhoPrime (ℓ := ℓ) hs hs0))

include hrs in
/-- **`τₖ ∘ Cₖ = Φₖ` pointwise** (S3 at the layers): if the coefficient map `Cₖ` of the six-term layer sends the class
of `t₀` to the local coefficient image of the level-`k` point of `Φ t₀`, then `τₖ (Cₖ y) = Φₖ y`. -/
theorem tauLevel_tauMap (k : ℕ)
    (Ck : katoLCResDecomp.obj (katoNATA T ρ hc k) ⟶ torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k)
    (hC : ∀ t₀ : T, ((show ellTorsion (ellE ℓ h) (Ωp 2) k from
        DiscMod.tauMap Ck (katoLTPi ρ hc hact k t₀)) : ellPoints (ellE ℓ h) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
          (ellTateProj (Ecurve ℓ) katoGTOmega k (Φ t₀) : ellPoints (Ecurve ℓ) katoGTOmega)))
    (y : katoLTLevel ρ hc k) :
    tauLevel hh hr hs hs0 hrs hact' k (DiscMod.tauMap Ck y) =
      katoRLevelMap ρ hc (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hΦ k y := by
  obtain ⟨t₀, rfl⟩ := katoLTPi_surjective ρ hc hact k y
  rw [tauLevel_apply, tauLevelFun_of_point hh hr hs hs0 hrs hact' k (Φ t₀) _ (hC t₀)]
  exact (katoNATAHom_apply hc (rhoPrime_cont hs hs0) hΦ k t₀).symm

end Compose

section Assembly

open ZInQ.Contrib.HochschildSerre

attribute [local instance] free_ellTate finite_ellTate isModuleTopology_T2E

variable [(Ecurve ℓ).IsElliptic] {T : Type} [AddCommGroup T] [Module ℤ_[2] T] (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hc : KatoContinuous T ρ) [TopologicalSpace T] [IsModuleTopology ℤ_[2] T]
  [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {Φ : T →ₗ[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega} (hΦ : KatoEquivariant Φ ρ (rhoPrime (ℓ := ℓ) hs hs0))
  [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]

include hrs in
/-- **S4, the integral class identity in `H¹(T₂E′(χ))`**: `H¹(τ′)(β_h y) = H¹(Φ)(katoRPhi x)`, from the layer identities
`hβk` (the β-side reduction formula at `τ′`, whose level maps are `τₖ`) and `hlayer` (`τₖ` on the `k`-th layer of `y` equals
`Φₖ` on the `k`-th layer of `x`: the six-term layer formula, `ext1Equiv` naturality, the `Ext¹` comparison bridge and
`tauLevel_tauMap`), by layer determination (`katoNodeLayers_injective`) and `katoNodeRed_map`. -/
theorem tauPrime_beta_eq_map_phi
    (hfin : ∀ n, Finite (CategoryTheory.Abelian.Ext.{0} (trivialZDisc (Gp 2)) (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (y : (sysΩ2 (ellE ℓ h) hfin).L)
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc))
    (hβk : ∀ k, @katoRRed _ _ _ (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) _ _ _ hact' _ _ _ k
        (H1Z.map (T := T2E (ellE ℓ h))
          (T' := katoRTT (rhoPrime (ℓ := ℓ) hs hs0)) (tauPrime hh hr)
          (tauPrime_rtt_equivariant hh hr hs hs0 hrs) (continuous_tauPrime hh hr)
          (katoBetaH (ellE ℓ h) hfin y)) =
      TauCeti.ContCohomology.explicitCoeff1 (Gp 2)
        (DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k))
        (tauLevel hh hr hs hs0 hrs hact' k) continuous_of_discreteTopology
        (ext1Equiv (Gp 2) (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) (y.1 k)))
    (hlayer : ∀ k, TauCeti.ContCohomology.explicitCoeff1 (Gp 2)
        (DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k))
        (tauLevel hh hr hs hs0 hrs hact' k) continuous_of_discreteTopology
        (ext1Equiv (Gp 2) (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) (y.1 k)) =
      TauCeti.ContCohomology.explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)
        (katoRLevelMap ρ hc (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hΦ k) continuous_of_discreteTopology
        ((TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
          (katoLTLevel ρ hc k)).symm
          (katoLocLayerContEquiv 1 (katoNATA T ρ hc) k ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k)))) :
    H1Z.map (T := T2E (ellE ℓ h))
        (T' := katoRTT (rhoPrime (ℓ := ℓ) hs hs0)) (tauPrime hh hr)
        (tauPrime_rtt_equivariant hh hr hs hs0 hrs) (continuous_tauPrime hh hr)
        (katoBetaH (ellE ℓ h) hfin y) =
      H1Z.map (T := katoRTT ρ) (T' := katoRTT (rhoPrime (ℓ := ℓ) hs hs0)) Φ (katoRTT_equivariant ρ _ hΦ)
        (IsModuleTopology.continuous_of_linearMap Φ) (katoRPhi ρ hc hact x) :=
  katoNodeLayers_injective (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hact' fun k =>
    (hβk k).trans ((hlayer k).trans
      (katoNodeRed_map ρ hc (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hact hact' hΦ x k).symm)

include hrs in
/-- **S4 with the β-side reduction formula discharged** (`katoBetaHRed_map'` at `u = τ′`, level maps `τₖ`): the integral
class identity follows from the layer identities `hlayer` alone. -/
theorem tauPrime_beta_eq_map_phi'
    (hfin : ∀ n, Finite (CategoryTheory.Abelian.Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (y : (sysΩ2 (ellE ℓ h) hfin).L)
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc))
    (hlayer : ∀ k, TauCeti.ContCohomology.explicitCoeff1 (Gp 2)
        (DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k))
        (tauLevel hh hr hs hs0 hrs hact' k) continuous_of_discreteTopology
        (ext1Equiv (Gp 2) (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) (y.1 k)) =
      TauCeti.ContCohomology.explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)
        (katoRLevelMap ρ hc (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hΦ k) continuous_of_discreteTopology
        ((TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
          (katoLTLevel ρ hc k)).symm
          (katoLocLayerContEquiv 1 (katoNATA T ρ hc) k ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k)))) :
    H1Z.map (T := T2E (ellE ℓ h))
        (T' := katoRTT (rhoPrime (ℓ := ℓ) hs hs0)) (tauPrime hh hr)
        (tauPrime_rtt_equivariant hh hr hs hs0 hrs) (continuous_tauPrime hh hr)
        (katoBetaH (ellE ℓ h) hfin y) =
      H1Z.map (T := katoRTT ρ) (T' := katoRTT (rhoPrime (ℓ := ℓ) hs hs0)) Φ (katoRTT_equivariant ρ _ hΦ)
        (IsModuleTopology.continuous_of_linearMap Φ) (katoRPhi ρ hc hact x) :=
  tauPrime_beta_eq_map_phi hh hr hs hs0 hrs hact' ρ hc hact hΦ hfin y x
    (fun k => katoBetaHRed_map' (ellE ℓ h) (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hact'
      (tauPrime hh hr) (tauPrime_rtt_equivariant hh hr hs hs0 hrs) (continuous_tauPrime hh hr) k
      (tauLevel hh hr hs hs0 hrs hact' k) (tauLevelFun_katoBHπ hh hr hs hs0 hact' k) hfin y) hlayer

end Assembly

end Levels

end ZInQ.Manuscript.RC.Even.ExpStar
