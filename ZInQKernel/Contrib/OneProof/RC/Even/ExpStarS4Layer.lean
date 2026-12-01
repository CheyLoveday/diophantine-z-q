import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarS4Glue
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNodeS2Bridge

/-! # S4 glue, the layer identity: `hlayer` from the six-term layer formula

For the meeting map `τ′ : T₂(E^h) → T₂E′(χ)` with level maps `τₖ` (`tauLevel`, PK-F ed9), the layer identity `hlayer`
of `tauPrime_beta_eq_map_phi'` follows from the layer formula of the six-term class `y` (the `k`-th layer of `y` is the
`Ext¹` class of the `k`-th layer of Kato's class `x` pushed along a coefficient map `Cₖ`), once `Cₖ` is described on
points (`hC`, the points formula consumed by `tauLevel_tauMap`):

* `tauLevel_H1Map`: `H¹(τₖ) ∘ H¹(Cₖ) = H¹(Φₖ)` on the explicit `H¹` of the `k`-th Kato level (cocycle level, from
  `tauLevel_tauMap`);
* `ext1Equiv_tors_of_layer`: `ext1Equiv` of `galoisExtEquiv (e ∘ Cₖ)` is `H¹(Cₖ) (ext1Equiv (galoisExtEquiv e))`
  (`katoGalExtEquiv_comp_mk₀`, `katoExt1Equiv_comp_mk₀`);
* `hlayer_of_layer`: the layer identity, through the `Ext¹` comparison bridge `katoLocLayerContEquiv_ext1Equiv`;
* `tauPrime_beta_eq_map_phi_of_layers`: the integral class identity `H¹(τ′)(β_h y) = H¹(Φ)(katoRPhi x)` from the layer
  formula and the points formula alone. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open WeierstrassCurve ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.HochschildSerre

attribute [local instance] decEqQ2bar hasExt_gp2 hasExt_galQ2 FinSys.md katoLTLevelAddCommGroup katoLTLevelAction
  katoBHAction katoLTLevelTop katoLTLevel_discreteTopology katoLTLevel_isTopologicalAddGroup katoLTLevel_continuousSMul

section Levels

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) [(ellE ℓ h).IsElliptic] {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) ((h : ℤ) : ℚ))
  {s : katoGTOmega} (hs : s ^ 2 = (((h : ℤ) : ℚ) : katoGTOmega)) (hs0 : s ≠ 0) (hrs : r = katoQbarEquiv s)
  [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
  (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : ellTate (Ecurve ℓ) katoGTOmega),
    σ • x = katoRTTwistRep (Ecurve ℓ) (quadChar s hs hs0) (katoLCIota σ) x)

section Compose

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hc : KatoContinuous T ρ) [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)
  {Φ : T →ₗ[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega} (hΦ : KatoEquivariant Φ ρ (rhoPrime (ℓ := ℓ) hs hs0))

include hrs in
/-- **`H¹(τₖ) ∘ H¹(Cₖ) = H¹(Φₖ)`** on the explicit `H¹` of the `k`-th Kato level, for a coefficient map `Cₖ` with the
points formula `hC` (cocycle by cocycle, from `tauLevel_tauMap`). -/
theorem tauLevel_H1Map (k : ℕ)
    (Ck : katoLCResDecomp.obj (katoNATA T ρ hc k) ⟶ torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k)
    (hC : ∀ t₀ : T, ((show ellTorsion (ellE ℓ h) (Ωp 2) k from
        DiscMod.tauMap Ck (katoLTPi ρ hc hact k t₀)) : ellPoints (ellE ℓ h) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
          (ellTateProj (Ecurve ℓ) katoGTOmega k (Φ t₀) : ellPoints (Ecurve ℓ) katoGTOmega)))
    (z : DiscMod.H1 (@id (DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (katoLCResDecomp.obj (katoNATA T ρ hc k)))) :
    TauCeti.ContCohomology.explicitCoeff1 (Gp 2)
        (DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k))
        (tauLevel hh hr hs hs0 hrs hact' k) continuous_of_discreteTopology (DiscMod.H1Map Ck z) =
      TauCeti.ContCohomology.explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)
        (katoRLevelMap ρ hc (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hΦ k) continuous_of_discreteTopology z := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
  unfold DiscMod.H1Map
  erw [TauCeti.ContCohomology.explicitCoeff1_mk, TauCeti.ContCohomology.explicitCoeff1_mk]
  congr 1
  apply Subtype.ext
  funext g
  exact tauLevel_tauMap hh hr hs hs0 hrs hact' ρ hc hact hΦ k Ck hC (c.1 g)

end Compose

section Assembly

attribute [local instance] free_ellTate finite_ellTate isModuleTopology_T2E

variable [(Ecurve ℓ).IsElliptic] {T : Type} [AddCommGroup T] [Module ℤ_[2] T] (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hc : KatoContinuous T ρ) [TopologicalSpace T] [IsModuleTopology ℤ_[2] T]
  [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {Φ : T →ₗ[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega} (hΦ : KatoEquivariant Φ ρ (rhoPrime (ℓ := ℓ) hs hs0))
  [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]

omit [(ellE ℓ h).IsElliptic] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)]
  [(Ecurve ℓ).IsElliptic] [TopologicalSpace T] [IsModuleTopology ℤ_[2] T]
  [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)] in
/-- **The `k`-th layer through `ext1Equiv`**: if the `k`-th layer of `y` is `galoisExtEquiv` of an `Ext¹` class `e`
followed by the coefficient map `Cₖ`, then `ext1Equiv (y.1 k) = H¹(Cₖ) (ext1Equiv (galoisExtEquiv e))`. -/
theorem ext1Equiv_tors_of_layer (k : ℕ)
    (Ck : katoLCResDecomp.obj (katoNATA T ρ hc k) ⟶ torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k)
    (e : CategoryTheory.Abelian.Ext.{0} (ZInQ.Contrib.EtaleFieldGalois.trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
      (katoLCResDecomp.obj (katoNATA T ρ hc k)) 1)
    (yk : CategoryTheory.Abelian.Ext.{0} (trivialZDisc (Gp 2)) (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) 1)
    (hy : yk = galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) 1
      (e.comp (CategoryTheory.Abelian.Ext.mk₀ ((toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.map Ck)) (add_zero 1))) :
    ext1Equiv (Gp 2) (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) yk =
      DiscMod.H1Map Ck (ext1Equiv (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLCResDecomp.obj (katoNATA T ρ hc k))
        (galoisExtEquiv ℚ_[2] katoLCOmega2 (katoLCResDecomp.obj (katoNATA T ρ hc k)) 1 e)) := by
  rw [hy]
  exact (congrArg (ext1Equiv (Gp 2) (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k))
    (katoGalExtEquiv_comp_mk₀ ℚ_[2] katoLCOmega2 Ck 1 e)).trans (katoExt1Equiv_comp_mk₀ Ck _)

omit [(Ecurve ℓ).IsElliptic] [TopologicalSpace T] [IsModuleTopology ℤ_[2] T]
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  [IsModuleTopology ℤ_[2] (ellTate (Ecurve ℓ) katoGTOmega)]
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate (Ecurve ℓ) katoGTOmega)] in
include hrs in
/-- **The layer identity `hlayer`** at level `k`, from the six-term layer formula `hy` (the `k`-th layer of `y` is
`galoisExtEquiv` of the class of the `k`-th layer of Kato's `x` followed by `Cₖ`) and the points formula `hC` of `Cₖ`:
`ext1Equiv_tors_of_layer`, `tauLevel_H1Map` and the `Ext¹` comparison bridge `katoLocLayerContEquiv_ext1Equiv`. -/
theorem hlayer_of_layer
    (hfin : ∀ n, Finite (CategoryTheory.Abelian.Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (y : (sysΩ2 (ellE ℓ h) hfin).L)
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) (k : ℕ)
    (Ck : katoLCResDecomp.obj (katoNATA T ρ hc k) ⟶ torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k)
    (hC : ∀ t₀ : T, ((show ellTorsion (ellE ℓ h) (Ωp 2) k from
        DiscMod.tauMap Ck (katoLTPi ρ hc hact k t₀)) : ellPoints (ellE ℓ h) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
          (ellTateProj (Ecurve ℓ) katoGTOmega k (Φ t₀) : ellPoints (Ecurve ℓ) katoGTOmega)))
    (hy : y.1 k = galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) 1
      ((katoKLHqExtEquiv 1 (katoLCResDecomp.obj (katoNATA T ρ hc k))
          ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k)).comp
        (CategoryTheory.Abelian.Ext.mk₀ ((toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.map Ck)) (add_zero 1))) :
    TauCeti.ContCohomology.explicitCoeff1 (Gp 2)
        (DiscMod.tauV (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k))
        (tauLevel hh hr hs hs0 hrs hact' k) continuous_of_discreteTopology
        (ext1Equiv (Gp 2) (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) (y.1 k)) =
      TauCeti.ContCohomology.explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)
        (katoRLevelMap ρ hc (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hΦ k) continuous_of_discreteTopology
        ((TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
          (katoLTLevel ρ hc k)).symm
          (katoLocLayerContEquiv 1 (katoNATA T ρ hc) k
            ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k))) := by
  rw [ext1Equiv_tors_of_layer ρ hc k Ck _ (y.1 k) hy]
  refine (tauLevel_H1Map hh hr hs hs0 hrs hact' ρ hc hact hΦ k Ck hC _).trans ?_
  exact congrArg (TauCeti.ContCohomology.explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)
      (katoRLevelMap ρ hc (rhoPrime (ℓ := ℓ) hs hs0) (rhoPrime_cont hs hs0) hΦ k) continuous_of_discreteTopology)
    (katoLocLayerContEquiv_ext1Equiv (katoNATA T ρ hc) k _).symm

include hrs hact' in
/-- **S4 from the layer formula** (the integral class identity in `H¹(T₂E′(χ))`): `H¹(τ′)(β_h y) = H¹(Φ)(katoRPhi x)`
whenever every layer of `y` is `galoisExtEquiv` of the class of the corresponding layer of `x` followed by a coefficient
map `Cₖ` with the points formula `hC`. -/
theorem tauPrime_beta_eq_map_phi_of_layers
    (hfin : ∀ n, Finite (CategoryTheory.Abelian.Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (y : (sysΩ2 (ellE ℓ h) hfin).L)
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc))
    (Ck : ∀ k, katoLCResDecomp.obj (katoNATA T ρ hc k) ⟶ torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k)
    (hC : ∀ k (t₀ : T), ((show ellTorsion (ellE ℓ h) (Ωp 2) k from
        DiscMod.tauMap (Ck k) (katoLTPi ρ hc hact k t₀)) : ellPoints (ellE ℓ h) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
          (ellTateProj (Ecurve ℓ) katoGTOmega k (Φ t₀) : ellPoints (Ecurve ℓ) katoGTOmega)))
    (hy : ∀ k, y.1 k = galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 k) 1
      ((katoKLHqExtEquiv 1 (katoLCResDecomp.obj (katoNATA T ρ hc k))
          ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k)).comp
        (CategoryTheory.Abelian.Ext.mk₀ ((toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.map (Ck k))) (add_zero 1))) :
    H1Z.map (T := T2E (ellE ℓ h))
        (T' := katoRTT (rhoPrime (ℓ := ℓ) hs hs0)) (tauPrime hh hr)
        (tauPrime_rtt_equivariant hh hr hs hs0 hrs) (continuous_tauPrime hh hr)
        (katoBetaH (ellE ℓ h) hfin y) =
      H1Z.map (T := katoRTT ρ) (T' := katoRTT (rhoPrime (ℓ := ℓ) hs hs0)) Φ (katoRTT_equivariant ρ _ hΦ)
        (IsModuleTopology.continuous_of_linearMap Φ) (katoRPhi ρ hc hact x) :=
  tauPrime_beta_eq_map_phi' hh hr hs hs0 hrs hact' ρ hc hact hΦ hfin y x fun k =>
    hlayer_of_layer hh hr hs hs0 hrs hact' ρ hc hact hΦ hfin y x k (Ck k) (hC k) (hy k)

end Assembly

end Levels

end ZInQ.Manuscript.RC.Even.ExpStar
