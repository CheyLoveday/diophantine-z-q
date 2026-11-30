import ZInQKernel.Contrib.OneProof.K16KatoChiPart
import ZInQKernel.Contrib.OneProof.ExtOneContH1

/-! # Layers of the continuous comparison, maps of lattices, and the `χ`-part

For a finite free `ℤ₂`-lattice `T` with a `KatoContinuous` action `ρ` of `Gal(ℚ̄/ℚ)` (restricted to
`G₂ = Gal(Ω₂/ℚ₂)` through `katoLCIota`), `katoRPhi ρ hc hact` identifies `lim_k H¹(Spec ℚ₂, (Res_ι (T/2^k T))~)`
with `H1Z (katoRTT ρ)`, and `katoRRed ρ hc hact k` reads a class of `H1Z` in the explicit `H¹(G₂, T/2^k T)`.

* `katoNodeRed_phi`: the `k`-th reduction of `katoRPhi x` is the `k`-th layer of `x`, through Kato's
  `H¹ ≃ Ext¹` (`katoKLHqExtEquiv`) and `Ext¹ ≃ H¹_cts` (`katoKLExtContEquiv`), read in the explicit model.
* `katoNodeRed_map`: for an equivariant `u : T → T'` (any second lattice), the `k`-th reduction of
  `H1Z.map u (katoRPhi x)` is the map of levels `u_k` applied to the same layer.
* `katoNodeLayers_injective`: a class of `H1Z (katoRTT ρ)` is determined by its reductions.
* `katoRTT_isContAct` and `katoRH1Transport_eq_toExplicit`: the transport `H¹(G₂, T) ≃ H1Z` agrees with the
  interface's own `H1Z.toExplicit` followed by restriction along `GK 2 ⊥ → G₂` (the identity of groups).
* `katoExt1Equiv_comp_mk₀`, `katoGalExtEquiv_comp_mk₀`: coefficient naturality of the coinduction comparison
  `ext1Equiv` and of `galoisExtEquiv`, in the `comp (Ext.mk₀ f)` form.
* `katoLocLayerContEquiv_eq` (the levelwise comparison unfolded) and `katoLTPi_apply`.
* For the node's lattice `katoShapT L.L D`: `katoNodeTZ L D` (the lattice of `katoH1locNatV L D`), with
  `katoNodeTZ_isContAct`, and `katoH1locNatLCont_one_tmul`: the rational comparison on `1 ⊗ x` is the
  rationalization of the integral class `katoRPhi x`.
* `katoNATAHom_comp` and `katoChiPartLvl0_factor`: Kato's levelwise `χ`-part `katoChiPartLvl0` is `H¹` of the
  `χ`-projection `katoChiProjT` followed by `H¹` of the curve identification `katoTateIncl`.
* `katoNodeRed_phiLat`: the reduction formula at `u = katoPhiLat` into `T₂E′(χ)`.
* `katoDyE_mk`, `katoDyE_katoLTPi`: Kato's tower isomorphism sends the reduction of `t ∈ T₂E′(χ)` to its
  twisted torsion point.
* `katoDiscHomMk`: a morphism of discrete modules from an equivariant additive map. -/

open CategoryTheory TauCeti.ContCohomology ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.Tate22 IsLocalRing
open ZInQ.Contrib.PAdicHodge
open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleFieldGalois ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] katoLTLevelAddCommGroup katoLTLevelTop katoLTLevelAction katoLTLevel_discreteTopology
  katoLTLevel_isTopologicalAddGroup katoLTLevel_continuousSMul katoLT_isTopologicalAddGroup
  IsModuleTopology.toContinuousSMul

section Layer

variable (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))

/-- The levelwise comparison is `Ext¹ ≃ H¹_cts` after Kato's `H¹ ≃ Ext¹`. -/
theorem katoLocLayerContEquiv_eq (m : ℕ) (y : katoLocLayer 1 A m) :
    katoLocLayerContEquiv 1 A m y =
      katoKLExtContEquiv 1 (katoLCResDecomp.obj (A m)) (katoKLHqExtEquiv 1 (katoLCResDecomp.obj (A m)) y) :=
  rfl

end Layer

section Generic

variable {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
  (ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')) (hc' : KatoContinuous T' ρ')
  {u : T →ₗ[ℤ_[2]] T'}
  [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  [TopologicalSpace T'] [IsModuleTopology ℤ_[2] T'] [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T']
  (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T'), σ • x = ρ' (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T'] [Module.Free ℤ_[2] T'] [Module.Finite ℤ_[2] T']

/-- **The `k`-th reduction of `katoRPhi x` is the `k`-th layer of `x`**, through the levelwise comparison
`katoLocLayerContEquiv` (`H¹ ≃ Ext¹ ≃ H¹_cts`, `katoLocLayerContEquiv_eq`). -/
theorem katoNodeRed_phi (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) (k : ℕ) :
    katoRRed ρ hc hact k (katoRPhi ρ hc hact x) =
      (explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)).symm
        (katoLocLayerContEquiv 1 (katoNATA T ρ hc) k
          ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k)) := by
  refine (AddEquiv.eq_symm_apply _).2 ?_
  have h1 : katoRRed ρ hc hact k (katoRPhi ρ hc hact x) =
      explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T (katoLTPi ρ hc hact k)
        (tate22_continuous_of_free (katoLTPi_ker ρ hc hact) k) (katoLocLimH1Equiv ρ hc hact x) :=
    katoRRed_phi ρ hc hact x k
  rw [h1]
  exact katoLocLimH1Equiv_layer ρ hc hact x k

/-- **Maps of lattices at the layers**: for an equivariant `u : T → T'`, the `k`-th reduction of
`H1Z.map u (katoRPhi x)` is the level map `u_k` applied to the `k`-th layer of `x`. -/
theorem katoNodeRed_map (hu : KatoEquivariant u ρ ρ')
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) (k : ℕ) :
    katoRRed ρ' hc' hact' k
        (H1Z.map (T := katoRTT ρ) (T' := katoRTT ρ') u (katoRTT_equivariant ρ ρ' hu)
          (IsModuleTopology.continuous_of_linearMap u) (katoRPhi ρ hc hact x)) =
      explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k) (katoRLevelMap ρ hc ρ' hc' hu k)
        continuous_of_discreteTopology
        ((explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)).symm
          (katoLocLayerContEquiv 1 (katoNATA T ρ hc) k
            ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k))) := by
  rw [katoRRed_map ρ hc ρ' hc' hact hact' hu, katoNodeRed_phi]

omit [IsModuleTopology ℤ_[2] T] [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T]
  [Module.Finite ℤ_[2] T] [TopologicalSpace T] in
/-- The `k`-th reduction is the quotient map `T → T ⧸ 2^k T`. -/
theorem katoLTPi_apply (k : ℕ) (x : T) : katoLTPi ρ hc hact k x = katoNATMk T ρ k x :=
  rfl

omit [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] in
/-- **Layer determination**: a class of `H1Z (katoRTT ρ)` is determined by its reductions (Tate (2.2)). -/
theorem katoNodeLayers_injective [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] {z z' : H1Z (katoRTT ρ)}
    (h : ∀ k, katoRRed ρ hc hact k z = katoRRed ρ hc hact k z') : z = z' :=
  katoRRed_injective ρ hc hact h

include hact in
omit [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] in
/-- `katoRTT ρ` acts continuously (the interface's `IsContAct`). -/
theorem katoRTT_isContAct : IsContAct (katoRTT ρ) := by
  have h : (fun x : GK 2 ⊥ × T => ρ (katoLCIota (katoRGofGK x.1)) x.2) =
      fun x => katoRGofGK x.1 • x.2 := funext fun x => (hact _ _).symm
  change Continuous fun x : GK 2 ⊥ × T => ρ (katoLCIota (katoRGofGK x.1)) x.2
  rw [h]
  exact continuous_smul.comp ((katoRGofGK_continuous.comp continuous_fst).prodMk continuous_snd)

/-- `GK 2 ⊥ → G₂` as a continuous homomorphism (the identity of groups). -/
def katoRGofGKₜ : GK 2 ⊥ →ₜ* (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  { toMonoidHom := katoRGofGK, continuous_toFun := katoRGofGK_continuous }

include hact in
omit [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] in
/-- **The transport is the interface's `H1Z.toExplicit`** followed by restriction along `GK 2 ⊥ → G₂`:
for `z : H1Z (katoRTT ρ)`, `H1Z.toExplicit z = Res ((katoRH1Transport ρ hact).symm z)`. -/
theorem katoRH1Transport_eq_toExplicit (z : H1Z (katoRTT ρ)) :
    H1Z.toExplicit (katoRTT ρ) (katoRTT_isContAct ρ hact) z =
      @explicitMap1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) _ _ T _ _ _ _ _ (GK 2 ⊥) _ _ (katoRTT ρ)
        (katoRTT ρ).hV1 (katoRTT ρ).hV3 _ (TopRep.distribMulAction (katoRTT ρ))
        (continuousSMul_of_isContAct (katoRTT ρ) (katoRTT_isContAct ρ hact)) katoRGofGKₜ
        (AddMonoidHom.id T) continuous_id (fun g t => hact (katoRGofGK g) t)
        ((katoRH1Transport ρ hact).symm z) := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    refine (H1R.toExplicit_mk _ _ c).trans ?_
    refine Eq.trans ?_ (@explicitMap1_mk (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) _ _ T _ _ _ _ _ (GK 2 ⊥) _ _
      (katoRTT ρ) (katoRTT ρ).hV1 (katoRTT ρ).hV3 _ (TopRep.distribMulAction (katoRTT ρ))
      (continuousSMul_of_isContAct (katoRTT ρ) (katoRTT_isContAct ρ hact)) katoRGofGKₜ
      (AddMonoidHom.id T) continuous_id (fun g t => hact (katoRGofGK g) t) _).symm
    exact congrArg _ (Subtype.ext rfl)

end Generic

section ExtNat

open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT

/-- **Coefficient naturality of the coinduction comparison `ext1Equiv`**, in the `comp (Ext.mk₀ f)` form
(`DiscMod.H1Map f` is `explicitCoeff1` of the coefficient map). -/
theorem katoExt1Equiv_comp_mk₀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [HasExt.{0} (DiscMod G)] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {A B : DiscMod G} (f : A ⟶ B) (e : Abelian.Ext.{0} (trivialZDisc G) A 1) :
    ext1Equiv G B (e.comp (Abelian.Ext.mk₀ f) (add_zero 1)) = DiscMod.H1Map f (ext1Equiv G A e) := by
  rw [← ext1Equiv_extMap, extMap_apply]

/-- **Coefficient naturality of `galoisExtEquiv`**. -/
theorem katoGalExtEquiv_comp_mk₀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    [Algebra.IsSeparable K Ω] [HasExt.{0} (DiscMod (Ω ≃ₐ[K] Ω))] {M M' : DiscMod (Ω ≃ₐ[K] Ω)} (f : M ⟶ M') (n : ℕ)
    (e : Abelian.Ext.{0} (trivialZ (Ω ≃ₐ[K] Ω)) ((toFieldDiscreteGMod K Ω).functor.obj M) n) :
    galoisExtEquiv K Ω M' n (e.comp (Abelian.Ext.mk₀ ((toFieldDiscreteGMod K Ω).functor.map f)) (add_zero n)) =
      (galoisExtEquiv K Ω M n e).comp (Abelian.Ext.mk₀ f) (add_zero n) :=
  (toFieldDiscreteGMod K Ω).toAdjunction.extEquiv_naturality_right₀ e _

end ExtNat

section NATA

/-- **Composition of coefficient maps at a level**: `(ψ ∘ φ)_m = φ_m ≫ ψ_m`. -/
theorem katoNATAHom_comp {T T' T'' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
    [AddCommGroup T''] [Module ℤ_[2] T'']
    {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)} {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
    {ρ'' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T'' →ₗ[ℤ_[2]] T'')}
    (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ') (hc'' : KatoContinuous T'' ρ'')
    {φ : T →ₗ[ℤ_[2]] T'} {ψ : T' →ₗ[ℤ_[2]] T''} (hφ : KatoEquivariant φ ρ ρ') (hψ : KatoEquivariant ψ ρ' ρ'')
    (hφψ : KatoEquivariant (ψ ∘ₗ φ) ρ ρ'') (m : ℕ) :
    katoNATAHom hc hc'' hφψ m = katoNATAHom hc hc' hφ m ≫ katoNATAHom hc' hc'' hψ m := by
  ext x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (katoNATAHom_apply hc hc'' hφψ m y).trans
    ((katoNATAHom_apply hc' hc'' hψ m (φ y)).symm.trans
      (congrArg (AddCommGrpCat.Hom.hom (katoNATAHom hc' hc'' hψ m).hom.hom) (katoNATAHom_apply hc hc' hφ m y).symm))

end NATA

section Node

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology katoShapAction
  katoShapT_continuousSMul

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} (L : KatoLattice W) (D : ℕ+)

/-- **The node's lattice** `katoShapT L.L D` as a topological `ℤ₂`-representation of `GK 2 ⊥`; its rational
representation is `katoH1locNatV L D`. -/
abbrev katoNodeTZ : TopRep.{0} ℤ_[2] (GK 2 ⊥) := katoRTT (katoShapRho L.L (katoL1Rep W L) D)

theorem katoNodeTZ_isContAct : IsContAct (katoNodeTZ L D) :=
  katoRTT_isContAct (katoShapRho L.L (katoL1Rep W L) D) fun _ _ => rfl

/-- **The rational comparison on an integral class**: `katoH1locNatLCont L D (1 ⊗ x)` is the
rationalization of `katoRPhi x`, for `ρ = katoShapRho L.L (katoL1Rep W L) D` (the integral classes of the node are
`katoRPhi ρ (katoShapCont D (katoL1Cont L)) _`, valued in `H1Z (katoNodeTZ L D)`). -/
theorem katoH1locNatLCont_one_tmul
    (x : katoLocLim 1 (katoNATA (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D)
      (katoShapCont (D : ℕ) (katoL1Cont L))) (katoNATτ (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D)
      (katoShapCont (D : ℕ) (katoL1Cont L))) (katoNATA_tors _ _ _)) :
    katoH1locNatLCont L D (1 ⊗ₜ x) = katoRRat (katoShapRho L.L (katoL1Rep W L) D)
      (katoRPhi (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont (D : ℕ) (katoL1Cont L)) (fun _ _ => rfl) x) := by
  have h := katoRCont_tmul (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont (D : ℕ) (katoL1Cont L))
    (fun _ _ => rfl) 1 x
  rw [one_smul] at h
  have e1 : katoH1locNatLCont L D (1 ⊗ₜ x) = katoRCont (katoShapRho L.L (katoL1Rep W L) D)
      (katoShapCont (D : ℕ) (katoL1Cont L)) (fun _ _ => rfl) (1 ⊗ₜ x) := rfl
  rw [e1, h]

end Node

section ChiPart

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **Kato's levelwise `χ`-part factors**: `katoChiPartLvl0` is `H¹` of the `χ`-projection `katoChiProjT`
(into `L(1)(χ)`) followed by `H¹` of the curve identification `katoTateIncl` (into `T₂E′(χ)`). The continuity
of `L(1)(χ)` and the equivariance of `katoTateIncl` are hypotheses. -/
theorem katoChiPartLvl0_factor (Z : KatoZetaData W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D' : ℕ+) (hodd : Odd (D' : ℕ))
    (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (ψ : (ZMod D')ˣ →* ℤˣ)
    (hψN : ∀ σ, χ σ = katoCrtChar (Nat.toPNat' (4 * (D' : ℕ))) D' (katoToPNat'_four D') hodd ψ₄ ψ
      (katoCycD (Nat.toPNat' (4 * (D' : ℕ))) σ))
    (hcTw : KatoContinuous Z.L.L (katoL1RepTw Z.L (Nat.toPNat' (4 * (D' : ℕ)))
      (katoCrtChar (Nat.toPNat' (4 * (D' : ℕ))) D' (katoToPNat'_four D') hodd ψ₄ ψ)))
    (hTate : KatoEquivariant (katoTateIncl Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L))
      (katoL1RepTw Z.L (Nat.toPNat' (4 * (D' : ℕ)))
        (katoCrtChar (Nat.toPNat' (4 * (D' : ℕ))) D' (katoToPNat'_four D') hodd ψ₄ ψ))
      (katoRTTwistRep E' χ)) (m : ℕ) :
    katoChiPartLvl0 Z χ hχ D' hodd ψ₄ ψ hψN m =
      (katoKLHq 1).map (katoLCResDecomp.map (katoNATAHom (katoShapCont (Nat.toPNat' (4 * (D' : ℕ)))
        (katoL1Cont Z.L)) hcTw (katoChiProjT_equivariant Z.L _ _) m)) ≫
      (katoKLHq 1).map (katoLCResDecomp.map (katoNATAHom hcTw (katoRTTwistRep_cont χ hχ) hTate m)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← katoNATAHom_comp]
  rfl

end ChiPart

section PhiLat

open ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

attribute [local instance] katoShapT_free katoShapT_finite katoShapTTop katoShapT_isModuleTopology katoShapAction
  katoShapT_continuousSMul free_ellTate finite_ellTate

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} (L : KatoLattice W) (D : ℕ+)
  (cE : ℕ) (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (ψ : (ZMod D)ˣ →* ℤˣ)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hχψ : ∀ σ, χ σ = ψ (katoCycD D σ))
  [IsModuleTopology ℤ_[2] (ellTate E' katoGTOmega)]
  [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate E' katoGTOmega)]
  (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : ellTate E' katoGTOmega),
    σ • x = katoRTTwistRep E' χ (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate E' katoGTOmega)]

/-- **The reduction formula at `u = katoPhiLat`** (Kato's coefficient map into `T₂E′(χ)`, the lattice index
inside it): the `k`-th reduction of `H1Z.map Φ_ψ (katoRPhi x)` is `(Φ_ψ)_k` applied to the `k`-th layer of `x`. -/
theorem katoNodeRed_phiLat
    (x : katoLocLim 1 (katoNATA (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D)
      (katoShapCont (D : ℕ) (katoL1Cont L))) (katoNATτ (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D)
      (katoShapCont (D : ℕ) (katoL1Cont L))) (katoNATA_tors _ _ _)) (k : ℕ) :
    katoRRed (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) hact' k
        (H1Z.map (T := katoRTT (katoShapRho L.L (katoL1Rep W L) D)) (T' := katoRTT (katoRTTwistRep E' χ))
          (katoPhiLat L cE idx ψ)
          (katoRTT_equivariant _ _ (katoPhiLat_equivariant L cE idx ψ χ hχψ))
          (IsModuleTopology.continuous_of_linearMap (katoPhiLat L cE idx ψ))
          (katoRPhi (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont (D : ℕ) (katoL1Cont L)) (fun _ _ => rfl) x)) =
      explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
        (katoLTLevel (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont (D : ℕ) (katoL1Cont L)) k)
        (katoRLevelMap _ (katoShapCont (D : ℕ) (katoL1Cont L)) _ (katoRTTwistRep_cont χ hχ)
          (katoPhiLat_equivariant L cE idx ψ χ hχψ) k)
        continuous_of_discreteTopology
        ((explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
          (katoLTLevel (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont (D : ℕ) (katoL1Cont L)) k)).symm
          (katoLocLayerContEquiv 1 (katoNATA (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D)
            (katoShapCont (D : ℕ) (katoL1Cont L))) k
            ((x : katoLocPi 1 _ (katoNATA_tors _ _ _)) k))) :=
  katoNodeRed_map _ _ _ _ (fun _ _ => rfl) hact' _ x k

end PhiLat

section TwistLevels

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16CoeffSheaf

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **The levels of `T₂E′(χ)` are the twisted torsion points**: Kato's tower isomorphism `katoDyE` sends the
class of `t` modulo `2^m` to the twisted projection `ellTateProjTwist E′ m χ t`. -/
theorem katoDyE_mk (m : ℕ) (t : ellTate E' Qb) :
    (katoDyE χ hχ m).hom.hom.hom (katoNATMk _ (katoRTTwistRep E' χ) m t) = ellTateProjTwist E' Qb m χ t :=
  ellTateLevelEquivTwist_mk E' Qb m χ t

/-- `katoDyE_mk` on the `m`-th reduction `katoLTPi` of `T₂E′(χ)`. -/
theorem katoDyE_katoLTPi [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (ellTate E' Qb)]
    (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : ellTate E' Qb),
      σ • x = katoRTTwistRep E' χ (katoLCIota σ) x) (m : ℕ) (t : ellTate E' Qb) :
    (katoDyE χ hχ m).hom.hom.hom (katoLTPi (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) hact' m t) =
      ellTateProjTwist E' Qb m χ t :=
  katoDyE_mk χ hχ m t

end TwistLevels

section DiscHom

open ZInQ.Contrib.HochschildSerre

/-- A morphism of discrete modules from an additive map commuting with the actions. -/
def katoDiscHomMk {G : Type} [Group G] [TopologicalSpace G] {M N : DiscMod G} (f : M.obj.V →+ N.obj.V)
    (hf : ∀ (g : G) (x : M.obj.V), f ((M.obj.ρ g).asHom.hom x) = (N.obj.ρ g).asHom.hom (f x)) : M ⟶ N :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom f
      comm := fun g => by
        ext x
        exact hf g x }

theorem katoDiscHomMk_apply {G : Type} [Group G] [TopologicalSpace G] {M N : DiscMod G} (f : M.obj.V →+ N.obj.V)
    (hf : ∀ (g : G) (x : M.obj.V), f ((M.obj.ρ g).asHom.hom x) = (N.obj.ρ g).asHom.hom (f x)) (x : M.obj.V) :
    (katoDiscHomMk f hf).hom.hom.hom x = f x :=
  rfl

end DiscHom

end ZInQ.Manuscript.RC.KatoSupport
