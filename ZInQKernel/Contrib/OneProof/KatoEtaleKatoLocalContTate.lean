import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalCont
import ZInQKernel.Contrib.OneProof.Tate22H1

/-! # Kato's local `H¹` at `2` of a lattice as continuous `H¹` of the lattice

Let `T` be a finite free `ℤ₂`-module with a `Gal(ℚ̄/ℚ)`-action `ρ`, continuous in the sense of
`KatoContinuous`, `A_k = T/2^k T` (`katoNATA`, transitions `katoNATτ`), and let `G₂ = Gal(Ω₂/ℚ₂)` act on
`T` through the decomposition map `ι = katoLCIota`.

* `katoLTLevel ρ hc k`: the discrete `G₂`-module `Res_ι A_k` as a type (the carrier used by `discModToTopRep`),
  with its group structure, discrete topology and `G₂`-action (definitions, used as local instances);
  `katoLTTrans ρ hc k`, the transitions; `katoLTLevel_finite`.
* The action of `G₂` on `T` and the topology of `T` are instance arguments, together with the hypothesis
  `hact : ∀ σ x, σ • x = ρ (ι σ) x` and `[IsModuleTopology ℤ₂ T]`. `katoLTAction ρ` is that action (a
  definition, `katoLTAction_smul`), and `katoLT_continuousSMul` shows it is continuous for the module topology.
* `katoLTPi ρ hc hact k : T →+[G₂] katoLTLevel ρ hc k`, the reduction modulo `2^k`, with `katoLTPi_trans`,
  `katoLTPi_surjective` and `katoLTPi_ker` (the kernel is `𝔪^k T = 2^k T`).
* **`katoLocLimH1Equiv ρ hc hact : lim_k H¹(Spec ℚ₂, (Res_ι A_k)~) ≃+ H¹(G₂, T)`** (continuous cochains,
  explicit inhomogeneous model `TauCeti.ContCohomology.H1`): `katoLocLimContEquiv` (étale `H¹` as continuous
  `H¹`, levelwise), followed by the inverse of Tate's comparison `tate22H1FreeCont` (Tate 1976, (2.2), degree one).
* `katoLocLimH1Equiv_layer` (the `k`-th reduction of the image is the `k`-th layer) and `katoLocLimH1Equiv_smul`:
  `a ∈ ℤ₂`, acting on the `k`-th level by `a mod 2^k`, acts on the `k`-th reduction of the image in the same way. -/

open CategoryTheory TauCeti.ContCohomology ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.Tate22 IsLocalRing

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleFieldGalois ZInQ.Manuscript.RC.Even.AppE

section Levels

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)

/-- The `k`-th level `Res_ι (T/2^k T)`, a discrete `G₂`-module. -/
abbrev katoLTRes (k : ℕ) : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  katoLCResDecomp.obj (katoNATA T ρ hc k)

/-- The `k`-th level as a type. -/
abbrev katoLTLevel (k : ℕ) : Type := DiscModCarrier (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTRes ρ hc k)

/-- The group structure of the `k`-th level. -/
abbrev katoLTLevelAddCommGroup (k : ℕ) : AddCommGroup (katoLTLevel ρ hc k) :=
  instAddCommGroupDiscModCarrier _ (katoLTRes ρ hc k)

attribute [local instance] katoLTLevelAddCommGroup

/-- The (discrete) topology of the `k`-th level. -/
abbrev katoLTLevelTop (k : ℕ) : TopologicalSpace (katoLTLevel ρ hc k) :=
  instTopologicalSpaceDiscModCarrier _ (katoLTRes ρ hc k)

attribute [local instance] katoLTLevelTop

/-- The `G₂`-action on the `k`-th level. -/
abbrev katoLTLevelAction (k : ℕ) :
    DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k) :=
  instDistribMulActionDiscModCarrier _ (katoLTRes ρ hc k)

attribute [local instance] katoLTLevelAction

theorem katoLTLevel_discreteTopology (k : ℕ) : DiscreteTopology (katoLTLevel ρ hc k) :=
  instDiscreteTopologyDiscModCarrier _ (katoLTRes ρ hc k)

attribute [local instance] katoLTLevel_discreteTopology

/-- The levels are topological groups (they are discrete). -/
theorem katoLTLevel_isTopologicalAddGroup (k : ℕ) : IsTopologicalAddGroup (katoLTLevel ρ hc k) :=
  { continuous_add := continuous_of_discreteTopology, continuous_neg := continuous_of_discreteTopology }

/-- The action of `G₂` on the levels is continuous (the stabilizers are open). -/
theorem katoLTLevel_continuousSMul (k : ℕ) :
    ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k) :=
  (discModToTopRep_isSmoothDiscrete (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTRes ρ hc k)).continuousSMul

/-- The transitions `Res_ι A_{k+1} → Res_ι A_k`. -/
def katoLTTrans (k : ℕ) :
    katoLTLevel ρ hc (k + 1) →+[katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2] katoLTLevel ρ hc k where
  toFun := discModCarrierMap (katoLCResDecomp.map (katoNATτ T ρ hc k))
  map_smul' := discModCarrierMap_smul (katoLCResDecomp.map (katoNATτ T ρ hc k))
  map_zero' := map_zero (discModCarrierMap (katoLCResDecomp.map (katoNATτ T ρ hc k)))
  map_add' := map_add (discModCarrierMap (katoLCResDecomp.map (katoNATτ T ρ hc k)))

/-- **The levels are finite** for a finitely generated `T`. -/
theorem katoLTLevel_finite [Module.Finite ℤ_[2] T] (k : ℕ) : Finite (katoLTLevel ρ hc k) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[2]) (M := T)
  refine Finite.of_surjective (fun v : Fin n → Fin (2 ^ k) =>
    (katoNATMk T ρ k (∑ i, ((v i : ℕ) : ℤ_[2]) • s i) : katoLTLevel ρ hc k)) ?_
  intro q
  obtain ⟨x, rfl⟩ := katoNATMk_surjective T ρ k q
  have hx : x ∈ Submodule.span ℤ_[2] (Set.range s) := by rw [hs]; trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[2]).1 hx
  refine ⟨fun i => ⟨katoV k (c i), ZMod.val_lt (PadicInt.toZModPow k (c i))⟩, ?_⟩
  change (Submodule.Quotient.mk _ : T ⧸ katoNATPow T k) = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← sub_smul]
  have hmem : ((katoV k (c i) : ℕ) : ℤ_[2]) - c i ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, katoV_cast, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  obtain ⟨d, hd⟩ := hmem
  rw [hd, mul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- **The action of `G₂` on `T`** through `ρ ∘ ι`. -/
abbrev katoLTAction : DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T where
  smul σ x := ρ (katoLCIota σ) x
  one_smul x := by
    change ρ (katoLCIota 1) x = x
    rw [map_one, map_one, Module.End.one_apply]
  mul_smul σ τ x := by
    change ρ (katoLCIota (σ * τ)) x = ρ (katoLCIota σ) (ρ (katoLCIota τ) x)
    rw [map_mul, map_mul, Module.End.mul_apply]
  smul_zero σ := map_zero (ρ (katoLCIota σ))
  smul_add σ := map_add (ρ (katoLCIota σ))

theorem katoLTAction_smul (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T) :
    (katoLTAction ρ).toSMul.smul σ x = ρ (katoLCIota σ) x :=
  rfl

end Levels

section TopologicalGroup

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [TopologicalSpace T] [IsModuleTopology ℤ_[2] T]

/-- A module topology makes `T` a topological group. -/
theorem katoLT_isTopologicalAddGroup : IsTopologicalAddGroup T := IsModuleTopology.isTopologicalAddGroup ℤ_[2] T

end TopologicalGroup

section Reduction

attribute [local instance] katoLTLevelAddCommGroup katoLTLevelTop katoLTLevelAction katoLTLevel_discreteTopology
  katoLTLevel_isTopologicalAddGroup katoLTLevel_continuousSMul katoLT_isTopologicalAddGroup

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
  [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)

include hact in
/-- The reduction `T → Res_ι (T/2^k T)`. -/
def katoLTPi (k : ℕ) : T →+[katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2] katoLTLevel ρ hc k where
  toFun x := katoNATMk T ρ k x
  map_smul' σ x := by
    change katoNATMk T ρ k (σ • x) = katoNATMk T ρ k (ρ (katoLCIota σ) x)
    rw [hact]
  map_zero' := map_zero (Submodule.mkQ (katoNATPow T k))
  map_add' := map_add (Submodule.mkQ (katoNATPow T k))

theorem katoLTPi_trans (k : ℕ) (x : T) :
    katoLTTrans ρ hc k (katoLTPi ρ hc hact (k + 1) x) = katoLTPi ρ hc hact k x :=
  rfl

theorem katoLTPi_surjective (k : ℕ) : Function.Surjective (katoLTPi ρ hc hact k) :=
  katoNATMk_surjective T ρ k

/-- **The kernel of the `k`-th reduction is `𝔪^k T`.** -/
theorem katoLTPi_ker (k : ℕ) (x : T) :
    katoLTPi ρ hc hact k x = 0 ↔ x ∈ (maximalIdeal ℤ_[2] ^ k • ⊤ : Submodule ℤ_[2] T) := by
  rw [tate22_mem_smul_top_iff_two_pow]
  change (Submodule.Quotient.mk x : T ⧸ katoNATPow T k) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

include hc hact in
/-- **The action of `G₂` on `T` is continuous** for the module topology: the topology is induced by the
reductions, and the action on each level is continuous. -/
theorem katoLT_continuousSMul [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] [Module.Free ℤ_[2] T]
    [Module.Finite ℤ_[2] T] : ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T := by
  have hind := tate22_isInducing_of_free (π := katoLTPi ρ hc hact) (katoLTPi_ker ρ hc hact)
  refine ⟨hind.continuous_iff.2 (continuous_pi fun k => ?_)⟩
  have h : (fun p : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) × T => katoLTPi ρ hc hact k (p.1 • p.2)) =
      fun p => p.1 • katoLTPi ρ hc hact k p.2 := funext fun p => map_smul (katoLTPi ρ hc hact k) p.1 p.2
  change Continuous (fun p : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) × T => katoLTPi ρ hc hact k (p.1 • p.2))
  rw [h]
  exact continuous_smul.comp (continuous_fst.prodMk
    ((tate22_continuous_of_free (π := katoLTPi ρ hc hact) (katoLTPi_ker ρ hc hact) k).comp continuous_snd))

variable [TopologicalSpace T] [IsModuleTopology ℤ_[2] T] [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]

/-- The compatible families of continuous `H¹` of the levels, in Tate's form. -/
def katoLocLimContInvLim :
    katoLocLimCont 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) ≃+
      invLim (fun k => continuousCohomology 1
        (TauCeti.ofDiscreteModule ℤ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)))
        (tate22TransCont (katoLTTrans ρ hc)) where
  toFun y := ⟨y.1, mem_invLim.2 fun k => y.2 k⟩
  invFun y := ⟨y.1, fun k => mem_invLim.1 y.2 k⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

include hact in
/-- **`lim_k H¹(Spec ℚ₂, (Res_ι (T/2^k T))~) ≃+ H¹(G₂, T)`** (continuous cochains). -/
def katoLocLimH1Equiv :
    katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc) ≃+
      H1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T :=
  (katoLocLimContEquiv 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)).trans
    ((katoLocLimContInvLim ρ hc).trans
      (tate22H1FreeCont (π := katoLTPi ρ hc hact) (katoLTPi_trans ρ hc hact) (katoLTPi_surjective ρ hc hact)
        (katoLTPi_ker ρ hc hact) (katoLTLevel_finite ρ hc)).symm)

/-- The `k`-th reduction of the image is the `k`-th layer, read in the explicit model. -/
theorem katoLocLimH1Equiv_layer
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) (k : ℕ) :
    explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)
        (explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T (katoLTPi ρ hc hact k)
          (tate22_continuous_of_free (katoLTPi_ker ρ hc hact) k) (katoLocLimH1Equiv ρ hc hact x)) =
      katoLocLayerContEquiv 1 (katoNATA T ρ hc) k
        ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k) := by
  have h := tate22H1FreeCont_apply (π := katoLTPi ρ hc hact) (katoLTPi_trans ρ hc hact)
    (katoLTPi_surjective ρ hc hact) (katoLTPi_ker ρ hc hact) (katoLTLevel_finite ρ hc)
    (katoLocLimH1Equiv ρ hc hact x) k
  rw [← h]
  unfold katoLocLimH1Equiv
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

/-- **Compatibility with `ℤ₂`**: `a ∈ ℤ₂` acts on the `k`-th reduction of the image by `a mod 2^k`. -/
theorem katoLocLimH1Equiv_smul (a : ℤ_[2])
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) (k : ℕ) :
    explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T (katoLTPi ρ hc hact k)
        (tate22_continuous_of_free (katoLTPi_ker ρ hc hact) k) (katoLocLimH1Equiv ρ hc hact (a • x)) =
      katoV k a • explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T (katoLTPi ρ hc hact k)
        (tate22_continuous_of_free (katoLTPi_ker ρ hc hact) k) (katoLocLimH1Equiv ρ hc hact x) := by
  apply (explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
    (katoLTLevel ρ hc k)).injective
  rw [map_nsmul, katoLocLimH1Equiv_layer, katoLocLimH1Equiv_layer]
  exact katoLocLimContEquiv_smul 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc) a x k

end Reduction

end ZInQ.Manuscript.RC.KatoSupport
