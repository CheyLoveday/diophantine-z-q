import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTrans

/-!
# Transitivity of base change along `ρ₂ ∘ ρ₁`

Let `ρ₁ : R₁ →+* R₂` and `ρ₂ : R₂ →+* R₃`, and let `τ` be the canonical isomorphism
`extendScalars (ρ₂.comp ρ₁) ≅ extendScalars ρ₁ ⋙ extendScalars ρ₂` (`ModuleCat.extendScalarsComp`),
applied degreewise to complexes (`NatTrans.mapHomologicalComplex τ.hom _`).

* `posTrBaseChangeComp`: the base change maps of positive complexes compose: along `ρ₁` with `μ₁`,
  then along `ρ₂` with `μ₂`, is along `ρ₂ ∘ ρ₁` with `μ₂ ∘ μ₁`, after `τ`.
-/

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.AppE

variable {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] (ρ₁ : R₁ →+* R₂)
  (ρ₂ : R₂ →+* R₃)

/-! ### Cochains -/

section Cochains

attribute [local instance] extendScalars_additive_along scalarsAlong_smulCommClass

variable [TopologicalSpace R₁] [TopologicalSpace R₂] [TopologicalSpace R₃]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable (A₁ : TopRep.{0} R₁ K) (A₂ : TopRep.{0} R₂ K) (A₃ : TopRep.{0} R₃ K)
  [DiscreteTopology A₁.V] [DiscreteTopology A₂.V] [DiscreteTopology A₃.V]
  (θ₁ : TensorProduct R₁ (ScalarsAlong ρ₁) A₁.V →ₗ[R₂] A₂.V)
  (θ₂ : TensorProduct R₂ (ScalarsAlong ρ₂) A₂.V →ₗ[R₃] A₃.V)
  (θ₁₂ : TensorProduct R₁ (ScalarsAlong (ρ₂.comp ρ₁)) A₁.V →ₗ[R₃] A₃.V)

/-- PROVED: `resAlong` for `ρ₂` after `resAlong` for `ρ₁`, on `1 ⊗ (1 ⊗ w)`, is `resAlong` for
`ρ₂ ∘ ρ₁` on `1 ⊗ w`, as soon as this holds for the coefficients. -/
theorem posTr_resAlong_comp (h : ∀ a : A₁.V, θ₂ (scalarsAlongOf ρ₂ 1 ⊗ₜ
      θ₁ (scalarsAlongOf ρ₁ 1 ⊗ₜ a)) = θ₁₂ (scalarsAlongOf (ρ₂.comp ρ₁) 1 ⊗ₜ a)) :
    ∀ (m : ℕ) (w : (A₁.resolutionX m).V),
      resAlong ρ₂ A₂ A₃ θ₂ m (scalarsAlongOf ρ₂ 1 ⊗ₜ resAlong ρ₁ A₁ A₂ θ₁ m (scalarsAlongOf ρ₁ 1 ⊗ₜ w)) =
        resAlong (ρ₂.comp ρ₁) A₁ A₃ θ₁₂ m (scalarsAlongOf (ρ₂.comp ρ₁) 1 ⊗ₜ w)
  | 0, w => h w
  | m + 1, w => ContinuousMap.ext fun x => posTr_resAlong_comp h m (w x)

variable (hA₁ : TauCeti.IsSmoothDiscrete R₁ A₁) (hA₂ : TauCeti.IsSmoothDiscrete R₂ A₂)
  (hA₃ : TauCeti.IsSmoothDiscrete R₃ A₃)
  (hθ₁ : ∀ (g : K) (s : ScalarsAlong ρ₁) (a : A₁.V), θ₁ (s ⊗ₜ A₁.ρ g a) = A₂.ρ g (θ₁ (s ⊗ₜ a)))
  (hθ₂ : ∀ (g : K) (s : ScalarsAlong ρ₂) (a : A₂.V), θ₂ (s ⊗ₜ A₂.ρ g a) = A₃.ρ g (θ₂ (s ⊗ₜ a)))
  (hθ₁₂ : ∀ (g : K) (s : ScalarsAlong (ρ₂.comp ρ₁)) (a : A₁.V),
    θ₁₂ (s ⊗ₜ A₁.ρ g a) = A₃.ρ g (θ₁₂ (s ⊗ₜ a)))

/-- PROVED: transitivity on the `ℕ`-indexed cochains. -/
theorem posTr_cochainsN_comp (h : ∀ a : A₁.V, θ₂ (scalarsAlongOf ρ₂ 1 ⊗ₜ
      θ₁ (scalarsAlongOf ρ₁ 1 ⊗ₜ a)) = θ₁₂ (scalarsAlongOf (ρ₂.comp ρ₁) 1 ⊗ₜ a)) :
    (NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom _).app (cochainsN A₁) ≫
        ((ModuleCat.extendScalars ρ₂).mapHomologicalComplex _).map
          (cochainsNAlongHom ρ₁ A₁ A₂ hA₁ hA₂ θ₁ hθ₁) ≫ cochainsNAlongHom ρ₂ A₂ A₃ hA₂ hA₃ θ₂ hθ₂ =
      cochainsNAlongHom (ρ₂.comp ρ₁) A₁ A₃ hA₁ hA₃ θ₁₂ hθ₁₂ := by
  refine HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.ExtendScalars.hom_ext fun m => Subtype.ext ?_
  have e0 := ModuleCat.extendScalarsComp_hom_app_one_tmul ρ₁ ρ₂ ((cochainsN A₁).X n) m
  have e1 := invAlong_apply ρ₂ A₂ A₃ hA₂ hA₃ θ₂ hθ₂ n (scalarsAlongOf ρ₂ 1)
    (invAlong ρ₁ A₁ A₂ hA₁ hA₂ θ₁ n (scalarsAlongOf ρ₁ 1 ⊗ₜ m))
  have e2 := invAlong_apply ρ₁ A₁ A₂ hA₁ hA₂ θ₁ hθ₁ n (scalarsAlongOf ρ₁ 1) m
  have e3 := invAlong_apply (ρ₂.comp ρ₁) A₁ A₃ hA₁ hA₃ θ₁₂ hθ₁₂ n (scalarsAlongOf (ρ₂.comp ρ₁) 1) m
  have e4 := posTr_resAlong_comp ρ₁ ρ₂ A₁ A₂ A₃ θ₁ θ₂ θ₁₂ h (n + 1) m.1
  change (invAlong ρ₂ A₂ A₃ hA₂ hA₃ θ₂ n (((ModuleCat.extendScalars ρ₂).map
      (ModuleCat.ofHom (invAlong ρ₁ A₁ A₂ hA₁ hA₂ θ₁ n))).hom
        (((ModuleCat.extendScalarsComp ρ₁ ρ₂).hom.app ((cochainsN A₁).X n)).hom
          (scalarsAlongOf (ρ₂.comp ρ₁) 1 ⊗ₜ m)))).1 =
    (invAlong (ρ₂.comp ρ₁) A₁ A₃ hA₁ hA₃ θ₁₂ n (scalarsAlongOf (ρ₂.comp ρ₁) 1 ⊗ₜ m)).1
  exact (congrArg (fun t => (invAlong ρ₂ A₂ A₃ hA₂ hA₃ θ₂ n (((ModuleCat.extendScalars ρ₂).map
    (ModuleCat.ofHom (invAlong ρ₁ A₁ A₂ hA₁ hA₂ θ₁ n))).hom t)).1) e0).trans
      (e1.trans ((congrArg (fun t => resAlong ρ₂ A₂ A₃ θ₂ (n + 1) (scalarsAlongOf ρ₂ 1 ⊗ₜ t)) e2).trans
        (e4.trans e3.symm)))

/-- PROVED: transitivity on the `ℤ`-indexed cochains. -/
theorem posTr_cochainsZ_comp (h : ∀ a : A₁.V, θ₂ (scalarsAlongOf ρ₂ 1 ⊗ₜ
      θ₁ (scalarsAlongOf ρ₁ 1 ⊗ₜ a)) = θ₁₂ (scalarsAlongOf (ρ₂.comp ρ₁) 1 ⊗ₜ a)) :
    (NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom _).app (cochainsZ A₁) ≫
        ((ModuleCat.extendScalars ρ₂).mapHomologicalComplex _).map
          (cochainsZAlongHom ρ₁ A₁ A₂ hA₁ hA₂ θ₁ hθ₁) ≫ cochainsZAlongHom ρ₂ A₂ A₃ hA₂ hA₃ θ₂ hθ₂ =
      cochainsZAlongHom (ρ₂.comp ρ₁) A₁ A₃ hA₁ hA₃ θ₁₂ hθ₁₂ ≫ 𝟙 _ := by
  rw [Category.comp_id]
  dsimp only [cochainsZAlongHom]
  rw [Functor.map_comp, Category.assoc,
    reassoc_of% (extendMapHCIso_naturality (ModuleCat.extendScalars ρ₂) ComplexShape.embeddingUpNat
      (cochainsNAlongHom ρ₁ A₁ A₂ hA₁ hA₂ θ₁ hθ₁)),
    reassoc_of% (posTr_extend_comp ComplexShape.embeddingUpNat (ModuleCat.extendScalars ρ₁)
      (ModuleCat.extendScalars ρ₂) (cochainsN A₁)),
    reassoc_of% (posTr_natTrans_extend ComplexShape.embeddingUpNat
      (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom (cochainsN A₁)),
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    posTr_cochainsN_comp ρ₁ ρ₂ A₁ A₂ A₃ θ₁ θ₂ θ₁₂ hA₁ hA₂ hA₃ hθ₁ hθ₂ hθ₁₂ h]

end Cochains

/-! ### Positive complexes -/

section Positive

attribute [local instance] extendScalars_additive_along scalarsAlong_smulCommClass

variable [TopologicalSpace R₁] [TopologicalSpace R₂] [TopologicalSpace R₃]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (M₁ : Type) [AddCommGroup M₁] [Module R₁ M₁] [DistribMulAction G M₁] [SMulCommClass G R₁ M₁]
  [TopologicalSpace M₁] [DiscreteTopology M₁] [ContinuousSMul R₁ M₁] [ContinuousSMul G M₁]
variable (M₂ : Type) [AddCommGroup M₂] [Module R₂ M₂] [DistribMulAction G M₂] [SMulCommClass G R₂ M₂]
  [TopologicalSpace M₂] [DiscreteTopology M₂] [ContinuousSMul R₂ M₂] [ContinuousSMul G M₂]
variable (M₃ : Type) [AddCommGroup M₃] [Module R₃ M₃] [DistribMulAction G M₃] [SMulCommClass G R₃ M₃]
  [TopologicalSpace M₃] [DiscreteTopology M₃] [ContinuousSMul R₃ M₃] [ContinuousSMul G M₃]
variable (μ₁ : M₁ →+ M₂) (hμ₁ : ∀ (r : R₁) (m : M₁), μ₁ (r • m) = ρ₁ r • μ₁ m)
  (hμ₁G : ∀ (g : G) (m : M₁), μ₁ (g • m) = g • μ₁ m)
  (μ₂ : M₂ →+ M₃) (hμ₂ : ∀ (r : R₂) (m : M₂), μ₂ (r • m) = ρ₂ r • μ₂ m)
  (hμ₂G : ∀ (g : G) (m : M₂), μ₂ (g • m) = g • μ₂ m) (H : Subgroup G) (hH : IsClosed (H : Set G))

/-- PROVED: **transitivity of the base change of positive complexes**, as chain maps. -/
theorem posTrBaseChangeComp :
    (NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom _).app
        (posComplex (TauCeti.ofDiscreteModule R₁ G M₁) H) ≫
      ((ModuleCat.extendScalars ρ₂).mapHomologicalComplex _).map
        (posComplexBaseChangeHom ρ₁ M₁ M₂ μ₁ hμ₁ hμ₁G H hH) ≫
        posComplexBaseChangeHom ρ₂ M₂ M₃ μ₂ hμ₂ hμ₂G H hH =
      posComplexBaseChangeHom (ρ₂.comp ρ₁) M₁ M₃ (μ₂.comp μ₁)
        (fun r m => (congrArg μ₂ (hμ₁ r m)).trans (hμ₂ (ρ₁ r) (μ₁ m)))
        (fun g m => (congrArg μ₂ (hμ₁G g m)).trans (hμ₂G g (μ₁ m))) H hH := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hc : ∀ a : M₁, baseChangeCoeff ρ₂ M₂ M₃ μ₂ hμ₂ (scalarsAlongOf ρ₂ 1 ⊗ₜ
      baseChangeCoeff ρ₁ M₁ M₂ μ₁ hμ₁ (scalarsAlongOf ρ₁ 1 ⊗ₜ a)) =
      baseChangeCoeff (ρ₂.comp ρ₁) M₁ M₃ (μ₂.comp μ₁)
        (fun r m => (congrArg μ₂ (hμ₁ r m)).trans (hμ₂ (ρ₁ r) (μ₁ m)))
        (scalarsAlongOf (ρ₂.comp ρ₁) 1 ⊗ₜ a) := fun a => by
    change (1 : R₃) • μ₂ ((1 : R₂) • μ₁ a) = (1 : R₃) • μ₂ (μ₁ a)
    rw [one_smul R₂ (μ₁ a)]
  exact (posTr_fiber_square (ModuleCat.extendScalars (ρ₂.comp ρ₁)) (ModuleCat.extendScalars ρ₁)
    (ModuleCat.extendScalars ρ₂) (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom
    (resMap (TauCeti.ofDiscreteModule R₁ G M₁) H) (resMap (TauCeti.ofDiscreteModule R₂ G M₂) H)
    _ _ (cochainsZAlongHom_comm ρ₁ _ _ (TauCeti.ofDiscreteModule_isSmoothDiscrete R₁ G M₁)
      (TauCeti.ofDiscreteModule_isSmoothDiscrete R₂ G M₂) (baseChangeCoeff ρ₁ M₁ M₂ μ₁ hμ₁)
      (subgroupInclusion H) (baseChangeCoeff_equivariant ρ₁ M₁ M₂ μ₁ hμ₁ hμ₁G))
    _ _ _ (cochainsZAlongHom_comm ρ₂ _ _ (TauCeti.ofDiscreteModule_isSmoothDiscrete R₂ G M₂)
      (TauCeti.ofDiscreteModule_isSmoothDiscrete R₃ G M₃) (baseChangeCoeff ρ₂ M₂ M₃ μ₂ hμ₂)
      (subgroupInclusion H) (baseChangeCoeff_equivariant ρ₂ M₂ M₃ μ₂ hμ₂ hμ₂G))
    _ _ _ (cochainsZAlongHom_comm (ρ₂.comp ρ₁) _ _ (TauCeti.ofDiscreteModule_isSmoothDiscrete R₁ G M₁)
      (TauCeti.ofDiscreteModule_isSmoothDiscrete R₃ G M₃) _ (subgroupInclusion H)
      (baseChangeCoeff_equivariant (ρ₂.comp ρ₁) M₁ M₃ (μ₂.comp μ₁) _
        (fun g m => (congrArg μ₂ (hμ₁G g m)).trans (hμ₂G g (μ₁ m)))))
    (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (posTr_cochainsZ_comp ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ _ _ hc)
    (posTr_cochainsZ_comp ρ₁ ρ₂ _ _ _ _ _ _ _ _ _ _ _ _ hc)).trans
    (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((congrArg
      (shiftFunctor (CochainComplex (ModuleCat.{0} R₃) ℤ) (-1 : ℤ)).map
        (CochainComplex.mappingCone.map_id _)).trans (CategoryTheory.Functor.map_id _ _))).trans
      (Category.comp_id _)))

end Positive


end ZInQ.Manuscript.RC.Even.AppE
