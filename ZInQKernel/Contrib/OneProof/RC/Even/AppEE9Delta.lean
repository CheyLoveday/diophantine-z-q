import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9ConeNat

/-! # The connecting map of the unit sequence is the projection of the positive complex

For a short exact sequence `S` of `ℤ`-indexed cochain complexes, the map `H^{n₀}(cone S.f) → H^{n₁}(S.X₁)`
induced by the third morphism of the cone triangle is `descShortComplex` followed by the connecting
map of `S` (`coneToSource_eq_desc_δ`; no sign). Consequently, under `posCoindIso`, the connecting
map `H^q(C(G, Q(A))) → H^{q+1}(C(G, A))` of the unit sequence is the projection
`H^{q+1}(C⁺(A)) → H^{q+1}(C(G, A))` of the positive complex (`posCoindIso_hom_fiberToSource`).
-/

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT

namespace ZInQ.Manuscript.RC.Even.AppE

section Generic

variable {C : Type*} [Category C] [Abelian C]

/-- **The cone triangle's connecting map is `descShortComplex` followed by `δ`.** -/
theorem coneToSource_eq_desc_δ {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    coneToSource S.f n₀ n₁ h =
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex S) n₀ ≫
        hS.δ n₀ n₁ h := by
  have h1 := homologyFunctorFactors_hom_coneToSource S.f n₀ n₁ h
  have h2 := CochainComplex.mappingCone.homologySequenceδ_triangleh hS n₀ n₁ h
  have h4 : (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n₀).hom.app
      (CochainComplex.mappingCone S.f) ≫ coneToSource S.f n₀ n₁ h =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n₀).hom.app
        (CochainComplex.mappingCone S.f) ≫
        HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex S) n₀ ≫
          hS.δ n₀ n₁ h := by
    rw [h1]
    erw [h2]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  exact ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app
    (CochainComplex.mappingCone S.f)).cancel_iso_hom_left _ _ |>.1 h4

/-- The map of cones over `(𝟙, s)` commutes with the cone triangles' connecting maps. -/
theorem homologyMap_map_coneToSource {K L P : CochainComplex C ℤ} (u : K ⟶ L) (r : K ⟶ P)
    (s : L ⟶ P) (hc : u ≫ s = 𝟙 K ≫ r) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    HomologicalComplex.homologyMap (CochainComplex.mappingCone.map u r (𝟙 K) s hc) n₀ ≫
        coneToSource r n₀ n₁ h = coneToSource u n₀ n₁ h := by
  have h3 := (CochainComplex.mappingCone.triangleMap u r (𝟙 K) s hc).comm₃
  have h3' : (CochainComplex.mappingCone.triangle u).mor₃ =
      CochainComplex.mappingCone.map u r (𝟙 K) s hc ≫ (CochainComplex.mappingCone.triangle r).mor₃ := by
    have h5 := h3
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h5
    exact h5
  have e1 := (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap_comp'
    (CochainComplex.mappingCone.map u r (𝟙 K) s hc) (CochainComplex.mappingCone.triangle r).mor₃ n₀ n₁
    (by omega)
  dsimp only [coneToSource]
  rw [h3']
  exact e1.symm

end Generic

section Unit

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G) [Finite H] (A : DiscMod G)

/-- **Under `posCoindIso`, the connecting map of the unit sequence is the projection of `C⁺`.** -/
theorem posCoindIso_hom_fiberToSource (q : ℤ) :
    (posCoindIso H A q).hom ≫ fiberToSource (resMapD H A) (q + 1) =
      (posSESZ_shortExact H A).δ q (q + 1) rfl := by
  have := quasiIso_posConeDesc H A
  rw [posCoindIso_hom, fiberToSource_eq (resMapD H A) (q + 1) q rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [homologyMap_map_coneToSource (posUnitZ H A) (resMapD H A) (posShZ H A)
    (posUnitZ_comp_posShZ H A) q (q + 1) rfl]
  rw [show coneToSource (posUnitZ H A) q (q + 1) rfl =
      HomologicalComplex.homologyMap (posConeDesc H A) q ≫ (posSESZ_shortExact H A).δ q (q + 1) rfl from
    coneToSource_eq_desc_δ (posSESZ_shortExact H A) q (q + 1) rfl]
  exact IsIso.inv_hom_id_assoc _ _

end Unit

end ZInQ.Manuscript.RC.Even.AppE
