import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainGroups
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Naturality of `cohomologyToPos` in the coefficients

For a morphism `f : X ⟶ Y` of topological `G`-representations and a subgroup `H ≤ G`, the
connecting map `cohomologyToPos : H^q(H, X) ⟶ H^{q+1}(C⁺(X))` commutes with the coefficient maps:
`coeffMap (f|_H) ≫ cohomologyToPos Y H q = cohomologyToPos X H q ≫ H^{q+1}(posCoeffMap H f)`
(`cohomologyToPos_naturality`). Here `subgroupResHom f H` is the restriction of `f` to `H`, typed on
`TopRep.res`.
-/

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.AppE

section Generic

variable {R : Type} [Ring R] [TopologicalSpace R]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The restriction of a morphism of `G`-representations to a subgroup `H`, typed on `TopRep.res`. -/
noncomputable def subgroupResHom {X Y : TopRep.{0} R G} (f : X ⟶ Y) (H : Subgroup G) :
    TopRep.res (subgroupInclusion H : H →* G) X ⟶ TopRep.res (subgroupInclusion H : H →* G) Y :=
  (TopRep.resFunctor (subgroupInclusion H : H →* G)).map f

/-- PROVED: **naturality of `cohomologyToPos`** in the coefficients. -/
theorem cohomologyToPos_naturality {X Y : TopRep.{0} R G} (f : X ⟶ Y) (H : Subgroup G) (q : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).map
        (TauCeti.ContinuousCohomology.coeffMap (subgroupResHom f H) q) ≫ cohomologyToPos Y H q =
      cohomologyToPos X H q ≫ HomologicalComplex.homologyMap (posCoeffMap H f) ((q + 1 : ℕ) : ℤ) := by
  have hc := homologyMap_cochainsZMap_comp_iso (X := TopRep.res (subgroupInclusion H : H →* G) X)
    (Y := TopRep.res (subgroupInclusion H : H →* G) Y) (ContinuousMonoidHom.id H)
    (subgroupResHom f H) q
  have hs := (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).shiftIso_inv_naturality
    (-1 : ℤ) ((q + 1 : ℕ) : ℤ) (q : ℤ) (by push_cast; ring)
    (CochainComplex.mappingCone.map (resMap X H) (resMap Y H) (coeffCochainsZ f)
      (coeffCochainsZ (subgroupResHom f H)) (resMap_comp_coeffCochainsZ H f))
  have hinr : CochainComplex.mappingCone.inr (resMap X H) ≫
      CochainComplex.mappingCone.map (resMap X H) (resMap Y H) (coeffCochainsZ f)
        (coeffCochainsZ (subgroupResHom f H)) (resMap_comp_coeffCochainsZ H f) =
      coeffCochainsZ (subgroupResHom f H) ≫ CochainComplex.mappingCone.inr (resMap Y H) := by
    simp [CochainComplex.mappingCone.map]
  have hc' : (cochainsZHomologyIso (TopRep.res (subgroupInclusion H : H →* G) X) q).inv ≫
      HomologicalComplex.homologyMap (coeffCochainsZ (subgroupResHom f H)) q =
      (forget₂ (TopModuleCat R) (ModuleCat R)).map
        (TauCeti.ContinuousCohomology.coeffMap (subgroupResHom f H) q) ≫
      (cochainsZHomologyIso (TopRep.res (subgroupInclusion H : H →* G) Y) q).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, TauCeti.ContinuousCohomology.coeffMap_def, ← hc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have hs' : (mapFiberHomologyIso (resMap X H) ((q + 1 : ℕ) : ℤ) q (by push_cast; ring)).inv ≫
      HomologicalComplex.homologyMap (posCoeffMap H f) ((q + 1 : ℕ) : ℤ) =
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.map (resMap X H) (resMap Y H)
        (coeffCochainsZ f) (coeffCochainsZ (subgroupResHom f H))
        (resMap_comp_coeffCochainsZ H f)) q ≫
      (mapFiberHomologyIso (resMap Y H) ((q + 1 : ℕ) : ℤ) q (by push_cast; ring)).inv :=
    hs.symm
  have e1 : (forget₂ (TopModuleCat R) (ModuleCat R)).map
        (TauCeti.ContinuousCohomology.coeffMap (subgroupResHom f H) q) ≫
      (cochainsZHomologyIso (TopRep.res (subgroupInclusion H : H →* G) Y) q).inv ≫
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr (resMap Y H)) q ≫
      (mapFiberHomologyIso (resMap Y H) ((q + 1 : ℕ) : ℤ) q (by push_cast; ring)).inv =
      (cochainsZHomologyIso (TopRep.res (subgroupInclusion H : H →* G) X) q).inv ≫
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr (resMap X H)) q ≫
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.map (resMap X H) (resMap Y H)
        (coeffCochainsZ f) (coeffCochainsZ (subgroupResHom f H))
        (resMap_comp_coeffCochainsZ H f)) q ≫
      (mapFiberHomologyIso (resMap Y H) ((q + 1 : ℕ) : ℤ) q (by push_cast; ring)).inv := by
    rw [← reassoc_of% hc', ← HomologicalComplex.homologyMap_comp_assoc, ← hinr,
      HomologicalComplex.homologyMap_comp_assoc]
  exact (e1.trans (congrArg (fun t => (cochainsZHomologyIso
      (TopRep.res (subgroupInclusion H : H →* G) X) q).inv ≫
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr (resMap X H)) q ≫ t) hs'.symm)).trans
    ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

end Generic

end ZInQ.Manuscript.RC.Even.AppE
