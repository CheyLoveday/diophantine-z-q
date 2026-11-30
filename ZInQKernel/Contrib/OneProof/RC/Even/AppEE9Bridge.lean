import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9ConeNat

/-! # Functoriality of the positive complex in the coefficient representation

For a morphism `f : X ⟶ X'` of topological `ℤ`-representations of `G` and a subgroup `H`,
`posComplexMap H f : posComplex X H ⟶ posComplex X' H`; an isomorphism `e : X ≅ X'` gives
`posComplexIsoOfIsoZ H e : posComplex X H ≅ posComplex X' H` and isomorphisms on every `H^q`. This is the
single place where two presentations of the same coefficients (e.g. `TauCeti.ofDiscreteModule` of an
unbundled discrete module and `discModToTopRep` of a discrete module with the same carrier) are
compared.
-/

noncomputable section

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

section Functor

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)

theorem res_resolution_nat_top {X X' : TopRep ℤ G} (f : X ⟶ X') : ∀ (i : ℕ)
    (F : (TopRep.resolutionX X i).V),
    (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id H)
        ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map f) i).hom
        ((ContinuousCohomology.resolutionMap (subgroupInclusion H)
          (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X)) i).hom F) =
      (ContinuousCohomology.resolutionMap (subgroupInclusion H)
          (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X')) i).hom
        ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f i).hom F)
  | 0, _ => rfl
  | i + 1, _ => by
    ext x
    exact res_resolution_nat_top f i _

/-- `f` on `C(G, −)`. -/
abbrev cZT {X X' : TopRep ℤ G} (f : X ⟶ X') : cochainsZ X ⟶ cochainsZ X' :=
  HomologicalComplex.extendMap (contCochainsMap f) ComplexShape.embeddingUpNat

/-- `f` on `C(H, res −)`. -/
abbrev cZTH {X X' : TopRep ℤ G} (f : X ⟶ X') :
    cochainsZ (TopRep.res (subgroupInclusion H : H →* G) X) ⟶
      cochainsZ (TopRep.res (subgroupInclusion H : H →* G) X') :=
  HomologicalComplex.extendMap (contCochainsMap ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map f))
    ComplexShape.embeddingUpNat

theorem resMap_naturality_top {X X' : TopRep ℤ G} (f : X ⟶ X') :
    resMap X H ≫ cZTH H f = cZT f ≫ resMap X' H := by
  dsimp only [resMap, cochainsZMap, cZT, cZTH]
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
  congr 1
  ext i v
  apply Subtype.ext
  exact res_resolution_nat_top H f (i + 1) v.1

theorem cZT_comp {X X' X'' : TopRep ℤ G} (f : X ⟶ X') (g : X' ⟶ X'') :
    cZT (f ≫ g) = cZT f ≫ cZT g := by
  rw [cZT, cZT, cZT, ← HomologicalComplex.extendMap_comp, contCochainsMap_comp]

theorem cZTH_comp {X X' X'' : TopRep ℤ G} (f : X ⟶ X') (g : X' ⟶ X'') :
    cZTH H (f ≫ g) = cZTH H f ≫ cZTH H g := by
  rw [cZTH, cZTH, cZTH, ← HomologicalComplex.extendMap_comp, contCochainsMap_comp,
    CategoryTheory.Functor.map_comp]

theorem cZT_id (X : TopRep ℤ G) : cZT (𝟙 X) = 𝟙 _ := by
  rw [cZT]
  have : contCochainsMap (𝟙 X) = 𝟙 _ := by
    simp only [contCochainsMap, ContinuousCohomology.cochainsMap_id, CategoryTheory.Functor.map_id]
  rw [this]
  exact HomologicalComplex.extendMap_id _ _

theorem cZTH_id (X : TopRep ℤ G) : cZTH H (𝟙 X) = 𝟙 _ := by
  rw [cZTH, CategoryTheory.Functor.map_id]
  have : contCochainsMap (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X)) = 𝟙 _ := by
    simp only [contCochainsMap, ContinuousCohomology.cochainsMap_id, CategoryTheory.Functor.map_id]
  rw [this]
  exact HomologicalComplex.extendMap_id _ _

/-- The map of restriction cones induced by `f`. -/
def coneMapT {X X' : TopRep ℤ G} (f : X ⟶ X') :
    CochainComplex.mappingCone (resMap X H) ⟶ CochainComplex.mappingCone (resMap X' H) :=
  CochainComplex.mappingCone.map _ _ (cZT f) (cZTH H f) (resMap_naturality_top H f)

theorem coneMapT_comp {X X' X'' : TopRep ℤ G} (f : X ⟶ X') (g : X' ⟶ X'') :
    coneMapT H (f ≫ g) = coneMapT H f ≫ coneMapT H g := by
  rw [coneMapT, coneMapT, coneMapT, ← CochainComplex.mappingCone.map_comp]
  exact mappingCone_map_congr _ _ (cZT_comp f g) (cZTH_comp H f g) _ _

theorem coneMapT_id (X : TopRep ℤ G) : coneMapT H (𝟙 X) = 𝟙 _ := by
  rw [coneMapT, mappingCone_map_congr _ _ (cZT_id X) (cZTH_id H X) _
    (by rw [Category.comp_id, Category.id_comp])]
  exact CochainComplex.mappingCone.map_id _

/-- `e` on restriction cones. -/
def coneIsoT {X X' : TopRep ℤ G} (e : X ≅ X') :
    CochainComplex.mappingCone (resMap X H) ≅ CochainComplex.mappingCone (resMap X' H) where
  hom := coneMapT H e.hom
  inv := coneMapT H e.inv
  hom_inv_id := by rw [← coneMapT_comp, e.hom_inv_id, coneMapT_id]
  inv_hom_id := by rw [← coneMapT_comp, e.inv_hom_id, coneMapT_id]

/-- **The positive complex is functorial in the representation.** -/
def posComplexMap {X X' : TopRep ℤ G} (f : X ⟶ X') : posComplex X H ⟶ posComplex X' H :=
  (shiftFunctor (CochainComplex (ModuleCat ℤ) ℤ) (-1 : ℤ)).map (coneMapT H f)

/-- **An isomorphism of coefficient representations gives an isomorphism of positive complexes.** -/
def posComplexIsoOfIsoZ {X X' : TopRep ℤ G} (e : X ≅ X') : posComplex X H ≅ posComplex X' H :=
  (shiftFunctor (CochainComplex (ModuleCat ℤ) ℤ) (-1 : ℤ)).mapIso (coneIsoT H e)

theorem posComplexIsoOfIsoZ_hom {X X' : TopRep ℤ G} (e : X ≅ X') :
    (posComplexIsoOfIsoZ H e).hom = posComplexMap H e.hom := rfl

/-- The induced isomorphism on `H^q`. -/
def posHomologyIsoOfIso {X X' : TopRep ℤ G} (e : X ≅ X') (q : ℤ) :
    (posComplex X H).homology q ≅ (posComplex X' H).homology q :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso (posComplexIsoOfIsoZ H e)

end Functor

end ZInQ.Manuscript.RC.Even.AppE
