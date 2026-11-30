import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTrans

/-!
# Naturality of `posToCohomology` in the coefficients

For a morphism `f : X ⟶ Y` of topological representations, the coefficient map of positive
complexes commutes with the projection to the cochains (`posTr_posCoeffMap_posProj`), hence
`posToCohomology` is natural (`posTr_posToCohomology_naturality`). Over `ℤ`, for the coefficient
map `posTrCoeffZ μ hμG` of an additive equivariant `μ`, this is `posTr_posToCohomology_coeffZ`.
-/

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.AppE

variable {R : Type} [Ring R] [TopologicalSpace R]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- PROVED: the coefficient map of positive complexes commutes with the projection to the
cochains of `G`. -/
theorem posTr_posCoeffMap_posProj {X Y : TopRep.{0} R G} (f : X ⟶ Y) (H : Subgroup G) :
    posCoeffMap H f ≫ posProj Y H = posProj X H ≫ coeffCochainsZ f := by
  have h3 := (CochainComplex.mappingCone.triangleMap _ _ _ _ (resMap_comp_coeffCochainsZ H f)).comm₃
  have hn := (shiftFunctorCompIsoId (CochainComplex (ModuleCat.{0} R) ℤ) (1 : ℤ) (-1)
    (by norm_num)).hom.naturality (coeffCochainsZ f)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Functor.map_comp _ _ _).symm.trans
    ((congrArg (shiftFunctor (CochainComplex (ModuleCat.{0} R) ℤ) (-1 : ℤ)).map h3.symm).trans
      (Functor.map_comp _ _ _)))).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans (Category.assoc _ _ _).symm)))

/-- PROVED: **naturality of `posToCohomology`** in the coefficients. -/
theorem posTr_posToCohomology_naturality {X Y : TopRep.{0} R G} (f : X ⟶ Y) (H : Subgroup G)
    (q : ℕ) :
    HomologicalComplex.homologyMap (posCoeffMap H f) q ≫ posToCohomology Y H q =
      posToCohomology X H q ≫ (forget₂ (TopModuleCat R) (ModuleCat R)).map
        (ContinuousCohomology.map (ContinuousMonoidHom.id G) f q) := by
  rw [posToCohomology_eq, posToCohomology_eq, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, posTr_posCoeffMap_posProj,
    HomologicalComplex.homologyMap_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (homologyMap_cochainsZMap_comp_iso (ContinuousMonoidHom.id G) f q)

/-- PROVED: the `ℤ`-form, for the coefficient map of an additive `G`-equivariant `μ : M' →+ M`. -/
theorem posTr_posToCohomology_coeffZ {M' M : Type} [AddCommGroup M'] [AddCommGroup M]
    [TopologicalSpace M'] [DiscreteTopology M'] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M'] [DistribMulAction G M] (μ : M' →+ M)
    (hμG : ∀ (g : G) (m : M'), μ (g • m) = g • μ m) (H : Subgroup G) (q : ℕ)
    (x : (posComplex (TauCeti.ofDiscreteModule ℤ G M') H).homology q) :
    (posToCohomology (TauCeti.ofDiscreteModule ℤ G M) H q).hom
        ((HomologicalComplex.homologyMap (posCoeffMap H (posTrCoeffZ μ hμG)) q).hom x) =
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
        (ContinuousMonoidHom.id G) (posTrCoeffZ μ hμG) q)).hom
          ((posToCohomology (TauCeti.ofDiscreteModule ℤ G M') H q).hom x) :=
  congrArg (fun φ => φ.hom x) (posTr_posToCohomology_naturality (posTrCoeffZ μ hμG) H q)

end ZInQ.Manuscript.RC.Even.AppE
