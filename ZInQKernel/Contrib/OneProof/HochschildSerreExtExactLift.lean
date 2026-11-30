import ZInQKernel.Contrib.OneProof.HochschildSerreExtExactFunctor
import ZInQKernel.Contrib.OneProof.HochschildSerreRestrictionDerived

/-! # Comparison of injective resolutions along an exact functor

`exists_mapExact_lift`: for an exact functor `G` and injective resolutions `i : M[0] ⟶ L` in `C` and
`i' : (G M)[0] ⟶ L'` in `C'`, there is a chain map `φ : G L ⟶ L'` with `G i ≫ φ = (G M)[0]-iso ≫ i'` in the
derived category (`G i` is a quasi-isomorphism; `L'` is K-injective).
-/

noncomputable section

universe w v u u'

open CategoryTheory Category Limits Abelian Opposite CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.HochschildSerreExt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {C' : Type u'} [Category.{v} C'] [Abelian C'] [HasDerivedCategory C']
  (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

omit [HasDerivedCategory C] in
/-- **The comparison of resolutions along an exact functor.** For an injective resolution
`i : M[0] ⟶ L` in `C` and an injective resolution `i' : (G M)[0] ⟶ L'` in `C'`, there is a chain map
`φ : G L ⟶ L'` with `G i ≫ φ = (G M)[0]-iso ≫ i'` in the derived category (`G i` is a
quasi-isomorphism because `G` is exact; `L'` is K-injective). -/
theorem exists_mapExact_lift (M : C) (L : CochainComplex.Plus (InjectiveObject C))
    (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso C i) (L' : CochainComplex.Plus (InjectiveObject C'))
    (i' : singlePlus (G.obj M) ⟶ (InjectiveObject.ι C').mapCochainComplexPlus.obj L') :
    ∃ φ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj ⟶
          ((InjectiveObject.ι C').mapCochainComplexPlus.obj L').obj,
      DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom ≫ φ) =
        DerivedCategory.Q.map ((G.mapCochainComplexSingleFunctor 0).hom.app M ≫ i'.hom) := by
  have := ZInQ.Contrib.HochschildSerre.preservesHomology_of_exact G
  have : QuasiIso i.hom := hi
  have : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom) := inferInstance
  have : IsIso (DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom)).2 inferInstance
  have : (((InjectiveObject.ι C').mapCochainComplexPlus.obj L').obj).IsKInjective :=
    (inferInstance : CochainComplex.IsKInjective
      (((InjectiveObject.ι C').mapHomologicalComplex (ComplexShape.up ℤ)).obj L'.obj))
  let ψ := inv (DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom)) ≫
    DerivedCategory.Q.map ((G.mapCochainComplexSingleFunctor 0).hom.app M ≫ i'.hom)
  obtain ⟨k, hk⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C' _).obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj))
    ((InjectiveObject.ι C').mapCochainComplexPlus.obj L').obj).2
      ((DerivedCategory.quotientCompQhIso C').hom.app _ ≫ ψ ≫
        (DerivedCategory.quotientCompQhIso C').inv.app _)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C' (ComplexShape.up ℤ)).map_surjective k
  refine ⟨g, ?_⟩
  have hg : DerivedCategory.Q.map g = ψ := by
    have h := DerivedCategory.quotientCompQhIso_hom_naturality g
    rw [hk, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
      cancel_epi] at h
    exact h.symm
  rw [Functor.map_comp, hg, IsIso.hom_inv_id_assoc]
  rfl

end CategoryTheory.HochschildSerreExt
