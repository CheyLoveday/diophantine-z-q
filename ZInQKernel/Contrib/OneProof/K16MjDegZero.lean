import ZInQKernel.Contrib.OneProof.DerivedCohSequence

/-! # Degree zero of the right derived functor of a left exact functor

Let `C` be an abelian category with enough injectives and `G : C ⥤ Ab` an additive functor.

* `toDTermZero G : G ⟶ dTerm' G 0` is the natural map `G(X) → H⁰(RG⁺(X[0]))` induced by the
  unit of the right derived functor at the one-term complex `X[0]`.
* `cyclesIsoOfLeftExact`: if `G` preserves finite limits, then `G(Z^i K) ≅ Z^i(G K)` for every
  cochain complex `K` (the cycles are a kernel).
* `isIso_homologyMap_zero_of_leftExact`: for `f : K ⟶ L` between complexes concentrated in
  degrees `≥ 0` with `H⁰(f)` an isomorphism, `H⁰(G f)` is an isomorphism.
* **`isIso_toDTermZero`**: if `G` preserves finite limits, `toDTermZero G` is an isomorphism.
  Choose an injective resolution `X[0] → L` with `L` in degrees `≥ 0`; the unit is an
  isomorphism at `L`, and `H⁰(G(X[0])) → H⁰(G L)` is an isomorphism by left exactness.
* `dTermZeroIso G : G ≅ dTerm' G 0`.
-/

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.MjTorsionFree

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

universe w w' v v' u u'

section Cycles

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

/-- `G(Z^i K) ≅ Z^i(G K)` for a left exact `G`. -/
def cyclesIsoOfLeftExact (K : CochainComplex C ℤ) (i j : ℤ) (hij : i + 1 = j) :
    G.obj (K.cycles i) ≅ ((G.mapHomologicalComplex _).obj K).cycles i :=
  IsLimit.conePointUniqueUpToIso
    (KernelFork.mapIsLimit _ (K.cyclesIsKernel i j (by simp [hij])) G)
    (((G.mapHomologicalComplex _).obj K).cyclesIsKernel i j (by simp [hij]))

theorem cyclesIsoOfLeftExact_hom_iCycles (K : CochainComplex C ℤ) (i j : ℤ) (hij : i + 1 = j) :
    (cyclesIsoOfLeftExact G K i j hij).hom ≫ ((G.mapHomologicalComplex _).obj K).iCycles i =
      G.map (K.iCycles i) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

theorem isIso_homologyπ_zero (K : CochainComplex C ℤ) (hK : IsZero (K.X (-1))) :
    IsIso (K.homologyπ 0) :=
  K.isIso_homologyπ (-1) 0 (by simp) (hK.eq_of_src _ _)

/-- **`H⁰` and left exact functors.** -/
theorem isIso_homologyMap_zero_of_leftExact {K L : CochainComplex C ℤ} (hK : IsZero (K.X (-1)))
    (hL : IsZero (L.X (-1))) (f : K ⟶ L) [IsIso (HomologicalComplex.homologyMap f 0)] :
    IsIso (HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map f) 0) := by
  have hK' : IsZero (((G.mapHomologicalComplex _).obj K).X (-1)) := G.map_isZero hK
  have hL' : IsZero (((G.mapHomologicalComplex _).obj L).X (-1)) := G.map_isZero hL
  have := isIso_homologyπ_zero K hK
  have := isIso_homologyπ_zero L hL
  have := isIso_homologyπ_zero _ hK'
  have := isIso_homologyπ_zero _ hL'
  have hc : IsIso (HomologicalComplex.cyclesMap f 0) := by
    have h := HomologicalComplex.homologyπ_naturality f 0
    have : HomologicalComplex.cyclesMap f 0 =
        K.homologyπ 0 ≫ HomologicalComplex.homologyMap f 0 ≫ inv (L.homologyπ 0) := by
      rw [← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  have hGc : HomologicalComplex.cyclesMap ((G.mapHomologicalComplex _).map f) 0 =
      (cyclesIsoOfLeftExact G K 0 1 rfl).inv ≫ G.map (HomologicalComplex.cyclesMap f 0) ≫
        (cyclesIsoOfLeftExact G L 0 1 rfl).hom := by
    rw [← cancel_mono (HomologicalComplex.iCycles _ 0), Category.assoc, Category.assoc,
      cyclesIsoOfLeftExact_hom_iCycles, ← G.map_comp, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.cyclesMap_i, Iso.eq_inv_comp, G.map_comp, ← Category.assoc,
      cyclesIsoOfLeftExact_hom_iCycles]
    rfl
  have hGc' : IsIso (HomologicalComplex.cyclesMap ((G.mapHomologicalComplex _).map f) 0) := by
    rw [hGc]
    infer_instance
  have h := HomologicalComplex.homologyπ_naturality ((G.mapHomologicalComplex _).map f) 0
  have : HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map f) 0 =
      inv (((G.mapHomologicalComplex _).obj K).homologyπ 0) ≫
        HomologicalComplex.cyclesMap ((G.mapHomologicalComplex _).map f) 0 ≫
          ((G.mapHomologicalComplex _).obj L).homologyπ 0 := by
    rw [← h, IsIso.inv_hom_id_assoc]
  rw [this]
  infer_instance

end Cycles

section Derived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [EnoughInjectives C] [HasDerivedCategory.{w'} AddCommGrpCat.{v'}]
  (G : C ⥤ AddCommGrpCat.{v'}) [G.Additive]

/-- `H⁰` of the image in the derived category of a bounded-below complex is its `H⁰`. -/
def plusHomologyZeroIso :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{v'} 0 ≅
      CochainComplex.Plus.ι AddCommGrpCat.{v'} ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat.{v'} (ComplexShape.up ℤ) 0 :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso _) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors _ 0)

/-- `H⁰(G(X[0])) ≅ G(X)`, naturally in `X`. -/
def dTermZeroAuxIso :
    degreeZeroFunctor C ⋙ G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙
      DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{v'} 0 ≅ G :=
  Functor.isoWhiskerLeft (degreeZeroFunctor C)
      (Functor.isoWhiskerLeft G.mapCochainComplexPlus plusHomologyZeroIso) ≪≫
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm) :
      degreeZeroFunctor C ⋙ G.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι AddCommGrpCat.{v'} ⋙
          HomologicalComplex.homologyFunctor AddCommGrpCat.{v'} (ComplexShape.up ℤ) 0 ≅
        CochainComplex.singleFunctor C 0 ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          HomologicalComplex.homologyFunctor AddCommGrpCat.{v'} (ComplexShape.up ℤ) 0) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft G (HomologicalComplex.homologyFunctorSingleIso AddCommGrpCat.{v'} (ComplexShape.up ℤ) 0) ≪≫
    Functor.rightUnitor G

/-- **The natural map `G(X) → H⁰(RG⁺(X[0]))`.** -/
def toDTermZero : G ⟶ dTerm' G 0 :=
  (dTermZeroAuxIso G).inv ≫ Functor.whiskerLeft (degreeZeroFunctor C)
    (Functor.whiskerRight G.rightDerivedFunctorPlusUnit
      (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{v'} 0))

/-- **`G(X) → H⁰(RG⁺(X[0]))` is an isomorphism** for `G` left exact. -/
theorem isIso_toDTermZero_app [PreservesFiniteLimits G] (X : C) :
    IsIso ((toDTermZero G).app X) := by
  let H := DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{v'} 0
  suffices h : IsIso (H.map (G.rightDerivedFunctorPlusUnit.app ((degreeZeroFunctor C).obj X))) by
    change IsIso ((dTermZeroAuxIso G).inv.app X ≫ H.map
      (G.rightDerivedFunctorPlusUnit.app ((degreeZeroFunctor C).obj X)))
    infer_instance
  have hX0 : ((degreeZeroFunctor C).obj X).obj.IsStrictlyGE 0 := by
    change ((CochainComplex.singleFunctor C 0).obj X).IsStrictlyGE 0
    infer_instance
  obtain ⟨L, hL, i, hi⟩ :=
    CochainComplex.Plus.exists_quasiIso_injective ((degreeZeroFunctor C).obj X) 0
  have hqi : QuasiIso i.hom := by assumption
  have hnat := G.rightDerivedFunctorPlusUnit.naturality i
  have key := congrArg H.map hnat
  rw [H.map_comp, H.map_comp] at key
  have h1 : IsIso (H.map (G.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L))) := by
    infer_instance
  have hQi : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) i hi
  have h2 : IsIso (H.map ((DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus).map i)) := by
    change IsIso (H.map (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)))
    infer_instance
  have hK : IsZero (((degreeZeroFunctor C).obj X).obj.X (-1)) :=
    CochainComplex.isZero_of_isStrictlyGE _ 0 (-1) (by omega)
  have hL' : IsZero (((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj.X (-1)) :=
    (InjectiveObject.ι C).map_isZero (CochainComplex.isZero_of_isStrictlyGE L.obj 0 (-1) (by omega))
  have h3 : IsIso (H.map ((G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map i)) := by
    have : IsIso (HomologicalComplex.homologyMap i.hom 0) := inferInstance
    have h := isIso_homologyMap_zero_of_leftExact G hK hL' i.hom
    exact (NatIso.isIso_map_iff plusHomologyZeroIso (G.mapCochainComplexPlus.map i)).2 h
  have : H.map (G.rightDerivedFunctorPlusUnit.app ((degreeZeroFunctor C).obj X)) =
      (H.map ((G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map i) ≫
        H.map (G.rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι C).mapCochainComplexPlus.obj L))) ≫
        inv (H.map ((DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus).map i)) := by
    rw [key, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

instance isIso_toDTermZero [PreservesFiniteLimits G] : IsIso (toDTermZero G) :=
  have := isIso_toDTermZero_app G
  NatIso.isIso_of_isIso_app _

/-- **`G ≅ H⁰(RG⁺((-)[0]))`** for `G` left exact. -/
def dTermZeroIso [PreservesFiniteLimits G] : G ≅ dTerm' G 0 :=
  asIso (toDTermZero G)

end Derived

end ZInQ.Contrib.K16CoeffSheaf
