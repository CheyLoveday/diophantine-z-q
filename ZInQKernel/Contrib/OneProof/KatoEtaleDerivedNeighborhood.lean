module

public import ZInQKernel.Contrib.OneProof.KatoEtaleNeighborhoodBaseChange
public import ZInQKernel.Contrib.OneProof.KatoEtaleExtensionByZero

/-! Derived base change along an étale neighborhood.

An exact functor of abelian categories induces a functor on bounded below
derived categories, by the universal property of the localization
`CochainComplex.Plus C ⥤ DerivedCategory.Plus C`. For a cartesian square
`P = V ×_X U` with `h : V ⟶ X` and `g : P ⟶ U` étale, restriction `h^*` is
exact, and `g^*` is exact and preserves injective sheaves. Hence both
`Rj_* ⋙ h⁺` and `g⁺ ⋙ RjV_*` are right derived functors of the same functor
`j_* ⋙ h^* ≅ g^* ⋙ jV_*` on bounded below complexes, and the uniqueness of
right derived functors gives the derived base change isomorphism. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField

namespace ZInQ.Manuscript.RC.KatoSupport

universe u w₁ w₂ w₃ w₄

section ExactPlus

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [F.PreservesHomology]

/-- An exact functor (one preserving homology) sends quasi-isomorphisms of
bounded below complexes to quasi-isomorphisms. -/
theorem mapCochainComplexPlus_map_quasiIso {K L : CochainComplex.Plus C₁} (f : K ⟶ L)
    (hf : CochainComplex.Plus.quasiIso C₁ f) :
    CochainComplex.Plus.quasiIso C₂ (F.mapCochainComplexPlus.map f) := by
  have : QuasiIso f.hom := hf
  change QuasiIso ((F.mapHomologicalComplex _).map f.hom)
  infer_instance

variable [HasDerivedCategory.{w₂} C₂]

theorem mapCochainComplexPlus_Q_inverts :
    (CochainComplex.Plus.quasiIso C₁).IsInvertedBy
      (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := fun _ _ f hf =>
  Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C₂) _
    (mapCochainComplexPlus_map_quasiIso F f hf)

variable [HasDerivedCategory.{w₁} C₁]

/-- The functor `DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂` induced by
an exact functor, as the lift of `F.mapCochainComplexPlus ⋙ Q` through the
localization functor `Q`. -/
def mapDerivedCategoryPlus : DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂ :=
  Localization.lift (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
    (mapCochainComplexPlus_Q_inverts F) DerivedCategory.Plus.Q

/-- The induced functor is induced by `F.mapCochainComplexPlus`. -/
def mapDerivedCategoryPlusFactors :
    DerivedCategory.Plus.Q ⋙ mapDerivedCategoryPlus F ≅
      F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
  Localization.fac _ _ _

instance : Localization.Lifting DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C₁)
    (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) (mapDerivedCategoryPlus F) :=
  ⟨mapDerivedCategoryPlusFactors F⟩

end ExactPlus

section Composition

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.Additive] [G.Additive]

/-- Bounded below complexes: `(F ⋙ G)⁺ ≅ F⁺ ⋙ G⁺`. -/
def mapCochainComplexPlusCompIso :
    (F ⋙ G).mapCochainComplexPlus ≅ F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) _).symm.app K.obj))
    (fun f => by
      ext n
      simp)

end Composition

/-- A natural isomorphism of additive functors induces one on bounded below
complexes. -/
@[simps]
def mapCochainComplexPlusNatIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Preadditive C₁] [Preadditive C₂] {F₁ F₂ : C₁ ⥤ C₂} [F₁.Additive] [F₂.Additive]
    (e : F₁ ≅ F₂) : F₁.mapCochainComplexPlus ≅ F₂.mapCochainComplexPlus where
  hom := NatTrans.mapCochainComplexPlus e.hom
  inv := NatTrans.mapCochainComplexPlus e.inv
  hom_inv_id := by
    rw [← NatTrans.mapCochainComplexPlus_comp, e.hom_inv_id, NatTrans.mapCochainComplexPlus_id]
  inv_hom_id := by
    rw [← NatTrans.mapCochainComplexPlus_comp, e.inv_hom_id, NatTrans.mapCochainComplexPlus_id]

/-- An additive functor preserving injective objects, restricted to the full
subcategories of injective objects. -/
def injectiveObjectLift {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    (hG : ∀ I : C, Injective I → Injective (G.obj I)) :
    InjectiveObject C ⥤ InjectiveObject D :=
  ObjectProperty.lift _ (InjectiveObject.ι C ⋙ G) (fun I => hG _ I.property)

instance injectiveObjectLift_additive {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (G : C ⥤ D) [G.Additive]
    (hG : ∀ I : C, Injective I → Injective (G.obj I)) :
    (injectiveObjectLift G hG).Additive :=
  haveI : (injectiveObjectLift G hG ⋙ InjectiveObject.ι D).Additive :=
    inferInstanceAs (InjectiveObject.ι C ⋙ G).Additive
  Functor.additive_of_comp_faithful _ (InjectiveObject.ι D)

/-- If `G` preserves injective objects, the unit of the right derived functor of
`F` is an isomorphism on the image under `G` of a bounded below complex of
injective objects. -/
theorem rightDerivedFunctorPlusUnit_isIso_map_injective {C D E : Type*} [Category* C]
    [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
    [HasDerivedCategory.{w₁} D] [HasDerivedCategory.{w₂} E] [EnoughInjectives D]
    (G : C ⥤ D) [G.Additive] (hG : ∀ I : C, Injective I → Injective (G.obj I))
    (F : D ⥤ E) [F.Additive] (K : CochainComplex.Plus (InjectiveObject C)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app
      (G.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj K))) := by
  let e : G.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj K) ≅
      (InjectiveObject.ι D).mapCochainComplexPlus.obj
        ((injectiveObjectLift G hG).mapCochainComplexPlus.obj K) := Iso.refl _
  rw [NatTrans.isIso_app_iff_of_iso _ e]
  infer_instance

section BaseChange

variable {CU CX CV CP : Type*} [Category* CU] [Category* CX] [Category* CV] [Category* CP]
  [Abelian CU] [Abelian CX] [Abelian CV] [Abelian CP]
  [HasDerivedCategory.{w₁} CU] [HasDerivedCategory.{w₂} CX]
  [HasDerivedCategory.{w₃} CV] [HasDerivedCategory.{w₄} CP]
  [EnoughInjectives CU] [EnoughInjectives CP]
  (J : CU ⥤ CX) [J.Additive]
  (H : CX ⥤ CV) [H.Additive] [H.PreservesHomology]
  (G : CU ⥤ CP) [G.Additive] [G.PreservesHomology]
  (JV : CP ⥤ CV) [JV.Additive]

/-- The unit exhibiting `RJ ⋙ H⁺` as a derived functor of `J ⋙ H`. -/
def derivedThenExactUnit :
    (J ⋙ H).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (J.rightDerivedFunctorPlus ⋙ mapDerivedCategoryPlus H) :=
  (Functor.isoWhiskerRight (mapCochainComplexPlusCompIso J H) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft J.mapCochainComplexPlus (mapDerivedCategoryPlusFactors H).symm ≪≫
      (Functor.associator _ _ _).symm).hom ≫
    Functor.whiskerRight J.rightDerivedFunctorPlusUnit (mapDerivedCategoryPlus H) ≫
    (Functor.associator _ _ _).hom

theorem derivedThenExactUnit_app (K : CochainComplex.Plus CU) :
    (derivedThenExactUnit J H).app K =
      DerivedCategory.Plus.Q.map ((mapCochainComplexPlusCompIso J H).hom.app K) ≫
        (mapDerivedCategoryPlusFactors H).inv.app (J.mapCochainComplexPlus.obj K) ≫
        (mapDerivedCategoryPlus H).map (J.rightDerivedFunctorPlusUnit.app K) := by
  simp [derivedThenExactUnit]

instance derivedThenExact_isRightDerivedFunctor :
    (J.rightDerivedFunctorPlus ⋙ mapDerivedCategoryPlus H).IsRightDerivedFunctor
      (derivedThenExactUnit J H) (CochainComplex.Plus.quasiIso CU) :=
  (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus
    (J ⋙ H)).isRightDerivedFunctor_of_isIso _ (fun K => by
      dsimp [derivedThenExactUnit]
      infer_instance)

variable (hG : ∀ I : CU, Injective I → Injective (G.obj I))

/-- The unit exhibiting `G⁺ ⋙ RJV` as a derived functor of `G ⋙ JV`. -/
def exactThenDerivedUnit :
    (G ⋙ JV).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (mapDerivedCategoryPlus G ⋙ JV.rightDerivedFunctorPlus) :=
  (Functor.isoWhiskerRight (mapCochainComplexPlusCompIso G JV) _ ≪≫
      Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft G.mapCochainComplexPlus JV.rightDerivedFunctorPlusUnit ≫
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (mapDerivedCategoryPlusFactors G).symm _ ≪≫
      Functor.associator _ _ _).hom

omit [EnoughInjectives CU] in
theorem exactThenDerivedUnit_app (K : CochainComplex.Plus CU) :
    (exactThenDerivedUnit G JV).app K =
      DerivedCategory.Plus.Q.map ((mapCochainComplexPlusCompIso G JV).hom.app K) ≫
        JV.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K) ≫
        JV.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusFactors G).inv.app K) := by
  simp [exactThenDerivedUnit]

include hG in
theorem exactThenDerived_isRightDerivedFunctor :
    (mapDerivedCategoryPlus G ⋙ JV.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (exactThenDerivedUnit G JV) (CochainComplex.Plus.quasiIso CU) :=
  (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus
    (G ⋙ JV)).isRightDerivedFunctor_of_isIso _ (fun K => by
      have := rightDerivedFunctorPlusUnit_isIso_map_injective G hG JV K
      dsimp [exactThenDerivedUnit]
      infer_instance)

variable (e : J ⋙ H ≅ G ⋙ JV)

/-- Derived base change: `RJ ⋙ H⁺ ≅ G⁺ ⋙ RJV`, induced by `e : J ⋙ H ≅ G ⋙ JV`
through the uniqueness of right derived functors. -/
def derivedBaseChangeIso :
    J.rightDerivedFunctorPlus ⋙ mapDerivedCategoryPlus H ≅
      mapDerivedCategoryPlus G ⋙ JV.rightDerivedFunctorPlus :=
  haveI := exactThenDerived_isRightDerivedFunctor G JV hG
  Functor.rightDerivedNatIso _ _ (derivedThenExactUnit J H) (exactThenDerivedUnit G JV)
    (CochainComplex.Plus.quasiIso CU)
    (Functor.isoWhiskerRight (mapCochainComplexPlusNatIso e) DerivedCategory.Plus.Q)

/-- Compatibility of the derived base change with the units and with the
ordinary isomorphism `e` on bounded below complexes. -/
theorem derivedBaseChangeIso_fac (K : CochainComplex.Plus CU) :
    (derivedThenExactUnit J H).app K ≫
        (derivedBaseChangeIso J H G JV hG e).hom.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus e.hom).app K) ≫
        (exactThenDerivedUnit G JV).app K := by
  have := exactThenDerived_isRightDerivedFunctor G JV hG
  exact Functor.rightDerivedNatTrans_app _ _ (derivedThenExactUnit J H) (exactThenDerivedUnit G JV)
    (CochainComplex.Plus.quasiIso CU) _ K

end BaseChange

section Etale

local instance (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  HasDerivedCategory.standard _

instance etaleOrdinaryRestriction_additive {V X : Scheme.{u}} (h : V ⟶ X) [Etale h] :
    (etaleOrdinaryRestriction h AddCommGrpCat.{u}).Additive where
  map_add := by
    intro F G a b
    ext W x
    rfl

/-- Restriction along an étale map is exact: it preserves epimorphisms and
kernels, hence homology. -/
instance etaleOrdinaryRestriction_preservesHomology {V X : Scheme.{u}} (h : V ⟶ X) [Etale h] :
    (etaleOrdinaryRestriction h AddCommGrpCat.{u}).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- The functor on bounded below derived categories induced by the exact
restriction along an étale map. -/
def etaleDerivedRestriction {V X : Scheme.{u}} (h : V ⟶ X) [Etale h] :
    DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ⥤
      DerivedCategory.Plus (Sheaf V.smallEtaleTopology AddCommGrpCat.{u}) :=
  mapDerivedCategoryPlus (etaleOrdinaryRestriction h AddCommGrpCat.{u})

/-- Derived restriction is induced by restriction of bounded below complexes. -/
def etaleDerivedRestrictionFactors {V X : Scheme.{u}} (h : V ⟶ X) [Etale h] :
    DerivedCategory.Plus.Q ⋙ etaleDerivedRestriction h ≅
      (etaleOrdinaryRestriction h AddCommGrpCat.{u}).mapCochainComplexPlus ⋙
        DerivedCategory.Plus.Q :=
  mapDerivedCategoryPlusFactors _

variable {X U V P : Scheme.{u}} {j : U ⟶ X} {h : V ⟶ X} {g : P ⟶ U} {jV : P ⟶ V}
  [Etale h] [Etale g]

/-- The unit exhibiting `Rj_* ⋙ h⁺` as the right derived functor of `j_* ⋙ h^*`. -/
abbrev etaleDerivedNeighborhoodLeftUnit (j : U ⟶ X) (h : V ⟶ X) [Etale h] :=
  derivedThenExactUnit (etaleDirectImage j AddCommGrpCat.{u})
    (etaleOrdinaryRestriction h AddCommGrpCat.{u})

/-- The unit exhibiting `g⁺ ⋙ RjV_*` as the right derived functor of `g^* ⋙ jV_*`. -/
abbrev etaleDerivedNeighborhoodRightUnit (g : P ⟶ U) (jV : P ⟶ V) [Etale g] :=
  exactThenDerivedUnit (etaleOrdinaryRestriction g AddCommGrpCat.{u})
    (etaleDirectImage jV AddCommGrpCat.{u})

/-- Derived étale-neighborhood base change: for a cartesian square
`s : IsPullback jV g h j` with `h` and `g` étale,
`Rj_* ⋙ h⁺ ≅ g⁺ ⋙ RjV_*` on bounded below derived categories of abelian sheaves. -/
def etaleDerivedNeighborhoodBaseChange (s : IsPullback jV g h j) :
    etaleDerivedDirectImage j ⋙ etaleDerivedRestriction h ≅
      etaleDerivedRestriction g ⋙ etaleDerivedDirectImage jV :=
  derivedBaseChangeIso (etaleDirectImage j AddCommGrpCat.{u})
    (etaleOrdinaryRestriction h AddCommGrpCat.{u}) (etaleOrdinaryRestriction g AddCommGrpCat.{u})
    (etaleDirectImage jV AddCommGrpCat.{u}) (etaleOrdinaryRestriction_injective g)
    (etaleDirectImage_neighborhoodBaseChange s AddCommGrpCat.{u})

/-- On every bounded below complex `K` of abelian sheaves on `U`, the derived base
change is compatible with the two units and with the ordinary base change
isomorphism `h^* j_* ≅ jV_* g^*` applied termwise to `K`. -/
theorem etaleDerivedNeighborhoodBaseChange_fac (s : IsPullback jV g h j)
    (K : CochainComplex.Plus (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})) :
    (etaleDerivedNeighborhoodLeftUnit j h).app K ≫
        (etaleDerivedNeighborhoodBaseChange s).hom.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus
          (etaleDirectImage_neighborhoodBaseChange s AddCommGrpCat.{u}).hom).app K) ≫
        (etaleDerivedNeighborhoodRightUnit g jV).app K :=
  derivedBaseChangeIso_fac _ _ _ _ _ _ K

/-- The left unit is the derived unit of `j_*` followed by `h⁺`. -/
theorem etaleDerivedNeighborhoodLeftUnit_app
    (K : CochainComplex.Plus (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})) :
    (etaleDerivedNeighborhoodLeftUnit j h).app K =
      DerivedCategory.Plus.Q.map ((mapCochainComplexPlusCompIso _ _).hom.app K) ≫
        (etaleDerivedRestrictionFactors h).inv.app
          ((etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
        (etaleDerivedRestriction h).map
          ((etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) :=
  derivedThenExactUnit_app _ _ K

/-- The right unit is `g⁺` followed by the derived unit of `jV_*`. -/
theorem etaleDerivedNeighborhoodRightUnit_app
    (K : CochainComplex.Plus (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})) :
    (etaleDerivedNeighborhoodRightUnit g jV).app K =
      DerivedCategory.Plus.Q.map ((mapCochainComplexPlusCompIso _ _).hom.app K) ≫
        (etaleDirectImage jV AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleOrdinaryRestriction g AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
        (etaleDerivedDirectImage jV).map ((etaleDerivedRestrictionFactors g).inv.app K) :=
  exactThenDerivedUnit_app _ _ K

/-- K16: derived base change of `Rj_*` for the arithmetic open
`j : Spec 𝓞_K[1/(2M)] ⟶ Spec 𝓞_K[1/2]` along any étale neighborhood
`h : V ⟶ Spec 𝓞_K[1/2]`, with `V ×_X U` the scheme pullback. -/
def katoDerivedNeighborhoodBaseChange (K : Type u) [Field K] (M : ℕ) {V : Scheme.{u}}
    (h : V ⟶ Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))) [Etale h] :
    etaleDerivedDirectImage (katoFullOpen K M) ⋙ etaleDerivedRestriction h ≅
      etaleDerivedRestriction (pullback.snd h (katoFullOpen K M)) ⋙
        etaleDerivedDirectImage (pullback.fst h (katoFullOpen K M)) :=
  etaleDerivedNeighborhoodBaseChange (IsPullback.of_hasPullback h (katoFullOpen K M))

end Etale

end ZInQ.Manuscript.RC.KatoSupport
