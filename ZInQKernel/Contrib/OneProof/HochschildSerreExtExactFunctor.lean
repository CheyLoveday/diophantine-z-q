import ZInQKernel.Contrib.OneProof.HochschildSerreExtNatural
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # Naturality of `Ext^n(X, M) ≅ H^n(R Hom(X, -)(M[0]))` along an exact functor

Let `G : C ⥤ C'` be an exact functor of abelian categories with enough injectives, `c : X' ⟶ G X`, and
injective resolutions `i : M[0] ⟶ L` in `C`, `i' : (G M)[0] ⟶ L'` in `C'`, with a chain map
`φ : G L ⟶ L'` over `G M` (in the derived category). `extAddEquivOfResolution_mapExactFunctor`:
under the resolution identifications `extAddEquivOfResolution`, the map
`e ↦ mk₀ c ∘ e.mapExactFunctor G` on Ext corresponds to `H^n` of
`mapExactRho : Hom(X, L^•) ⟶ Hom(X', L'^•)`, `f ↦ c ≫ G f ≫ φ`.

Steps: a chain-level representative of `derivedHomAddEquivHomotopyHom` (`derivedHomAddEquivHomotopyHom_eq`,
`exists_derivedHom_rep`); the representative of `mk₀ c ∘ G(e)` (`mapExact_rep`, from
`Ext.mapExactFunctor_hom`, the shift compatibility of `mapDerivedCategoryFactors`
(`mapExact_shift_step`) and the resolution square (`mapExact_resolution_step`)); maps of Hom complexes
given by maps of cochains commuting with `δ`, on cocycles, cohomology classes and homology
(`homComplexMapOf`, `cocycleMapOf`, `cohomologyClassMapOf`, `homologyAddEquiv_symm_mapOf`), for
`α ↦ a ∘ G(α) ∘ φ` (`mapExactT`, `mapExactT_equivHomShift`).
-/

noncomputable section

universe w v u u'

open CategoryTheory Category Limits Abelian Opposite CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.HochschildSerreExt

section RepSpec


variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- Characterisation of `derivedHomAddEquivHomotopyHom` by a chain-level representative. -/
theorem derivedHomAddEquivHomotopyHom_eq (X M : C) (n : ℕ) (L : CochainComplex.Plus (InjectiveObject C))
    (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso C i)
    (y : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj X) ⟶
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj M))⟦(n : ℤ)⟧)
    (x : (CochainComplex.singleFunctor C 0).obj X ⟶
      ((((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)⟦(n : ℤ)⟧))
    (hx : DerivedCategory.Q.map x = y ≫ (DerivedCategory.Q.map i.hom)⟦(n : ℤ)⟧' ≫
      (DerivedCategory.Q.commShiftIso (n : ℤ)).inv.app
        (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)) :
    derivedHomAddEquivHomotopyHom X M n L i hi y = (HomotopyCategory.quotient C _).map x := by
  have : (((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj).IsKInjective :=
    (inferInstance : CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj))
  have hb := CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C _).obj ((CochainComplex.singleFunctor C 0).obj X))
    ((((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)⟦(n : ℤ)⟧)
  apply hb.1
  have hE : ∀ {A B : HomotopyCategory C (ComplexShape.up ℤ)} (hAB : Function.Bijective
      (DerivedCategory.Qh.mapAddHom (X := A) (Y := B))) (z : DerivedCategory.Qh.obj A ⟶ DerivedCategory.Qh.obj B),
      DerivedCategory.Qh.map ((AddEquiv.ofBijective _ hAB).symm z) = z :=
    fun hAB z => AddEquiv.apply_symm_apply (AddEquiv.ofBijective _ hAB) z
  simp only [derivedHomAddEquivHomotopyHom]
  erw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply, hE]
  have hn := DerivedCategory.quotientCompQhIso_hom_naturality x
  rw [← cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app _)]
  erw [hn, hx]
  simp only [postIsoAddEquiv_apply, preIsoAddEquiv_apply, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app]
  erw [postIsoAddEquiv_apply]
  exact whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ (whisker_eq _ (Category.comp_id _))))


end RepSpec

section MapExactRep


variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {C' : Type u'} [Category.{v} C'] [Abelian C'] [HasDerivedCategory C']
  (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **(★★)** The resolution comparison in the derived category. -/
theorem mapExact_resolution_step {M : C} {L : CochainComplex C ℤ} (i : (CochainComplex.singleFunctor C 0).obj M ⟶ L)
    {L' : CochainComplex C' ℤ} (i' : (CochainComplex.singleFunctor C' 0).obj (G.obj M) ⟶ L')
    (φ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ L')
    (hφ : DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i ≫ φ) =
      DerivedCategory.Q.map ((G.mapCochainComplexSingleFunctor 0).hom.app M ≫ i')) :
    G.mapDerivedCategory.map (DerivedCategory.Q.map i) ≫ G.mapDerivedCategoryFactors.hom.app L ≫
        DerivedCategory.Q.map φ =
      (G.mapDerivedCategorySingleFunctor 0).hom.app M ≫ DerivedCategory.Q.map i' := by
  have h1 := G.mapDerivedCategoryFactors_hom_naturality i
  have h2 := G.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app M
  rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp]
  erw [← h2]
  exact (Category.assoc _ _ _).symm.trans
    (eq_whisker (Iso.hom_inv_id_app_assoc G.mapDerivedCategoryFactors _ _) _)

/-- **(★)** Shifts: `G_D`, `Q` and `G` on complexes commute with `[n]` compatibly with
`mapDerivedCategoryFactors`. -/
theorem mapExact_shift_step (L : CochainComplex C ℤ) {L' : CochainComplex C' ℤ}
    (φ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ L') (n : ℤ) :
    G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).inv.app L) ≫
        G.mapDerivedCategoryFactors.hom.app (L⟦n⟧) ≫
        DerivedCategory.Q.map (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app L) ≫
        DerivedCategory.Q.map (φ⟦n⟧') =
      (G.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
        (G.mapDerivedCategoryFactors.hom.app L)⟦n⟧' ≫ (DerivedCategory.Q.map φ)⟦n⟧' ≫
        (DerivedCategory.Q.commShiftIso n).inv.app L' := by
  have hc := NatTrans.shift_app_comm G.mapDerivedCategoryFactors.hom n L
  have hq := (DerivedCategory.Q.commShiftIso n).hom.naturality φ
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_obj, Functor.comp_map, Category.assoc] at hc hq
  rw [← cancel_mono ((DerivedCategory.Q.commShiftIso n).hom.app L')]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [hq, ← reassoc_of% hc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  exact (whisker_eq _ (whisker_eq _ (Category.comp_id _))).symm

/-- The chain-level representative of `mk₀ c ∘ G(x)` from one of `x`. -/
theorem mapExact_rep [HasExt.{w} C] [HasExt.{w} C'] (X M : C) (n : ℕ) {L : CochainComplex C ℤ}
    (i : (CochainComplex.singleFunctor C 0).obj M ⟶ L) (xe : Ext.{w} X M n)
    (x : (CochainComplex.singleFunctor C 0).obj X ⟶ L⟦(n : ℤ)⟧)
    (hx : DerivedCategory.Q.map x = Ext.homAddEquiv xe ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧' ≫
      (DerivedCategory.Q.commShiftIso (n : ℤ)).inv.app L)
    {X' : C'} (c : X' ⟶ G.obj X) {L' : CochainComplex C' ℤ}
    (i' : (CochainComplex.singleFunctor C' 0).obj (G.obj M) ⟶ L')
    (φ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ L')
    (hφ : DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i ≫ φ) =
      DerivedCategory.Q.map ((G.mapCochainComplexSingleFunctor 0).hom.app M ≫ i')) :
    DerivedCategory.Q.map ((CochainComplex.singleFunctor C' 0).map c ≫
        (G.mapCochainComplexSingleFunctor 0).inv.app X ≫
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).map x ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (n : ℤ)).hom.app L ≫ φ⟦(n : ℤ)⟧') =
      Ext.homAddEquiv ((Ext.mk₀ c).comp (xe.mapExactFunctor G) (zero_add n)) ≫
        (DerivedCategory.Q.map i')⟦(n : ℤ)⟧' ≫ (DerivedCategory.Q.commShiftIso (n : ℤ)).inv.app L' := by
  have hS := mapExact_shift_step G L φ (n : ℤ)
  have hR := mapExact_resolution_step G i i' φ hφ
  have h1 := G.mapDerivedCategoryFactors_hom_naturality x
  have h2 := G.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app X
  have hN := (G.mapDerivedCategory.commShiftIso (n : ℤ)).hom.naturality (DerivedCategory.Q.map i)
  rw [Ext.homAddEquiv_apply, Ext.comp_hom, Ext.mk₀_hom, Ext.mapExactFunctor_hom, ShiftedHom.mk₀_comp]
  simp only [Functor.map_comp, Category.assoc]
  have hRn := congrArg (fun t => t⟦(n : ℤ)⟧') hR
  simp only [Functor.map_comp] at hRn
  have hx' := congrArg G.mapDerivedCategory.map hx
  simp only [Functor.map_comp] at hx'
  refine whisker_eq _ ?_
  erw [← reassoc_of% h2, ← reassoc_of% h1, hx']
  simp only [Category.assoc]
  erw [hS]
  simp only [Functor.comp_map] at hN
  erw [reassoc_of% hN, reassoc_of% hRn]
  simp only [ShiftedHom.map, Category.assoc]
  rfl


end MapExactRep


section MapOf

variable {C : Type u} [Category.{v} C] [Abelian C] {C' : Type u'} [Category.{v} C'] [Abelian C']
  {K L : CochainComplex C ℤ} {K' L' : CochainComplex C' ℤ}
  (t : ∀ p : ℤ, Cochain K L p →+ Cochain K' L' p)
  (ht : ∀ (p q : ℤ) (α : Cochain K L p), δ p q (t p α) = t q (δ p q α))

/-- A morphism of Hom complexes from a family of additive maps of cochains commuting with `δ`. -/
def homComplexMapOf : HomComplex K L ⟶ HomComplex K' L' where
  f p := AddCommGrpCat.ofHom (t p)
  comm' p q _ := by
    ext α
    exact ht p q α

/-- On cocycles. -/
def cocycleMapOf (n : ℤ) : Cocycle K L n →+ Cocycle K' L' n where
  toFun z := Cocycle.mk (t n z) (n + 1) rfl (by rw [ht, Cocycle.δ_eq_zero, map_zero])
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

/-- On cohomology classes. -/
def cohomologyClassMapOf (n : ℤ) : CohomologyClass K L n →+ CohomologyClass K' L' n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom K' L' n).comp (cocycleMapOf t ht n)) (by
      intro z hz
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, CohomologyClass.mkAddMonoidHom_apply,
        CohomologyClass.mk_eq_zero_iff]
      rw [mem_coboundaries_iff _ (n - 1) (by simp)] at hz ⊢
      obtain ⟨β, hβ⟩ := hz
      refine ⟨t (n - 1) β, ?_⟩
      rw [ht, hβ]
      rfl)

theorem cohomologyClassMapOf_mk (n : ℤ) (z : Cocycle K L n) :
    cohomologyClassMapOf t ht n (CohomologyClass.mk z) = CohomologyClass.mk (cocycleMapOf t ht n z) :=
  rfl

/-- The induced map of left homology data. -/
def homComplexMapOfMapData (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
        (homComplexMapOf t ht))
      (leftHomologyData K L n) (leftHomologyData K' L' n) where
  φK := AddCommGrpCat.ofHom (cocycleMapOf t ht n)
  φH := AddCommGrpCat.ofHom (cohomologyClassMapOf t ht n)
  commi := by ext; rfl
  commf' := by
    ext x
    exact Cocycle.ext (ht _ _ _).symm
  commπ := by ext; rfl

theorem homologyAddEquiv_symm_mapOf (n : ℤ) (c : CohomologyClass K L n) :
    (homologyAddEquiv K' L' n).symm (cohomologyClassMapOf t ht n c) =
      (HomologicalComplex.homologyMap (homComplexMapOf t ht) n).hom
        ((homologyAddEquiv K L n).symm c) := by
  have h := congrArg (fun g => g.hom ((homologyAddEquiv K L n).symm c))
    (homComplexMapOfMapData t ht n).homologyMap_comm
  apply (homologyAddEquiv K' L' n).injective
  rw [AddEquiv.apply_symm_apply]
  exact (h.trans (congrArg (cohomologyClassMapOf t ht n)
    ((homologyAddEquiv K L n).apply_symm_apply c))).symm

end MapOf

section ExactT

variable {C : Type u} [Category.{v} C] [Abelian C] {C' : Type u'} [Category.{v} C'] [Abelian C']
  (G : C ⥤ C') [G.Additive] {K : CochainComplex C ℤ} {K' : CochainComplex C' ℤ}
  (a : K' ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) {L : CochainComplex C ℤ}
  {L' : CochainComplex C' ℤ} (φ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ L')

/-- `α ↦ a ∘ G(α) ∘ φ` on cochains. -/
def mapExactT (p : ℤ) : Cochain K L p →+ Cochain K' L' p where
  toFun α := (Cochain.ofHom a).comp ((α.map G).comp (Cochain.ofHom φ) (add_zero p)) (zero_add p)
  map_zero' := by ext; simp
  map_add' α β := by ext; simp [Cochain.map_v]

theorem mapExactT_δ (p q : ℤ) (α : Cochain K L p) :
    δ p q (mapExactT G a φ p α) = mapExactT G a φ q (δ p q α) := by
  simp only [mapExactT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, δ_ofHom_comp, δ_comp_ofHom, δ_map]

theorem mapExactT_equivHomShift (n : ℤ) (x : K ⟶ L⟦n⟧) :
    (cocycleMapOf (mapExactT G a φ) (mapExactT_δ G a φ) n (Cocycle.equivHomShift x) : Cochain K' L' n) =
      Cocycle.equivHomShift (a ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map x ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app L ≫ φ⟦n⟧') := by
  ext p q hpq
  simp [cocycleMapOf, mapExactT, Cocycle.equivHomShift_apply, Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p),
    Cochain.map_v, Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq,
    Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q),
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
  subst hpq
  simp

end ExactT


section Assembly

theorem catIsoCancel {D : Type*} [Category D] {A B E F : D} (e₁ : A ≅ B) (e₂ : E ≅ F) (f : B ⟶ F) :
    e₁.inv ≫ ((e₁.hom ≫ f ≫ e₂.inv) ≫ e₂.hom) = f := by simp

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {C' : Type u'} [Category.{v} C'] [Abelian C'] [HasDerivedCategory C']
  (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem exists_derivedHom_rep (X M : C) (n : ℕ) (L : CochainComplex.Plus (InjectiveObject C))
    (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
    (y : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj X) ⟶
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj M))⟦(n : ℤ)⟧) :
    ∃ x : (CochainComplex.singleFunctor C 0).obj X ⟶
        ((((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)⟦(n : ℤ)⟧),
      DerivedCategory.Q.map x = y ≫ (DerivedCategory.Q.map i.hom)⟦(n : ℤ)⟧' ≫
        (DerivedCategory.Q.commShiftIso (n : ℤ)).inv.app
          (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj) := by
  have : (((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj).IsKInjective :=
    (inferInstance : CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj))
  obtain ⟨k, hk⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C _).obj ((CochainComplex.singleFunctor C 0).obj X))
    ((((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)⟦(n : ℤ)⟧)).2
      ((DerivedCategory.quotientCompQhIso C).hom.app _ ≫ (y ≫ (DerivedCategory.Q.map i.hom)⟦(n : ℤ)⟧' ≫
        (DerivedCategory.Q.commShiftIso (n : ℤ)).inv.app _) ≫ (DerivedCategory.quotientCompQhIso C).inv.app _)
  obtain ⟨x, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective k
  refine ⟨x, ?_⟩
  have hn := DerivedCategory.quotientCompQhIso_hom_naturality x
  have e1 : DerivedCategory.Q.map x = (DerivedCategory.quotientCompQhIso C).inv.app _ ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map x) ≫
        (DerivedCategory.quotientCompQhIso C).hom.app _ :=
    (Iso.inv_hom_id_app_assoc _ _ _).symm.trans (whisker_eq _ hn.symm)
  refine e1.trans ?_
  erw [hk]
  exact catIsoCancel ((DerivedCategory.quotientCompQhIso C).app _) ((DerivedCategory.quotientCompQhIso C).app _) _

end Assembly

theorem cohomologyClass_homAddEquiv_symm_quotient {D : Type*} [Category D] [Abelian D]
    {K₁ L₁ : CochainComplex D ℤ} {n : ℤ} (g : K₁ ⟶ L₁⟦n⟧) :
    CohomologyClass.homAddEquiv.symm ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map g) =
      CohomologyClass.mk (Cocycle.equivHomShift g) := by
  apply CohomologyClass.homAddEquiv.injective
  rw [AddEquiv.apply_symm_apply, CohomologyClass.homAddEquiv_apply, CohomologyClass.toHom_mk]
  congr 1
  exact (Cocycle.equivHomShift.symm_apply_apply g).symm

section PartA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C] [EnoughInjectives C]
  {C' : Type u'} [Category.{v} C'] [Abelian C'] [HasDerivedCategory C'] [EnoughInjectives C']
  [HasDerivedCategory AddCommGrpCat.{v}]
  (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The resolution-level comparison `Hom(X, L^•) → Hom(X', L'^•)`, `f ↦ c ≫ G f ≫ φ`. -/
def mapExactRho (X : C) {X' : C'} (c : X' ⟶ G.obj X) (L : CochainComplex C ℤ) {L' : CochainComplex C' ℤ}
    (φ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ L') :
    ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶
      ((preadditiveCoyoneda.obj (op X')).mapHomologicalComplex (ComplexShape.up ℤ)).obj L' :=
  (homComplexSingleIso X L).inv ≫
    homComplexMapOf (mapExactT G ((CochainComplex.singleFunctor C' 0).map c ≫
      (G.mapCochainComplexSingleFunctor 0).inv.app X) φ) (mapExactT_δ G _ φ) ≫
    (homComplexSingleIso X' L').hom

/-- **Naturality of `Ext ≅ H(R Hom)` along an exact functor** (resolution form): `mk₀ c ∘ G(−)` on Ext
corresponds to `H^n` of `mapExactRho` between the chosen resolutions. -/
theorem extAddEquivOfResolution_mapExactFunctor [HasExt.{w} C] [HasExt.{w} C'] (X M : C) (n : ℕ)
    (L : CochainComplex.Plus (InjectiveObject C))
    (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso C i) {X' : C'} (c : X' ⟶ G.obj X)
    (L' : CochainComplex.Plus (InjectiveObject C'))
    (i' : singlePlus (G.obj M) ⟶ (InjectiveObject.ι C').mapCochainComplexPlus.obj L')
    (hi' : CochainComplex.Plus.quasiIso C' i')
    (φ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj ⟶
      ((InjectiveObject.ι C').mapCochainComplexPlus.obj L').obj)
    (hφ : DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom ≫ φ) =
      DerivedCategory.Q.map ((G.mapCochainComplexSingleFunctor 0).hom.app M ≫ i'.hom))
    (xe : Ext.{w} X M n) :
    extAddEquivOfResolution X' (G.obj M) n L' i' hi' ((Ext.mk₀ c).comp (xe.mapExactFunctor G) (zero_add n)) =
      (homologyMapIsoRightDerived X' (G.obj M) n L' i' hi').hom.hom
        ((HomologicalComplex.homologyMap (mapExactRho G X c _ φ) (n : ℤ)).hom
          ((homologyMapIsoRightDerived X M n L i hi).inv.hom (extAddEquivOfResolution X M n L i hi xe))) := by
  obtain ⟨x, hx⟩ := exists_derivedHom_rep X M n L i (Ext.homAddEquiv xe)
  have h1 := derivedHomAddEquivHomotopyHom_eq X M n L i hi _ x hx
  have hx' := mapExact_rep G X M n i.hom xe x hx c i'.hom φ hφ
  have h1' := derivedHomAddEquivHomotopyHom_eq X' (G.obj M) n L' i' hi' _ _ hx'
  rw [extAddEquivOfResolution_apply, extAddEquivOfResolution_apply, h1, h1']
  have hc : ∀ z, (homologyMapIsoRightDerived X M n L i hi).inv.hom
      ((homologyMapIsoRightDerived X M n L i hi).hom.hom z) = z := fun z =>
    congrArg (fun φ => AddCommGrpCat.Hom.hom φ z) (homologyMapIsoRightDerived X M n L i hi).hom_inv_id
  erw [hc]
  erw [cohomologyClass_homAddEquiv_symm_quotient, cohomologyClass_homAddEquiv_symm_quotient]
  have hcoc := Cocycle.ext (mapExactT_equivHomShift G ((CochainComplex.singleFunctor C' 0).map c ≫
      (G.mapCochainComplexSingleFunctor 0).inv.app X) φ (n : ℤ) x)
  have hT := homologyAddEquiv_symm_mapOf (mapExactT G ((CochainComplex.singleFunctor C' 0).map c ≫
      (G.mapCochainComplexSingleFunctor 0).inv.app X) φ) (mapExactT_δ G _ φ) (n : ℤ)
      (CohomologyClass.mk (Cocycle.equivHomShift x))
  rw [cohomologyClassMapOf_mk, hcoc, Category.assoc] at hT
  have hsq : (homComplexSingleIso X ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj).hom ≫
      mapExactRho G X c _ φ =
      homComplexMapOf (mapExactT G ((CochainComplex.singleFunctor C' 0).map c ≫
        (G.mapCochainComplexSingleFunctor 0).inv.app X) φ) (mapExactT_δ G _ φ) ≫
        (homComplexSingleIso X' ((InjectiveObject.ι C').mapCochainComplexPlus.obj L').obj).hom := by
    simp [mapExactRho]
  have hρ := congrArg (fun f => HomologicalComplex.homologyMap f (n : ℤ)) hsq
  simp only [HomologicalComplex.homologyMap_comp] at hρ
  have hρz := congrArg (fun f => AddCommGrpCat.Hom.hom f
    ((homologyAddEquiv ((CochainComplex.singleFunctor C 0).obj X)
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj (n : ℤ)).symm
        (CohomologyClass.mk (Cocycle.equivHomShift x)))) hρ
  erw [hT]
  exact congrArg _ hρz.symm

end PartA

end CategoryTheory.HochschildSerreExt
