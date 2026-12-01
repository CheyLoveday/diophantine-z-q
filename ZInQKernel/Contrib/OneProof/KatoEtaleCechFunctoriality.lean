module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.ColimitLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Functoriality of Čech complexes `cechComplexFunctor U` of presheaves of abelian groups:
in the family `U` (isomorphic families), along a functor preserving finite products,
exactness under filtered colimits of presheaves (finite families), and isomorphisms
induced by presheaf maps which are isomorphisms on finite products of members of `U`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe v u'

section Generic

variable {C : Type u'} [Category.{v} C] {A : Type*} [Category A] [HasProducts.{v} A]
  [Preadditive A]

/-- An isomorphism of simplicial objects in formal coproducts induces an isomorphism of
the associated cochain complex functors. -/
def cechFun_cochainIso {E E' : SimplicialObject (FormalCoproduct.{v} C)} (α : E ≅ E') :
    FormalCoproduct.cochainComplexFunctor (A := A) E ≅
      FormalCoproduct.cochainComplexFunctor (A := A) E' :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (FormalCoproduct.evalOp C A)
    ((Functor.whiskeringLeft _ _ A).mapIso
      { hom := NatTrans.rightOp α.inv
        inv := NatTrans.rightOp α.hom
        hom_inv_id := by rw [← NatTrans.rightOp_comp, α.hom_inv_id, NatTrans.rightOp_id]
        inv_hom_id := by rw [← NatTrans.rightOp_comp, α.inv_hom_id, NatTrans.rightOp_id] }))
    (AlgebraicTopology.alternatingCofaceMapComplex A)

end Generic

section IsoOfIso

variable {C : Type u'} [Category.{v} C] [HasFiniteProducts C] {ι : Type v}

/-- An objectwise isomorphism of families gives an isomorphism of formal coproducts. -/
def cechFun_familyIso {U U' : ι → C} (e : ∀ a, U a ≅ U' a) :
    FormalCoproduct.mk _ U ≅ FormalCoproduct.mk _ U' :=
  FormalCoproduct.isoOfComponents (Equiv.refl ι) e

/-- Isomorphic families give isomorphic Čech complex functors. -/
def cechComplexFunctorIsoOfIso {U U' : ι → C} (e : ∀ a, U a ≅ U' a) :
    (cechComplexFunctor U : (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤ _) ≅ cechComplexFunctor U' :=
  cechFun_cochainIso (FormalCoproduct.cechFunctor.mapIso (cechFun_familyIso e))

/-- isomorphic families give isomorphic Čech complexes, naturally in the presheaf -/
def cechComplexIsoOfIso {C : Type u'} [Category.{v} C] [HasFiniteProducts C] {ι : Type v}
    {U U' : ι → C} (e : ∀ a, U a ≅ U' a) (P : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    (cechComplexFunctor U).obj P ≅ (cechComplexFunctor U').obj P :=
  (cechComplexFunctorIsoOfIso e).app P

@[reassoc]
lemma cechComplexIsoOfIso_hom_naturality {U U' : ι → C} (e : ∀ a, U a ≅ U' a)
    {P P' : Cᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P') :
    (cechComplexFunctor U).map φ ≫ (cechComplexIsoOfIso e P').hom =
      (cechComplexIsoOfIso e P).hom ≫ (cechComplexFunctor U').map φ :=
  (cechComplexFunctorIsoOfIso e).hom.naturality φ

@[reassoc]
lemma cechComplexIsoOfIso_inv_naturality {U U' : ι → C} (e : ∀ a, U a ≅ U' a)
    {P P' : Cᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P') :
    (cechComplexFunctor U').map φ ≫ (cechComplexIsoOfIso e P').inv =
      (cechComplexIsoOfIso e P).inv ≫ (cechComplexFunctor U).map φ :=
  (cechComplexFunctorIsoOfIso e).inv.naturality φ

end IsoOfIso

section Comp

variable {C : Type u'} [Category.{v} C] {D : Type*} [Category.{v} D] (Φ : C ⥤ D)

/-- A functor `C ⥤ D` induces a functor on formal coproducts. -/
@[simps]
def cechFun_fcMap : FormalCoproduct.{v} C ⥤ FormalCoproduct.{v} D where
  obj X := ⟨X.I, fun i => Φ.obj (X.obj i)⟩
  map f := ⟨f.f, fun i => Φ.map (f.φ i)⟩
  map_id X := FormalCoproduct.hom_ext rfl (fun i => by simp)
  map_comp f g := FormalCoproduct.hom_ext rfl (fun i => by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the pulled-back presheaf on formal coproducts. -/
def cechFun_evalOpComp :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{v}).obj Φ.op ⋙
        FormalCoproduct.evalOp.{v} C AddCommGrpCat.{v} ≅
      FormalCoproduct.evalOp.{v} D AddCommGrpCat.{v} ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{v}).obj (cechFun_fcMap Φ).op :=
  NatIso.ofComponents (fun P => NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      refine Pi.hom_ext _ _ (fun i => ?_)
      simp
      exact Pi.lift_comp_π _ _)) (by
    intro P P' φ
    ext X : 2
    refine Pi.hom_ext _ _ (fun i => ?_)
    simp
    exact Pi.map_π _ _)

variable [HasFiniteProducts C] [HasFiniteProducts D] [PreservesFiniteProducts Φ]
  {ι : Type v} (U : ι → C)

set_option backward.isDefEq.respectTransparency false in
/-- The Čech simplicial object of the image family. -/
def cechFun_cechCompIso :
    (FormalCoproduct.mk _ U).cech ⋙ cechFun_fcMap Φ ≅
      (FormalCoproduct.mk _ (fun a => Φ.obj (U a))).cech :=
  NatIso.ofComponents
    (fun n => FormalCoproduct.isoOfComponents (Equiv.refl _)
      (fun i => PreservesProduct.iso Φ _)) (by
    intro n m f
    refine FormalCoproduct.hom_ext rfl (fun i => ?_)
    dsimp
    refine Pi.hom_ext _ _ (fun j => ?_)
    simp only [FormalCoproduct.isoOfComponents_hom_φ, PreservesProduct.iso_hom, Category.assoc,
      Category.comp_id, cechFun_fcMap_map_φ, FormalCoproduct.mapPower_φ]
    erw [piComparison_comp_π, ← Φ.map_comp, Pi.lift_comp_π, Pi.lift_comp_π, piComparison_comp_π])

/-- The Čech complex functor of the image family, as a natural isomorphism. -/
def cechComplexFunctorCompIso :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{v}).obj Φ.op ⋙ cechComplexFunctor U ≅
      cechComplexFunctor (fun a => Φ.obj (U a)) :=
  Iso.trans (Y := ((FormalCoproduct.evalOp.{v} D AddCommGrpCat.{v} ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{v}).obj (cechFun_fcMap Φ).op) ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{v}).obj (FormalCoproduct.mk _ U).cech.rightOp) ⋙
        AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v})
    (Functor.isoWhiskerRight (Functor.isoWhiskerRight (cechFun_evalOpComp Φ)
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{v}).obj (FormalCoproduct.mk _ U).cech.rightOp))
      (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}))
    (cechFun_cochainIso (A := AddCommGrpCat.{v}) (cechFun_cechCompIso Φ U))

end Comp

/-- a functor preserving finite products: Čech complex of the pulled-back presheaf -/
def cechComplexCompIso {C : Type u'} [Category.{v} C] [HasFiniteProducts C]
    {D : Type*} [Category.{v} D] [HasFiniteProducts D] (Φ : C ⥤ D) [PreservesFiniteProducts Φ]
    {ι : Type v} (U : ι → C) (P : Dᵒᵖ ⥤ AddCommGrpCat.{v}) :
    (cechComplexFunctor U).obj (Φ.op ⋙ P) ≅ (cechComplexFunctor (fun a => Φ.obj (U a))).obj P :=
  (cechComplexFunctorCompIso Φ U).app P

section CompNat

variable {C : Type u'} [Category.{v} C] [HasFiniteProducts C]
    {D : Type*} [Category.{v} D] [HasFiniteProducts D] (Φ : C ⥤ D) [PreservesFiniteProducts Φ]
    {ι : Type v} (U : ι → C)

@[reassoc]
lemma cechComplexCompIso_hom_naturality {P P' : Dᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P') :
    (cechComplexFunctor U).map (Functor.whiskerLeft Φ.op φ) ≫ (cechComplexCompIso Φ U P').hom =
      (cechComplexCompIso Φ U P).hom ≫ (cechComplexFunctor (fun a => Φ.obj (U a))).map φ :=
  (cechComplexFunctorCompIso Φ U).hom.naturality φ

@[reassoc]
lemma cechComplexCompIso_inv_naturality {P P' : Dᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P') :
    (cechComplexFunctor (fun a => Φ.obj (U a))).map φ ≫ (cechComplexCompIso Φ U P').inv =
      (cechComplexCompIso Φ U P).inv ≫ (cechComplexFunctor U).map (Functor.whiskerLeft Φ.op φ) :=
  (cechComplexFunctorCompIso Φ U).inv.naturality φ

end CompNat

/-- a presheaf map that is an isomorphism on all the finite products of members of the family
induces an isomorphism of Čech complexes -/
theorem cechComplex_isIso_map {C : Type u'} [Category.{v} C] [HasFiniteProducts C]
    {ι : Type v} (U : ι → C) {P P' : Cᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P')
    (h : ∀ (n : ℕ) (k : Fin (n + 1) → ι), IsIso (φ.app (op (∏ᶜ (fun a => U (k a)))))) :
    IsIso ((cechComplexFunctor U).map φ) := by
  have : ∀ n : ℕ, IsIso (((cechComplexFunctor U).map φ).f n) := by
    intro n
    have := h n
    change IsIso (Limits.Pi.map fun (i : Fin (n + 1) → ι) => φ.app (op (∏ᶜ (fun a => U (i a)))))
    infer_instance
  apply HomologicalComplex.Hom.isIso_of_components

section Colim

variable {C : Type u'} [Category.{v} C] [HasFiniteProducts C] {ι : Type v} (U : ι → C)

set_option backward.isDefEq.respectTransparency false in
/-- Degree `m` of the Čech complex functor, as a limit of evaluations of presheaves. -/
def cechFun_degreeIso (m : ℕ) :
    (cechComplexFunctor U : (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤ _) ⋙ HomologicalComplex.eval _ _ m ≅
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{v}).obj
        (Discrete.functor fun (i : Fin (m + 1) → ι) => op (∏ᶜ fun a => U (i a))) ⋙ lim :=
  NatIso.ofComponents (fun P => HasLimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _)) (by
    intro P P' φ
    apply limit.hom_ext
    rintro ⟨i⟩
    simp only [Functor.comp_map, HomologicalComplex.eval_map, lim_map, Category.assoc,
      HasLimit.isoOfNatIso_hom_π, limMap_π, Discrete.natIso_hom_app, Iso.refl_hom,
      Category.comp_id, HasLimit.isoOfNatIso_hom_π_assoc, Category.id_comp]
    exact Pi.map_π (fun (i : Fin (m + 1) → ι) => φ.app (op (∏ᶜ fun a => U (i a)))) i)

/-- Finite limits of abelian groups commute with filtered colimits. -/
lemma cechFun_lim_preservesColimitsOfShape (T : Type v) [Finite T] (K : Type v)
    [SmallCategory K] [IsFiltered K] :
    PreservesColimitsOfShape K (lim : (Discrete T ⥤ AddCommGrpCat.{v}) ⥤ _) :=
  (preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim _ _ _).2 inferInstance

/-- Each degree of the Čech complex functor preserves filtered colimits (finite families). -/
def cechFun_isColimitDegree [Finite ι] {K : Type v} [SmallCategory K] [IsFiltered K]
    (Q : K ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{v})) (c : Cocone Q) (hc : IsColimit c) (m : ℕ) :
    IsColimit (((cechComplexFunctor U : (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤ _) ⋙
      HomologicalComplex.eval _ _ m).mapCocone c) :=
  haveI := cechFun_lim_preservesColimitsOfShape.{v} (Fin (m + 1) → ι) K
  IsColimit.mapCoconeEquiv (cechFun_degreeIso U m).symm (isColimitOfPreserves _ hc)

end Colim

/-- exactness of Čech complexes passes to filtered colimits of presheaves (finite families) -/
theorem cechComplex_exactAt_of_isColimit {C : Type u'} [Category.{v} C] [HasFiniteProducts C]
    {ι : Type v} [Finite ι] (U : ι → C) {K : Type v} [SmallCategory K] [IsFiltered K]
    (Q : K ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{v})) (c : Cocone Q) (hc : IsColimit c) (n : ℕ)
    (h : ∀ k, ((cechComplexFunctor U).obj (Q.obj k)).ExactAt n) :
    ((cechComplexFunctor U).obj c.pt).ExactAt n := by
  set F := (cechComplexFunctor U : (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤ _) with hF
  have hdeg := cechFun_isColimitDegree U Q c hc
  have key : ∀ (L : CochainComplex AddCommGrpCat.{v} ℕ), L.ExactAt n ↔
      ∀ x : L.X n, L.d n (n + 1) x = 0 →
        ∃ y : L.X ((ComplexShape.up ℕ).prev n), L.d _ n y = x := by
    intro L
    rw [HomologicalComplex.exactAt_iff' L ((ComplexShape.up ℕ).prev n) n (n + 1) rfl (by simp),
      ShortComplex.ab_exact_iff]
    rfl
  rw [key]
  intro x hx
  obtain ⟨k, y, hy⟩ := Concrete.isColimit_exists_rep _ (hdeg n) x
  replace hy : (F.map (c.ι.app k)).f n y = x := hy
  subst hy
  have h1 : (F.map (c.ι.app k)).f (n + 1) ((F.obj (Q.obj k)).d n (n + 1) y) = 0 := by
    have e := ConcreteCategory.congr_hom ((F.map (c.ι.app k)).comm n (n + 1)) y
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
    rw [← e]
    exact hx
  obtain ⟨k', e₁, e₂, he⟩ := Concrete.isColimit_exists_of_rep_eq _ (hdeg (n + 1))
    ((F.obj (Q.obj k)).d n (n + 1) y) 0 (by
      change (F.map (c.ι.app k)).f (n + 1) _ = (F.map (c.ι.app k)).f (n + 1) 0
      rw [map_zero]
      exact h1)
  replace he : (F.map (Q.map e₁)).f (n + 1) ((F.obj (Q.obj k)).d n (n + 1) y) = 0 := by
    refine he.trans ?_
    change (F.map (Q.map e₂)).f (n + 1) 0 = 0
    rw [map_zero]
  have hz : (F.obj (Q.obj k')).d n (n + 1) ((F.map (Q.map e₁)).f n y) = 0 := by
    have e := ConcreteCategory.congr_hom ((F.map (Q.map e₁)).comm n (n + 1)) y
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
    rw [e]
    exact he
  obtain ⟨w, hw⟩ := (key _).1 (h k') _ hz
  refine ⟨(F.map (c.ι.app k')).f _ w, ?_⟩
  have e := ConcreteCategory.congr_hom
    ((F.map (c.ι.app k')).comm ((ComplexShape.up ℕ).prev n) n) w
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  refine e.trans ?_
  rw [hw, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, ← F.map_comp, c.w]

/-- Exactness at a degree transfers along isomorphisms of complexes (both directions; one
direction is `HomologicalComplex.ExactAt.of_iso`). -/
lemma cechFun_exactAt_iff_of_iso {K L : CochainComplex AddCommGrpCat.{v} ℕ} (e : K ≅ L) (n : ℕ) :
    K.ExactAt n ↔ L.ExactAt n :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

end ZInQ.Manuscript.RC.KatoSupport
