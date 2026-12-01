import ZInQKernel.Contrib.OneProof.HochschildSerreExtExactFunctor

/-! # Components of `mapExactRho`

`mapExactRho_f`: in degree `p`, `mapExactRho G X c L φ` sends `f : X ⟶ L^p` to `c ≫ G f ≫ φ^p`.
-/

noncomputable section

universe v u u'

open CategoryTheory Category Limits Abelian Opposite CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.HochschildSerreExt

variable {C : Type u} [Category.{v} C] [Abelian C] {C' : Type u'} [Category.{v} C'] [Abelian C']
  (G : C ⥤ C') [G.Additive]

theorem mapExactRho_f (X : C) {X' : C'} (c : X' ⟶ G.obj X) (L : CochainComplex C ℤ) {L' : CochainComplex C' ℤ}
    (φ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ L') (p : ℤ) (f : X ⟶ L.X p) :
    ((mapExactRho G X c L φ).f p).hom f = c ≫ G.map f ≫ φ.f p := by
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X').inv ≫
    ((Cochain.ofHom ((singleFunctor C' 0).map c ≫ (G.mapCochainComplexSingleFunctor 0).inv.app X)).comp
        (((Cochain.fromSingleMk f (zero_add p)).map G).comp (Cochain.ofHom φ) (add_zero p)) (zero_add p)).v 0 p
      (zero_add p) = _
  rw [Cochain.comp_v _ _ (zero_add p) 0 0 p (by simp) (by simp),
    Cochain.comp_v _ _ (add_zero p) 0 p p (by simp) (by simp)]
  simp [Cochain.fromSingleMk_v, Cochain.map_v, Functor.mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex]
  simp [CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, eqToHom_map]

end CategoryTheory.HochschildSerreExt
