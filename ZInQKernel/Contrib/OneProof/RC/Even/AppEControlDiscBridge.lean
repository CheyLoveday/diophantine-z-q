import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlSixBridge

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the `Ext` bridge for any profinite group

The identity equivalence `DiscMod H ≌ DiscreteModCat H` (the abelian structure of the six-term development vs
the one of the étale–Galois package) identifies their `Ext` groups, for any topological group `H` and any `Ext`
universes (`discCqExt`, via `Adjunction.extEquiv`), compatibly with composition by morphisms
(`discCqExt_comp_mk₀`). At `H = G_S` this is `sixCqExt`; at `H = G₂` it bridges the local side.
-/

universe u w₁ w₂

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.EtaleGaloisComparison

section Bridge

variable (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The identity of the category of discrete `H`-modules, from the abelian structure of the six-term
development to the one of the étale–Galois package (a definition). -/
def discCqEquiv : DiscMod H ≌ DiscreteModCat H :=
  CategoryTheory.Equivalence.refl

/-- The identity functor is additive (PROVED). -/
theorem discCqEquiv_functor_additive : (discCqEquiv H).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The inverse identity functor is additive (PROVED). -/
theorem discCqEquiv_inverse_additive : (discCqEquiv H).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

attribute [local instance] discCqEquiv_functor_additive discCqEquiv_inverse_additive

variable [HasExt.{w₁} (DiscMod H)] [HasExt.{w₂} (DiscreteModCat H)]

/-- **`Ext` in the six-term setting is `Ext` in the étale–Galois package** (a definition). -/
def discCqExt {X Y : DiscMod H} (n : ℕ) :
    Ext.{w₁} X Y n ≃+ Ext.{w₂} ((discCqEquiv H).functor.obj X) ((discCqEquiv H).functor.obj Y) n :=
  ((discCqEquiv H).toAdjunction.extEquiv (X := X) (Y := (discCqEquiv H).functor.obj Y) (n := n)).symm

/-- **The identification commutes with composition by a morphism** (PROVED). -/
theorem discCqExt_comp_mk₀ {X Y Y' : DiscMod H} (n : ℕ) (e : Ext.{w₁} X Y n) (f : Y ⟶ Y') :
    discCqExt H n (e.comp (Ext.mk₀ f) (add_zero n)) =
      (discCqExt H n e).comp (Ext.mk₀ ((discCqEquiv H).functor.map f)) (add_zero n) :=
  (discCqEquiv H).toAdjunction.extEquiv_symm_naturality_right₀ (X := X)
    (Y₁ := (discCqEquiv H).functor.obj Y) (Y₂ := (discCqEquiv H).functor.obj Y') e
    ((discCqEquiv H).functor.map f)

end Bridge

end ZInQ.Manuscript.RC.Even.ExpStar
