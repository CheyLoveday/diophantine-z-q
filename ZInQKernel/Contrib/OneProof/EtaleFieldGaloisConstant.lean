module

public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisAbstract
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-! # The stalk of a constant sheaf, with its group action

For a point `Φ` with an action of `G`, the stalk of the constant sheaf with value
`M` is `M`, and `G` acts trivially on it.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Limits Opposite

namespace ZInQ.Contrib.EtaleFieldGalois

namespace PointAction

section Helpers

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : J.Point.{w})

/-- All germ maps of a constant presheaf agree. -/
lemma toPresheafFiber_const_eq (M : AddCommGrpCat.{w}) {X Y : C} (x : Φ.fiber.obj X)
    (y : Φ.fiber.obj Y) :
    Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj M) =
      Φ.toPresheafFiber Y y ((Functor.const Cᵒᵖ).obj M) := by
  have key : ∀ {X : C} (x : Φ.fiber.obj X) (k : Φ.fiber.Elements)
      (g : k ⟶ Φ.fiber.elementsMk X x),
      Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj M) =
        Φ.toPresheafFiber k.obj k.val ((Functor.const Cᵒᵖ).obj M) := by
    intro X x k g
    have h := Φ.toPresheafFiber_w g.hom k.val ((Functor.const Cᵒᵖ).obj M)
    rw [g.map_val] at h
    simpa using h.symm
  exact (key x _ (IsCofiltered.minToLeft _ _)).trans
    (key y _ (IsCofiltered.minToRight (Φ.fiber.elementsMk X x) _)).symm

/-- The fiber of the constant presheaf with value `M` is `M`. -/
def presheafFiberConstIso (M : AddCommGrpCat.{w}) :
    Φ.presheafFiber.obj ((Functor.const Cᵒᵖ).obj M) ≅ M where
  hom := Φ.presheafFiberDesc (fun _ _ => 𝟙 M) (fun _ _ _ _ => by simp)
  inv := Φ.toPresheafFiber (IsCofiltered.nonempty (C := Φ.fiber.Elements)).some.obj
    (IsCofiltered.nonempty (C := Φ.fiber.Elements)).some.val ((Functor.const Cᵒᵖ).obj M)
  hom_inv_id := by
    apply Φ.presheafFiber_hom_ext
    intro X x
    simp only [GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc,
      Category.comp_id]
    exact toPresheafFiber_const_eq Φ M _ _
  inv_hom_id := Φ.toPresheafFiber_presheafFiberDesc _ _ _ _

lemma presheafFiberConstIso_inv (M : AddCommGrpCat.{w}) (X : C) (x : Φ.fiber.obj X) :
    (presheafFiberConstIso Φ M).inv = Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj M) :=
  toPresheafFiber_const_eq Φ M _ _

section Sheafify

variable [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The fiber of the sheafification of the constant presheaf with value `M` is `M`. -/
def presheafFiberSheafifyConstIso (M : AddCommGrpCat.{w}) :
    Φ.presheafFiber.obj (sheafify J ((Functor.const Cᵒᵖ).obj M)) ≅ M :=
  (asIso (Φ.presheafFiber.map (toSheafify J ((Functor.const Cᵒᵖ).obj M)))).symm ≪≫
    presheafFiberConstIso Φ M

lemma presheafFiberSheafifyConstIso_inv (M : AddCommGrpCat.{w}) (X : C) (x : Φ.fiber.obj X) :
    (presheafFiberSheafifyConstIso Φ M).inv =
      (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app (op X) ≫
        Φ.toPresheafFiber X x (sheafify J ((Functor.const Cᵒᵖ).obj M)) := by
  rw [presheafFiberSheafifyConstIso, Iso.trans_inv, Iso.symm_inv, asIso_hom,
    presheafFiberConstIso_inv Φ M X x]
  exact Φ.toPresheafFiber_naturality (toSheafify J ((Functor.const Cᵒᵖ).obj M)) X x

variable {Φ} {G : Type w} [Group G] (A : PointAction Φ G)

lemma presheafFiberSheafifyConstIso_inv_comp_act (M : AddCommGrpCat.{w}) (σ : G) :
    (presheafFiberSheafifyConstIso Φ M).inv ≫
        (GrothendieckTopology.Point.Hom.presheafFiber (A.act σ)).app
          (sheafify J ((Functor.const Cᵒᵖ).obj M)) =
      (presheafFiberSheafifyConstIso Φ M).inv := by
  obtain ⟨k⟩ := IsCofiltered.nonempty (C := Φ.fiber.Elements)
  conv_rhs => rw [presheafFiberSheafifyConstIso_inv Φ M k.obj ((A.act σ).hom.app k.obj k.val)]
  rw [presheafFiberSheafifyConstIso_inv Φ M k.obj k.val, Category.assoc]
  congr 1
  simp

end Sheafify

end Helpers

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {Φ : J.Point.{w}}
  {G : Type w} [Group G] (A : PointAction Φ G) [LocallySmall.{w} C]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The stalk of the constant sheaf with value `M` is `M` with the trivial action. -/
def stalkConstantSheafIso (M : AddCommGrpCat.{w}) :
    A.stalkFunctor.obj ((constantSheaf J AddCommGrpCat.{w}).obj M) ≅ Action.trivial G M :=
  Action.mkIso (presheafFiberSheafifyConstIso Φ M) (fun σ => by
    change (GrothendieckTopology.Point.Hom.presheafFiber (A.act σ)).app
          (sheafify J ((Functor.const Cᵒᵖ).obj M)) ≫ (presheafFiberSheafifyConstIso Φ M).hom =
        (presheafFiberSheafifyConstIso Φ M).hom ≫ 𝟙 M
    rw [Category.comp_id, ← cancel_epi (presheafFiberSheafifyConstIso Φ M).inv,
      reassoc_of% (A.presheafFiberSheafifyConstIso_inv_comp_act M σ)])

end PointAction

end ZInQ.Contrib.EtaleFieldGalois
