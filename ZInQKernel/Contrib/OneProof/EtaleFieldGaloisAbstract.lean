module

public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Abelian sheaves at a point with a group of symmetries

Let `Φ` be a point of a site `(C, J)` and let a topological group `G` act on
`Φ` by endomorphisms of points. This file builds the stalk functor
`F ↦ Φ.sheafFiber.obj F` with its `G`-action and the functor in the other direction
`M ↦ (X ↦ {G-equivariant maps Φ.fiber.obj X → M})`.

Assume four properties. Every element of a fiber has an open stabilizer. Every
open subgroup contains the stabilizer of a point of some transitive fiber. Every
point of a fiber lifts to a transitive fiber. The point detects isomorphisms of
abelian sheaves. Then the two functors are inverse equivalences between abelian
sheaves on `(C, J)` and discrete `G`-modules.

For `C = (Spec K)_ét`, `Φ` the geometric point given by a separable closure, and
`G = Gal(Kˢ/K)`, this is Stacks, Lemma 59.59.1 (tag 04JQ). The proof there
reduces to Theorem 59.56.3 (tag 03QT). The inverse functor follows the proof
of Theorem 59.56.3 and Lemma 58.2.2 (tag 03QR). Discrete `G`-modules are as in
Stacks, Definition 59.57.1 (Section 59.57, tag 0A2H): the stabilizer of every
element is open.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Limits Opposite

namespace ZInQ.Contrib.EtaleFieldGalois

section DiscreteModules

variable (G : Type w) [Group G]

variable {G} in
/-- The stabilizer of an element of a `G`-module. -/
def stabSubgroup (M : Action AddCommGrpCat.{w} G) (x : M.V) : Subgroup G where
  carrier := {g : G | (M.ρ g).asHom.hom x = x}
  one_mem' := by
    change (M.ρ 1).asHom.hom x = x
    rw [map_one]
    rfl
  mul_mem' {a b} ha hb := by
    change (M.ρ (a * b)).asHom.hom x = x
    rw [map_mul, End.mul_asHom]
    change (M.ρ a).asHom.hom ((M.ρ b).asHom.hom x) = x
    rw [show (M.ρ b).asHom.hom x = x from hb]
    exact ha
  inv_mem' {a} ha := by
    change (M.ρ a⁻¹).asHom.hom x = x
    have h1 : (M.ρ a⁻¹).asHom.hom ((M.ρ a).asHom.hom x) = x := by
      change (M.ρ a⁻¹ * M.ρ a).asHom.hom x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [show (M.ρ a).asHom.hom x = x from ha] at h1
    exact h1

variable {G} in
lemma rho_mul_apply (M : Action AddCommGrpCat.{w} G) (a b : G) (x : M.V) :
    (M.ρ (a * b)).asHom.hom x = (M.ρ a).asHom.hom ((M.ρ b).asHom.hom x) := by
  rw [map_mul, End.mul_asHom]
  rfl

variable {G} in
lemma rho_one_apply (M : Action AddCommGrpCat.{w} G) (x : M.V) :
    (M.ρ 1).asHom.hom x = x := by
  rw [map_one]
  rfl

variable {G} in
/-- The `H`-invariants `M^H` of a `G`-module, for a subgroup `H`. -/
def invariants (M : Action AddCommGrpCat.{w} G) (H : Subgroup G) : AddSubgroup M.V where
  carrier := {m | ∀ σ ∈ H, (M.ρ σ).asHom.hom m = m}
  zero_mem' := fun σ _ => map_zero _
  add_mem' := fun ha hb σ hσ => by rw [map_add, ha σ hσ, hb σ hσ]
  neg_mem' := fun ha σ hσ => by rw [map_neg, ha σ hσ]

variable [TopologicalSpace G]

/-- A `G`-module (an object of `Action AddCommGrpCat G`) is discrete if the
stabilizer of every element is open (Stacks, Definition 59.57.1). -/
def IsDiscreteAction : ObjectProperty (Action AddCommGrpCat.{w} G) :=
  fun M => ∀ x : M.V, IsOpen {g : G | (M.ρ g).asHom.hom x = x}

/-- The category `Mod_G` of discrete `G`-modules (Stacks, Definition 59.57.1),
as a full subcategory of `G`-modules. -/
abbrev DiscreteGMod := (IsDiscreteAction G).FullSubcategory

end DiscreteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A group `G` acting on a point `Φ` of a site through endomorphisms of points.
Since morphisms of points are natural maps of fiber functors in the opposite
direction, `act (σ * τ) = act σ ≫ act τ` gives a left action on fibers. -/
structure PointAction (Φ : J.Point.{w}) (G : Type w) [Group G] where
  /-- the endomorphism of the point attached to a group element -/
  act : G → (Φ ⟶ Φ)
  act_one : act 1 = 𝟙 Φ
  act_mul : ∀ σ τ, act (σ * τ) = act σ ≫ act τ

namespace PointAction

variable {Φ : J.Point.{w}} {G : Type w} [Group G] (A : PointAction Φ G)

/-- The action of `G` on the fiber `Φ.fiber.obj X`. -/
def smul (σ : G) {X : C} (t : Φ.fiber.obj X) : Φ.fiber.obj X := (A.act σ).hom.app X t

lemma smul_one {X : C} (t : Φ.fiber.obj X) : A.smul 1 t = t := by
  simp [smul, A.act_one]

lemma smul_mul (σ τ : G) {X : C} (t : Φ.fiber.obj X) :
    A.smul (σ * τ) t = A.smul σ (A.smul τ t) := by
  simp [smul, A.act_mul]

lemma map_smul {X Y : C} (f : X ⟶ Y) (σ : G) (t : Φ.fiber.obj X) :
    Φ.fiber.map f (A.smul σ t) = A.smul σ (Φ.fiber.map f t) :=
  (NatTrans.naturality_apply (A.act σ).hom f t).symm

section Stalk

variable (F : Sheaf J AddCommGrpCat.{w})

lemma toPresheafFiber_comp_act (σ : G) (X : C) (t : Φ.fiber.obj X) :
    Φ.toPresheafFiber X t F.obj ≫ (GrothendieckTopology.Point.Hom.sheafFiber (A.act σ)).app F =
      Φ.toPresheafFiber X (A.smul σ t) F.obj := by
  simp [GrothendieckTopology.Point.Hom.sheafFiber, smul, GrothendieckTopology.Point.sheafFiber]

/-- The `G`-action on the stalk of an abelian sheaf (Stacks, equation 59.56.0.1). -/
def stalkRep : G →* End (Φ.sheafFiber.obj F) where
  toFun σ := End.of ((GrothendieckTopology.Point.Hom.sheafFiber (A.act σ)).app F)
  map_one' := by
    ext1
    simp [A.act_one]
  map_mul' σ τ := by
    ext1
    simp [A.act_mul]

lemma stalkRep_apply (σ : G) (X : C) (t : Φ.fiber.obj X) (a : F.obj.obj (op X)) :
    ((A.stalkRep F σ).asHom).hom ((Φ.toPresheafFiber X t F.obj).hom a) =
      (Φ.toPresheafFiber X (A.smul σ t) F.obj).hom a := by
  rw [← A.toPresheafFiber_comp_act F σ X t]
  rfl

end Stalk

/-- The stalk functor from abelian sheaves to `G`-modules. -/
def stalkFunctor : Sheaf J AddCommGrpCat.{w} ⥤ Action AddCommGrpCat.{w} G where
  obj F := ⟨Φ.sheafFiber.obj F, A.stalkRep F⟩
  map {F F'} g :=
    { hom := Φ.sheafFiber.map g
      comm := fun σ =>
        ((GrothendieckTopology.Point.Hom.sheafFiber (A.act σ)).naturality g).symm }

section Inverse

variable (M : Action AddCommGrpCat.{w} G)

/-- The `G`-equivariant maps `Φ.fiber.obj X → M`. -/
def equivariantMaps (X : C) : AddSubgroup (Φ.fiber.obj X → M.V) where
  carrier := {φ | ∀ (σ : G) (t : Φ.fiber.obj X), φ (A.smul σ t) = (M.ρ σ).asHom.hom (φ t)}
  zero_mem' := by
    intro σ t
    simp
  add_mem' := by
    intro φ ψ hφ hψ σ t
    simp [hφ σ t, hψ σ t]
  neg_mem' := by
    intro φ hφ σ t
    simp [hφ σ t]

/-- Restriction of equivariant maps along `f : X ⟶ Y`. -/
def restrict {X Y : C} (f : X ⟶ Y) :
    A.equivariantMaps M Y →+ A.equivariantMaps M X where
  toFun φ := ⟨fun t => φ.1 (Φ.fiber.map f t), fun σ t => by
    change φ.1 (Φ.fiber.map f (A.smul σ t)) = _
    rw [A.map_smul]
    exact φ.2 σ _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of `G`-equivariant maps from fibers to `M`. -/
def invPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj X := AddCommGrpCat.of (A.equivariantMaps M X.unop)
  map f := AddCommGrpCat.ofHom (A.restrict M f.unop)
  map_id X := by
    ext φ
    simp [restrict]
  map_comp f g := by
    ext φ
    simp [restrict]

end Inverse

section Sheaf

variable (M : Action AddCommGrpCat.{w} G)

/-- Gluing step for the sheaf property: two lifts of the same fiber element through
members of a sieve give the same value of a compatible family. This uses only
that the category of elements of `Φ.fiber` is cofiltered. -/
lemma compatible_eval_eq {X : C} {S : Presieve X}
    (x : Presieve.FamilyOfElements (A.invPresheaf M ⋙ forget AddCommGrpCat) S)
    (hx : x.Compatible) {Y Y' : C} {f : Y ⟶ X} {f' : Y' ⟶ X} (hf : S f) (hf' : S f')
    (y : Φ.fiber.obj Y) (y' : Φ.fiber.obj Y') (h : Φ.fiber.map f y = Φ.fiber.map f' y') :
    (x f hf : A.equivariantMaps M Y).1 y = (x f' hf' : A.equivariantMaps M Y').1 y' := by
  obtain ⟨k, g, g', hgg'⟩ := IsCofiltered.cospan
    (Functor.Elements.homMk (x := Φ.fiber.elementsMk Y y)
      (y := Φ.fiber.elementsMk X (Φ.fiber.map f y)) f rfl)
    (Functor.Elements.homMk (x := Φ.fiber.elementsMk Y' y')
      (y := Φ.fiber.elementsMk X (Φ.fiber.map f y)) f' h.symm)
  have hcomp : g.hom ≫ f = g'.hom ≫ f' := congrArg Functor.Elements.Hom.hom hgg'
  have key := hx g.hom g'.hom hf hf' hcomp
  have := congrArg (fun z : A.equivariantMaps M k.obj => z.1 k.val) key
  simp only at this
  have hg : Φ.fiber.map g.hom k.val = y := g.map_val
  have hg' : Φ.fiber.map g'.hom k.val = y' := g'.map_val
  rw [← hg, ← hg']
  exact this

variable [ReflectsLimitsOfSize.{v, max v u} (forget AddCommGrpCat.{w})]

lemma isSheaf_invPresheaf : Presheaf.IsSheaf J (A.invPresheaf M) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat.{w})
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  have hlift : ∀ t : Φ.fiber.obj X, ∃ (Y : C) (f : Y ⟶ X) (_ : S f) (y : Φ.fiber.obj Y),
      Φ.fiber.map f y = t := fun t => Φ.jointly_surjective S hS t
  choose Y f hf y hy using hlift
  let φ : A.equivariantMaps M X := ⟨fun t => (x (f t) (hf t) : A.equivariantMaps M (Y t)).1 (y t),
    fun σ t => by
      change (x (f _) (hf _) : A.equivariantMaps M _).1 (y _) = _
      rw [A.compatible_eval_eq M x hx (hf (A.smul σ t)) (hf t) (y _) (A.smul σ (y t))
        (by rw [hy, A.map_smul, hy])]
      exact (x (f t) (hf t) : A.equivariantMaps M (Y t)).2 σ (y t)⟩
  refine ⟨φ, ?_, ?_⟩
  · intro Z g hg
    apply Subtype.ext
    funext z
    change (x (f _) (hf _) : A.equivariantMaps M _).1 (y _) = _
    exact A.compatible_eval_eq M x hx (hf _) hg (y _) z (by rw [hy]; rfl)
  · intro ψ hψ
    apply Subtype.ext
    funext t
    have := congrArg (fun z : A.equivariantMaps M (Y t) => z.1 (y t)) (hψ (f t) (hf t))
    simp only at this
    change ψ.1 t = (x (f t) (hf t) : A.equivariantMaps M (Y t)).1 (y t)
    rw [← this]
    change ψ.1 t = ψ.1 (Φ.fiber.map (f t) (y t))
    rw [hy]

end Sheaf



section Functors

/-- Postcomposition of equivariant maps with a morphism of `G`-modules. -/
def postcomp {M N : Action AddCommGrpCat.{w} G} (g : M ⟶ N) (X : C) :
    A.equivariantMaps M X →+ A.equivariantMaps N X where
  toFun φ := ⟨fun t => g.hom.hom (φ.1 t), fun σ t => by
    change g.hom.hom (φ.1 (A.smul σ t)) = _
    rw [φ.2 σ t]
    exact congrArg (fun h => h.hom (φ.1 t)) (g.comm σ)⟩
  map_zero' := by
    apply Subtype.ext
    funext t
    exact map_zero g.hom.hom
  map_add' φ ψ := by
    apply Subtype.ext
    funext t
    exact map_add g.hom.hom (φ.1 t) (ψ.1 t)

variable [ReflectsLimitsOfSize.{v, max v u} (forget AddCommGrpCat.{w})]

/-- The functor from `G`-modules to abelian sheaves sending `M` to the sheaf
`X ↦ Hom_G(Φ.fiber.obj X, M)`. For the étale site of a field this is the
inverse in the proof of Stacks, Theorem 59.56.3 (tag 03QT). -/
def invFunctor : Action AddCommGrpCat.{w} G ⥤ Sheaf J AddCommGrpCat.{w} where
  obj M := ⟨A.invPresheaf M, A.isSheaf_invPresheaf M⟩
  map {M N} g := ObjectProperty.homMk
    { app := fun X => AddCommGrpCat.ofHom (A.postcomp g X.unop)
      naturality := fun X Y f => by
        ext φ
        rfl }
  map_id M := by
    apply ObjectProperty.hom_ext
    ext X φ
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    ext X φ
    rfl

/-- The unit `F ⟶ (invFunctor ∘ stalkFunctor) F`: a section `a ∈ F(X)` goes to the
equivariant map `t ↦ [a]_t` into the stalk. -/
def unitApp (F : Sheaf J AddCommGrpCat.{w}) : F ⟶ A.invFunctor.obj (A.stalkFunctor.obj F) :=
  ObjectProperty.homMk
    { app := fun X => AddCommGrpCat.ofHom
        { toFun := fun a => ⟨fun t => (Φ.toPresheafFiber X.unop t F.obj).hom a,
            fun σ t => (A.stalkRep_apply F σ X.unop t a).symm⟩
          map_zero' := by
            apply Subtype.ext
            funext t
            exact map_zero _
          map_add' := fun a b => by
            apply Subtype.ext
            funext t
            exact map_add _ a b }
      naturality := fun X Y f => by
        ext a
        apply Subtype.ext
        funext t
        change (Φ.toPresheafFiber Y.unop t F.obj).hom (F.obj.map f a) =
          (Φ.toPresheafFiber X.unop (Φ.fiber.map f.unop t) F.obj).hom a
        exact Φ.toPresheafFiber_w_apply f.unop t F.obj a }

/-- The evaluation map `[φ]_t ↦ φ(t)` from the stalk of `invFunctor M` to `M`. -/
def counitHom (M : Action AddCommGrpCat.{w} G) :
    Φ.sheafFiber.obj (A.invFunctor.obj M) ⟶ M.V :=
  Φ.presheafFiberDesc (P := A.invPresheaf M)
    (fun X t => AddCommGrpCat.ofHom
      { toFun := fun φ => (φ : A.equivariantMaps M X).1 t
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (fun X Y f t => by
      ext φ
      rfl)

lemma counitHom_apply (M : Action AddCommGrpCat.{w} G) (X : C) (t : Φ.fiber.obj X)
    (φ : A.equivariantMaps M X) :
    (A.counitHom M).hom ((Φ.toPresheafFiber X t (A.invPresheaf M)).hom φ) = φ.1 t := by
  have := Φ.toPresheafFiber_presheafFiberDesc (P := A.invPresheaf M)
    (fun X t => AddCommGrpCat.ofHom
      { toFun := fun φ => (φ : A.equivariantMaps M X).1 t
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (fun X Y f t => by
      ext φ
      rfl) X t
  exact congrArg (fun h => h.hom φ) this

/-- The counit as a morphism of `G`-modules. -/
def counitApp (M : Action AddCommGrpCat.{w} G) :
    A.stalkFunctor.obj (A.invFunctor.obj M) ⟶ M where
  hom := A.counitHom M
  comm σ := by
    apply Φ.presheafFiber_hom_ext
    intro X t
    ext φ
    change (A.counitHom M).hom (((A.stalkRep (A.invFunctor.obj M) σ).asHom).hom
      ((Φ.toPresheafFiber X t (A.invFunctor.obj M).obj).hom φ)) =
      (M.ρ σ).asHom.hom ((A.counitHom M).hom
        ((Φ.toPresheafFiber X t (A.invFunctor.obj M).obj).hom φ))
    rw [A.stalkRep_apply (A.invFunctor.obj M) σ X t φ]
    exact (A.counitHom_apply M X (A.smul σ t) φ).trans
      ((φ.2 σ t).trans (congrArg _ (A.counitHom_apply M X t φ).symm))

end Functors


/-- The stabilizer of a point of a fiber. -/
def fiberStab {X : C} (t : Φ.fiber.obj X) : Subgroup G where
  carrier := {σ | A.smul σ t = t}
  one_mem' := A.smul_one t
  mul_mem' {a b} ha hb := by
    change A.smul (a * b) t = t
    rw [A.smul_mul, show A.smul b t = t from hb]
    exact ha
  inv_mem' {a} ha := by
    change A.smul a⁻¹ t = t
    have h1 : A.smul a⁻¹ (A.smul a t) = t := by
      rw [← A.smul_mul, inv_mul_cancel, A.smul_one]
    rw [show A.smul a t = t from ha] at h1
    exact h1


section Evaluation

variable {X : C} (t₀ : Φ.fiber.obj X) (htr : ∀ t : Φ.fiber.obj X, ∃ σ, A.smul σ t₀ = t)

lemma rho_eq_of_smul_eq {M : Action AddCommGrpCat.{w} G} {m : M.V}
    (hm : m ∈ invariants M (A.fiberStab t₀)) {σ₁ σ₂ : G}
    (h : A.smul σ₁ t₀ = A.smul σ₂ t₀) : (M.ρ σ₁).asHom.hom m = (M.ρ σ₂).asHom.hom m := by
  have hmem : σ₂⁻¹ * σ₁ ∈ A.fiberStab t₀ := by
    change A.smul (σ₂⁻¹ * σ₁) t₀ = t₀
    rw [A.smul_mul, h, ← A.smul_mul, inv_mul_cancel, A.smul_one]
  calc (M.ρ σ₁).asHom.hom m = (M.ρ (σ₂ * (σ₂⁻¹ * σ₁))).asHom.hom m := by
        rw [mul_inv_cancel_left]
    _ = (M.ρ σ₂).asHom.hom m := by rw [rho_mul_apply, hm _ hmem]

/-- Evaluation at a point `t₀` of a transitive fiber identifies equivariant maps
`Φ.fiber.obj X → M` with the invariants of the stabilizer of `t₀`. -/
def evalEquiv (M : Action AddCommGrpCat.{w} G) :
    A.equivariantMaps M X ≃+ invariants M (A.fiberStab t₀) where
  toFun φ := ⟨φ.1 t₀, fun σ hσ => (φ.2 σ t₀).symm.trans (congrArg φ.1 hσ)⟩
  invFun m := ⟨fun t => (M.ρ (htr t).choose).asHom.hom m.1, fun τ t => by
    rw [← rho_mul_apply]
    apply A.rho_eq_of_smul_eq t₀ m.2
    rw [(htr _).choose_spec, A.smul_mul, (htr t).choose_spec]⟩
  left_inv φ := by
    apply Subtype.ext
    funext t
    change (M.ρ (htr t).choose).asHom.hom (φ.1 t₀) = φ.1 t
    rw [← φ.2, (htr t).choose_spec]
  right_inv m := by
    apply Subtype.ext
    change (M.ρ (htr t₀).choose).asHom.hom m.1 = m.1
    rw [A.rho_eq_of_smul_eq t₀ m.2 (σ₂ := 1) (by rw [(htr t₀).choose_spec, A.smul_one]),
      rho_one_apply]
  map_add' _ _ := rfl

lemma evalEquiv_apply (M : Action AddCommGrpCat.{w} G) (φ : A.equivariantMaps M X) :
    (A.evalEquiv t₀ htr M φ : M.V) = φ.1 t₀ := rfl

end Evaluation

variable [TopologicalSpace G]

/-- Hypotheses on a point with a group action that make the stalk functor an
equivalence onto discrete modules. For the geometric point of `Spec K` and
`G = Gal(Kˢ/K)` they are proved in the companion file. -/
structure GaloisHypotheses : Prop where
  /-- every point of a fiber has an open stabilizer -/
  isOpen_stab : ∀ (X : C) (t : Φ.fiber.obj X), IsOpen ((A.fiberStab t : Subgroup G) : Set G)
  /-- every open subgroup contains the stabilizer of a point of a transitive fiber -/
  exists_transitive_le : ∀ U : Subgroup G, IsOpen (U : Set G) →
    ∃ (X : C) (t : Φ.fiber.obj X), A.fiberStab t ≤ U ∧ ∀ t' : Φ.fiber.obj X, ∃ σ, A.smul σ t = t'
  /-- every point of a fiber lifts to a point of a transitive fiber -/
  exists_transitive_lift : ∀ (X : C) (t : Φ.fiber.obj X), ∃ (Y : C) (f : Y ⟶ X)
    (y : Φ.fiber.obj Y), Φ.fiber.map f y = t ∧ ∀ y' : Φ.fiber.obj Y, ∃ σ, A.smul σ y = y'
  /-- the point detects isomorphisms of abelian sheaves -/
  reflects_iso : ∀ {F F' : Sheaf J AddCommGrpCat.{w}} (g : F ⟶ F'),
    IsIso (Φ.sheafFiber.map g) → IsIso g

variable [IsTopologicalGroup G] [LocallySmall.{w} C] {A}

lemma stalk_isDiscrete (hA : A.GaloisHypotheses) (F : Sheaf J AddCommGrpCat.{w}) :
    IsDiscreteAction G (A.stalkFunctor.obj F) := by
  intro x
  obtain ⟨X, t, a, rfl⟩ := Φ.toPresheafFiber_jointly_surjective x
  change IsOpen ((stabSubgroup (A.stalkFunctor.obj F) _ : Subgroup G) : Set G)
  refine Subgroup.isOpen_mono ?_ (hA.isOpen_stab X t)
  intro σ hσ
  change ((A.stalkRep F σ).asHom).hom ((Φ.toPresheafFiber X t F.obj).hom a) = _
  rw [A.stalkRep_apply F σ X t a, show A.smul σ t = t from hσ]
  rfl

variable [ReflectsLimitsOfSize.{v, max v u} (forget AddCommGrpCat.{w})]

omit [IsTopologicalGroup G] in
lemma counitHom_injective (hA : A.GaloisHypotheses) (M : Action AddCommGrpCat.{w} G) :
    Function.Injective (A.counitHom M).hom := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨X, t, φ, rfl⟩ := Φ.toPresheafFiber_jointly_surjective p
  have h0 : (φ : A.equivariantMaps M X).1 t = 0 := (A.counitHom_apply M X t φ).symm.trans hp
  obtain ⟨Y, f, y, hy, htr⟩ := hA.exists_transitive_lift X t
  have hres : A.restrict M f φ = 0 := by
    apply Subtype.ext
    funext y'
    obtain ⟨σ, rfl⟩ := htr y'
    change φ.1 (Φ.fiber.map f (A.smul σ y)) = 0
    rw [A.map_smul, hy, φ.2 σ t, h0]
    exact map_zero _
  have e1 : (Φ.toPresheafFiber Y y (A.invPresheaf M)).hom (A.restrict M f φ) =
      (Φ.toPresheafFiber X (Φ.fiber.map f y) (A.invPresheaf M)).hom φ :=
    Φ.toPresheafFiber_w_apply f y (A.invPresheaf M) φ
  rw [← hy]
  exact e1.symm.trans ((congrArg _ hres).trans (map_zero _))

omit [IsTopologicalGroup G] [LocallySmall.{w} C] in
lemma counitHom_surjective (hA : A.GaloisHypotheses) (M : Action AddCommGrpCat.{w} G)
    (hM : IsDiscreteAction G M) : Function.Surjective (A.counitHom M).hom := by
  intro m
  obtain ⟨X, t, hle, htr⟩ := hA.exists_transitive_le (stabSubgroup M m) (hM m)
  choose c hc using htr
  have key : ∀ σ₁ σ₂ : G, A.smul σ₁ t = A.smul σ₂ t →
      (M.ρ σ₁).asHom.hom m = (M.ρ σ₂).asHom.hom m := by
    intro σ₁ σ₂ h
    have hmem : σ₂⁻¹ * σ₁ ∈ A.fiberStab t := by
      change A.smul (σ₂⁻¹ * σ₁) t = t
      rw [A.smul_mul, h, ← A.smul_mul, inv_mul_cancel, A.smul_one]
    have h2 : (M.ρ (σ₂⁻¹ * σ₁)).asHom.hom m = m := hle hmem
    calc (M.ρ σ₁).asHom.hom m = (M.ρ (σ₂ * (σ₂⁻¹ * σ₁))).asHom.hom m := by
          rw [mul_inv_cancel_left]
      _ = (M.ρ σ₂).asHom.hom m := by rw [rho_mul_apply, h2]
  let φ : A.equivariantMaps M X := ⟨fun t' => (M.ρ (c t')).asHom.hom m, fun τ t' => by
    change (M.ρ (c (A.smul τ t'))).asHom.hom m = (M.ρ τ).asHom.hom ((M.ρ (c t')).asHom.hom m)
    rw [← rho_mul_apply]
    apply key
    rw [hc, A.smul_mul, hc]⟩
  refine ⟨(Φ.toPresheafFiber X t (A.invPresheaf M)).hom φ, ?_⟩
  rw [A.counitHom_apply]
  change (M.ρ (c t)).asHom.hom m = m
  rw [key (c t) 1 (by rw [hc, A.smul_one]), rho_one_apply]

omit [IsTopologicalGroup G] in
lemma isIso_counitHom (hA : A.GaloisHypotheses) (M : Action AddCommGrpCat.{w} G)
    (hM : IsDiscreteAction G M) : IsIso (A.counitHom M) := by
  rw [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat.{w}), isIso_iff_bijective]
  exact ⟨A.counitHom_injective hA M, A.counitHom_surjective hA M hM⟩

omit [IsTopologicalGroup G] in
lemma isIso_counitApp (hA : A.GaloisHypotheses) (M : Action AddCommGrpCat.{w} G)
    (hM : IsDiscreteAction G M) : IsIso (A.counitApp M) := by
  have : IsIso (A.counitApp M).hom := A.isIso_counitHom hA M hM
  exact Action.isIso_of_hom_isIso (A.counitApp M)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallySmall.{w} C] in
lemma sheafFiber_map_unitApp_comp_counitHom (F : Sheaf J AddCommGrpCat.{w}) :
    Φ.sheafFiber.map (A.unitApp F) ≫ A.counitHom (A.stalkFunctor.obj F) = 𝟙 _ := by
  apply Φ.presheafFiber_hom_ext
  intro X t
  ext a
  change (A.counitHom (A.stalkFunctor.obj F)).hom
    ((Φ.presheafFiber.map (A.unitApp F).hom) ((Φ.toPresheafFiber X t F.obj).hom a)) =
    (Φ.toPresheafFiber X t F.obj).hom a
  rw [Φ.toPresheafFiber_naturality_apply]
  exact A.counitHom_apply (A.stalkFunctor.obj F) X t _

lemma isIso_unitApp (hA : A.GaloisHypotheses) (F : Sheaf J AddCommGrpCat.{w}) :
    IsIso (A.unitApp F) := by
  apply hA.reflects_iso
  have hc : IsIso (A.counitHom (A.stalkFunctor.obj F)) :=
    A.isIso_counitHom hA _ (stalk_isDiscrete hA F)
  have h2 : IsIso (Φ.sheafFiber.map (A.unitApp F) ≫ A.counitHom (A.stalkFunctor.obj F)) := by
    rw [A.sheafFiber_map_unitApp_comp_counitHom F]
    exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hc h2

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallySmall.{w} C] in
lemma counitHom_naturality {M N : Action AddCommGrpCat.{w} G} (g : M ⟶ N) (X : C)
    (t : Φ.fiber.obj X) (φ : A.equivariantMaps M X) :
    (A.counitHom N).hom ((Φ.presheafFiber.map (A.invFunctor.map g).hom).hom
      ((Φ.toPresheafFiber X t (A.invPresheaf M)).hom φ)) =
      g.hom.hom ((A.counitHom M).hom ((Φ.toPresheafFiber X t (A.invPresheaf M)).hom φ)) := by
  have := Φ.toPresheafFiber_naturality_apply (A.invFunctor.map g).hom X t φ
  exact (congrArg (A.counitHom N).hom this).trans ((A.counitHom_apply N X t _).trans
    (congrArg _ (A.counitHom_apply M X t φ).symm))

variable (A)

/-- The stalk functor, with values in discrete `G`-modules. -/
def stalkFunctorDiscrete (hA : A.GaloisHypotheses) :
    Sheaf J AddCommGrpCat.{w} ⥤ DiscreteGMod G :=
  ObjectProperty.lift _ A.stalkFunctor (stalk_isDiscrete hA)

/-- The inverse functor, restricted to discrete `G`-modules. -/
def invFunctorDiscrete : DiscreteGMod G ⥤ Sheaf J AddCommGrpCat.{w} :=
  ObjectProperty.ι _ ⋙ A.invFunctor

/-- The unit isomorphism `F ≅ invFunctor (stalk F)`. -/
def unitIso (hA : A.GaloisHypotheses) :
    𝟭 (Sheaf J AddCommGrpCat.{w}) ≅ A.stalkFunctorDiscrete hA ⋙ A.invFunctorDiscrete :=
  NatIso.ofComponents (fun F => @asIso _ _ _ _ (A.unitApp F) (isIso_unitApp hA F)) (by
    intro F F' g
    apply ObjectProperty.hom_ext
    ext X a
    apply Subtype.ext
    funext t
    exact (Φ.toPresheafFiber_naturality_apply g.hom X.unop t a).symm)

/-- The counit isomorphism `stalk (invFunctor M) ≅ M` for discrete `M`. -/
def counitIso (hA : A.GaloisHypotheses) :
    A.invFunctorDiscrete ⋙ A.stalkFunctorDiscrete hA ≅ 𝟭 (DiscreteGMod G) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
      (@asIso _ _ _ _ (A.counitApp M.obj) (isIso_counitApp hA M.obj M.property))) (by
    intro M N g
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply Φ.presheafFiber_hom_ext
    intro X t
    ext φ
    exact A.counitHom_naturality g.hom X t φ)

/-- **Stacks, Lemma 59.59.1 (tag 04JQ)**, abstract form: under `GaloisHypotheses`,
the stalk functor is an equivalence between abelian sheaves and discrete `G`-modules. -/
def sheafEquivDiscrete (hA : A.GaloisHypotheses) :
    Sheaf J AddCommGrpCat.{w} ≌ DiscreteGMod G :=
  CategoryTheory.Equivalence.mk (A.stalkFunctorDiscrete hA) A.invFunctorDiscrete (A.unitIso hA) (A.counitIso hA)


/-- **Sections over a transitive object are invariants.** If the fiber of `X` is a
single orbit containing `t₀`, then `F(X)` is identified with the invariants in the
stalk of the stabilizer of `t₀`, by `a ↦ [a]_{t₀}`. For `X = Spec L` this is
`F(Spec L) = (F_x̄)^{G_L}`; for `X = Spec K` it is Stacks, Lemma 59.56.5 (tag 04JM). -/
def sectionsEquivInvariants (hA : A.GaloisHypotheses) (F : Sheaf J AddCommGrpCat.{w}) {X : C}
    (t₀ : Φ.fiber.obj X) (htr : ∀ t : Φ.fiber.obj X, ∃ σ, A.smul σ t₀ = t) :
    F.obj.obj (op X) ≃+ invariants (A.stalkFunctor.obj F) (A.fiberStab t₀) :=
  (((sheafToPresheaf J _).mapIso ((A.unitIso hA).app F)).app (op X)).addCommGroupIsoToAddEquiv.trans
    (A.evalEquiv t₀ htr (A.stalkFunctor.obj F))

lemma sectionsEquivInvariants_apply (hA : A.GaloisHypotheses) (F : Sheaf J AddCommGrpCat.{w})
    {X : C} (t₀ : Φ.fiber.obj X) (htr : ∀ t : Φ.fiber.obj X, ∃ σ, A.smul σ t₀ = t)
    (a : F.obj.obj (op X)) :
    (A.sectionsEquivInvariants hA F t₀ htr a).1 =
      (Φ.toPresheafFiber X t₀ F.obj).hom a := rfl

end PointAction

end ZInQ.Contrib.EtaleFieldGalois
