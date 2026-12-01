module

public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisAbstract
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Sites.Whiskering

/-! # Sections over the final object as invariants of a point with symmetries

Let `Φ` be a point of a site `(C, J)` with a final object `T`, and let a group `G` act
on `Φ` (a `PointAction`). For an abelian sheaf `F`, the germ map
`F(T) → F_Φ` lands in the `G`-invariants of the stalk. This file gives a criterion for it
to be a bijection onto the invariants. This is the site-theoretic form of the
computation of sections over a henselian local scheme as invariants of the stalk at the
closed geometric point.

* `eq_zero_of_germ_eq_zero`: if the neighbourhoods of the fiber elements of an object `W`
  cover `W`, a section of `F` over `W` whose germs at all fiber elements vanish is zero.
* `sectionsEquivInvariantsOfNbhd`: assume that every neighbourhood of the point covers
  `T`, and that every element of every fiber lifts to an element `v` of the fiber of an
  object `V` such that `G` acts transitively on the fiber of `V`, and such that sections
  over a fiber square `P` of `V` (an object through which every pair of maps to `V`
  factors) are detected by their germs at fiber elements. Then the germ map is a
  bijection `F(T) ≃ (F_Φ)^G`.

The gluing step follows the usual descent argument: an invariant germ is represented over
some `V`; its two pullbacks to `P` have the same germs by transitivity and invariance,
hence agree, and the section descends along the covering `V → T`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Manuscript.RC.KatoSupport

universe w v u'

section Criterion

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {Φ : J.Point.{w}}
  {G : Type w} [Group G] (A₀ : PointAction Φ G)

variable [LocallySmall.{w} C]

/-- If the neighbourhoods of all the fiber elements of `W` always cover `W`, a section of
an abelian sheaf over `W` with vanishing germs at all fiber elements is zero. -/
theorem eq_zero_of_germ_eq_zero {W : C}
    (hcov : ∀ (Y : Φ.fiber.obj W → C) (f : ∀ w, Y w ⟶ W),
      (∀ w, ∃ y : Φ.fiber.obj (Y w), Φ.fiber.map (f w) y = w) → Sieve.ofArrows Y f ∈ J W)
    (F : Sheaf J AddCommGrpCat.{w}) (c : F.obj.obj (op W))
    (hc : ∀ w : Φ.fiber.obj W, (Φ.toPresheafFiber W w F.obj).hom c = 0) : c = 0 := by
  have key : ∀ w : Φ.fiber.obj W, ∃ (Y : C) (f : Y ⟶ W) (y : Φ.fiber.obj Y),
      Φ.fiber.map f y = w ∧ F.obj.map f.op c = 0 := by
    intro w
    have h0 : (Φ.toPresheafFiber W w F.obj).hom c = (Φ.toPresheafFiber W w F.obj).hom 0 := by
      rw [hc, map_zero]
    obtain ⟨Y, f, y, hy, h⟩ := (Φ.toPresheafFiber_eq_iff' W w c 0).1 h0
    exact ⟨Y, f, y, hy, by rw [h, map_zero]⟩
  choose Y f y hy hzero using key
  have hS := hcov Y f (fun w => ⟨y w, hy w⟩)
  refine Sheaf.isSeparated F W _ hS c 0 ?_
  rintro Z g ⟨_, a, _, ⟨w⟩, rfl⟩
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hzero w, map_zero, map_zero]

variable {A₀}

omit [LocallySmall.{w} C] in
lemma germ_smul (F : Sheaf J AddCommGrpCat.{w}) (σ : G) {X : C} (t : Φ.fiber.obj X)
    (a : F.obj.obj (op X)) :
    (Φ.toPresheafFiber X (A₀.smul σ t) F.obj).hom a =
      ((A₀.stalkRep F σ).asHom).hom ((Φ.toPresheafFiber X t F.obj).hom a) :=
  (A₀.stalkRep_apply F σ X t a).symm

omit [LocallySmall.{w} C] in
lemma germ_map (F : Sheaf J AddCommGrpCat.{w}) {X Y : C} (f : X ⟶ Y) (x : Φ.fiber.obj X)
    (a : F.obj.obj (op Y)) :
    (Φ.toPresheafFiber X x F.obj).hom (F.obj.map f.op a) =
      (Φ.toPresheafFiber Y (Φ.fiber.map f x) F.obj).hom a := by
  rw [← Φ.toPresheafFiber_w f x F.obj]
  rfl

variable {T : C} (hT : IsTerminal T)

/-- The germ at the unique element of the fiber of a final object, as a map into the
invariants of the stalk. -/
def terminalGerm (A₀ : PointAction Φ G) (F : Sheaf J AddCommGrpCat.{w}) :
    F.obj.obj (op T) →+ invariants (A₀.stalkFunctor.obj F) ⊤ :=
  letI : Unique (Φ.fiber.obj T) := Φ.uniqueFiberObj T hT
  ((Φ.toPresheafFiber T default F.obj).hom).codRestrict _ (fun a σ _ => by
    change ((A₀.stalkRep F σ).asHom).hom ((Φ.toPresheafFiber T default F.obj).hom a) = _
    rw [← germ_smul, Subsingleton.elim (A₀.smul σ default) default])

lemma terminalGerm_apply (F : Sheaf J AddCommGrpCat.{w}) (t : Φ.fiber.obj T)
    (a : F.obj.obj (op T)) :
    (terminalGerm hT A₀ F a : (A₀.stalkFunctor.obj F).V) = (Φ.toPresheafFiber T t F.obj).hom a := by
  let : Unique (Φ.fiber.obj T) := Φ.uniqueFiberObj T hT
  rw [Subsingleton.elim t default]
  rfl

/-- **Sections over the final object are the invariants of the stalk**, under the
neighbourhood hypotheses described in the module docstring. The map is the germ map. -/
theorem terminalGerm_bijective (F : Sheaf J AddCommGrpCat.{w})
    (hcovT : ∀ (X : C) (_ : Φ.fiber.obj X) (f : X ⟶ T),
      Sieve.generate (Presieve.singleton f) ∈ J T)
    (hnbhd : ∀ (X : C) (x : Φ.fiber.obj X), ∃ (V : C) (g : V ⟶ X) (v : Φ.fiber.obj V),
      Φ.fiber.map g v = x ∧ (∀ v' : Φ.fiber.obj V, ∃ σ : G, A₀.smul σ v = v') ∧
      ∃ (P : C) (p₁ p₂ : P ⟶ V),
        (∀ (Y : C) (h₁ h₂ : Y ⟶ V), ∃ k : Y ⟶ P, k ≫ p₁ = h₁ ∧ k ≫ p₂ = h₂) ∧
        ∀ c : F.obj.obj (op P),
          (∀ w : Φ.fiber.obj P, (Φ.toPresheafFiber _ w F.obj).hom c = 0) → c = 0) :
    Function.Bijective (terminalGerm hT A₀ F) := by
  let : Unique (Φ.fiber.obj T) := Φ.uniqueFiberObj T hT
  constructor
  · -- injectivity: a section with zero germ vanishes on a neighbourhood, which covers `T`
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 : (Φ.toPresheafFiber T default F.obj).hom a =
        (Φ.toPresheafFiber T default F.obj).hom 0 := by
      rw [map_zero]
      exact congrArg Subtype.val ha
    obtain ⟨Y, f, y, -, h⟩ := (Φ.toPresheafFiber_eq_iff' T default a 0).1 h0
    refine Sheaf.isSeparated F T _ (hcovT Y y f) a 0 ?_
    rintro Z g ⟨Z', b, _, ⟨⟩, rfl⟩
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h]
  · -- surjectivity: descend an invariant germ along a transitive neighbourhood
    rintro ⟨s, hs⟩
    obtain ⟨X, x, b, rfl⟩ := Φ.toPresheafFiber_jointly_surjective s
    obtain ⟨V, g, v, hgv, htr, P, p₁, p₂, hP, hsep⟩ := hnbhd X x
    obtain ⟨β, hβdef⟩ : ∃ β : F.obj.obj (op V), β = F.obj.map g.op b := ⟨_, rfl⟩
    have hβ : ∀ v' : Φ.fiber.obj V,
        (Φ.toPresheafFiber V v' F.obj).hom β = (Φ.toPresheafFiber X x F.obj).hom b := by
      intro v'
      obtain ⟨σ, rfl⟩ := htr v'
      rw [germ_smul, hβdef, germ_map, hgv]
      exact hs σ (Subgroup.mem_top σ)
    have hpr : F.obj.map p₁.op β = F.obj.map p₂.op β := by
      rw [← sub_eq_zero]
      apply hsep
      intro w
      rw [map_sub, germ_map F p₁, germ_map F p₂, hβ, hβ, sub_self]
    have hind : ∀ (Y : C) (h₁ h₂ : Y ⟶ V), F.obj.map h₁.op β = F.obj.map h₂.op β := by
      intro Y h₁ h₂
      obtain ⟨k, hk₁, hk₂⟩ := hP Y h₁ h₂
      calc F.obj.map h₁.op β = F.obj.map k.op (F.obj.map p₁.op β) := by
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hk₁]
        _ = F.obj.map k.op (F.obj.map p₂.op β) := by rw [hpr]
        _ = F.obj.map h₂.op β := by
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hk₂]
    let g' : V ⟶ T := hT.from V
    let S : Sieve T := Sieve.generate (Presieve.singleton g')
    have hsheaf : Presieve.IsSheafFor (F.obj ⋙ forget AddCommGrpCat.{w}) (S : Presieve T) :=
      ((isSheaf_iff_isSheaf_of_type _ _).1
        ((sheafCompose J (forget AddCommGrpCat.{w})).obj F).2) _ (hcovT V v g')
    have hex : ∀ {Y : C} {k : Y ⟶ T}, S k → ∃ h : Y ⟶ V, h ≫ g' = k := by
      rintro Y k ⟨Y', h, f, ⟨⟩, rfl⟩
      exact ⟨h, rfl⟩
    let fam : Presieve.FamilyOfElements (F.obj ⋙ forget AddCommGrpCat.{w}) (S : Presieve T) :=
      fun Y k hk => F.obj.map (hex hk).choose.op β
    have hfam : fam.Compatible := by
      rintro Y₁ Y₂ Z h₁ h₂ f₁ f₂ hf₁ hf₂ -
      change F.obj.map h₁.op (F.obj.map (hex hf₁).choose.op β) =
        F.obj.map h₂.op (F.obj.map (hex hf₂).choose.op β)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, ← op_comp, ← op_comp]
      exact hind Z _ _
    obtain ⟨a, ha, -⟩ := hsheaf fam hfam
    have hag : F.obj.map g'.op a = β := by
      have hg'S : S g' := ⟨V, 𝟙 V, g', Presieve.singleton.mk, Category.id_comp _⟩
      refine (ha g' hg'S).trans ?_
      change F.obj.map (hex hg'S).choose.op β = β
      rw [hind V (hex hg'S).choose (𝟙 V)]
      simp
    refine ⟨a, Subtype.ext ?_⟩
    change (Φ.toPresheafFiber T default F.obj).hom a = (Φ.toPresheafFiber X x F.obj).hom b
    rw [← hβ v, ← hag, germ_map, Subsingleton.elim (Φ.fiber.map g' v) default]

/-- The germ map as an isomorphism `F(T) ≃+ (F_Φ)^G`. -/
def sectionsEquivInvariantsOfNbhd (F : Sheaf J AddCommGrpCat.{w})
    (hcovT : ∀ (X : C) (_ : Φ.fiber.obj X) (f : X ⟶ T),
      Sieve.generate (Presieve.singleton f) ∈ J T)
    (hnbhd : ∀ (X : C) (x : Φ.fiber.obj X), ∃ (V : C) (g : V ⟶ X) (v : Φ.fiber.obj V),
      Φ.fiber.map g v = x ∧ (∀ v' : Φ.fiber.obj V, ∃ σ : G, A₀.smul σ v = v') ∧
      ∃ (P : C) (p₁ p₂ : P ⟶ V),
        (∀ (Y : C) (h₁ h₂ : Y ⟶ V), ∃ k : Y ⟶ P, k ≫ p₁ = h₁ ∧ k ≫ p₂ = h₂) ∧
        ∀ c : F.obj.obj (op P),
          (∀ w : Φ.fiber.obj P, (Φ.toPresheafFiber _ w F.obj).hom c = 0) → c = 0) :
    F.obj.obj (op T) ≃+ invariants (A₀.stalkFunctor.obj F) ⊤ :=
  AddEquiv.ofBijective (terminalGerm hT A₀ F) (terminalGerm_bijective hT F hcovT hnbhd)

end Criterion

end ZInQ.Manuscript.RC.KatoSupport
