module

public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisAbstract
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Transfer

/-! # The abelian category of discrete modules over a topological group

Let `G` be a topological group. A `G`-module (an object of `Action AddCommGrpCat G`)
is discrete if every element has an open stabilizer (Serre, *Galois Cohomology*,
I.2.1; Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I.1 and II.1;
Stacks, Definition 59.57.1). This is the property `IsDiscreteAction G` of the
field/Galois package, whose full subcategory is `DiscreteGMod G`.

The field/Galois package gives `DiscreteGMod G` an abelian structure only for
`G = Gal(Ω/K)`, by transport from étale sheaves. To keep that instance
untouched, this file works with the type synonym `DiscMod G := DiscreteGMod G`
and equips it, for every topological group, with the abelian structure of a full
subcategory of `G`-modules closed under kernels, cokernels and finite products.

We also construct the coreflection `smooth : Action AddCommGrpCat G ⥤ DiscMod G`
(the submodule of elements with open stabilizer), right adjoint to the inclusion,
and deduce that `DiscMod G` has enough injectives (Serre, *Galois Cohomology*, I.2.2;
NSW, Prop. 1.1.? and II.1).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section Elements

variable {G : Type u} [Group G]

lemma hom_ρ_apply {X Y : Action AddCommGrpCat.{u} G} (f : X ⟶ Y) (g : G) (x : X.V) :
    f.hom.hom ((X.ρ g).asHom.hom x) = (Y.ρ g).asHom.hom (f.hom.hom x) := by
  have := congrArg (fun h => h.hom x) (f.comm g)
  simpa using this

lemma injective_of_mono {X Y : Action AddCommGrpCat.{u} G} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom :=
  (AddCommGrpCat.mono_iff_injective _).1 (inferInstanceAs (Mono ((Action.forget _ G).map f)))

lemma surjective_of_epi {X Y : Action AddCommGrpCat.{u} G} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom.hom :=
  (AddCommGrpCat.epi_iff_surjective _).1 (inferInstanceAs (Epi ((Action.forget _ G).map f)))

lemma mono_of_injective {X Y : Action AddCommGrpCat.{u} G} (f : X ⟶ Y)
    (hf : Function.Injective f.hom.hom) : Mono f :=
  (Action.forget _ G).mono_of_mono_map ((AddCommGrpCat.mono_iff_injective _).2 hf)

end Elements

section Closure

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma stab_eq (M : Action AddCommGrpCat.{u} G) (x : M.V) :
    {g : G | (M.ρ g).asHom.hom x = x} = (stabSubgroup M x : Set G) := rfl

lemma isOpen_stab_of_le {M : Action AddCommGrpCat.{u} G} {x : M.V} {H : Subgroup G}
    (hH : IsOpen (H : Set G)) (h : H ≤ stabSubgroup M x) :
    IsOpen {g : G | (M.ρ g).asHom.hom x = x} :=
  Subgroup.isOpen_mono h hH

variable (G)

omit [IsTopologicalGroup G] in
theorem isDiscreteAction_containsZero : (IsDiscreteAction.{u} G).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := Action AddCommGrpCat.{u} G)
    refine ⟨Z, hZ, fun x => ?_⟩
    have hz : IsZero ((Action.forget AddCommGrpCat.{u} G).obj Z) := Functor.map_isZero _ hZ
    have : Subsingleton ((Action.forget AddCommGrpCat.{u} G).obj Z) :=
      AddCommGrpCat.isZero_iff_subsingleton.1 hz
    convert isOpen_univ
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Subsingleton.elim (α := (Action.forget AddCommGrpCat.{u} G).obj Z) _ _

omit [IsTopologicalGroup G] in
theorem isDiscreteAction_isClosedUnderSubobjects :
    (IsDiscreteAction.{u} G).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY x := by
    have hinj := injective_of_mono f
    convert hY (f.hom.hom x) using 1
    ext g
    simp only [Set.mem_ofPred_eq]
    rw [← hom_ρ_apply]
    exact ⟨fun h => by rw [h], fun h => hinj h⟩

theorem isDiscreteAction_isClosedUnderQuotients :
    (IsDiscreteAction.{u} G).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX y := by
    obtain ⟨x, rfl⟩ := surjective_of_epi f y
    refine isOpen_stab_of_le (M := Y) (H := stabSubgroup X x) (hX x) ?_
    intro g hg
    change (Y.ρ g).asHom.hom (f.hom.hom x) = f.hom.hom x
    rw [← hom_ρ_apply]
    exact congrArg f.hom.hom hg

lemma isDiscreteAction_of_isLimit_pair {F : Discrete WalkingPair ⥤ Action AddCommGrpCat.{u} G}
    {c : Cone F} (hc : IsLimit c) (hF : ∀ j, IsDiscreteAction G (F.obj j)) :
    IsDiscreteAction G c.pt := by
  intro z
  let hc' : IsLimit ((Action.forget AddCommGrpCat.{u} G).mapCone c) := isLimitOfPreserves _ hc
  let H : Subgroup G := stabSubgroup (F.obj ⟨.left⟩) ((c.π.app ⟨.left⟩).hom.hom z) ⊓
    stabSubgroup (F.obj ⟨.right⟩) ((c.π.app ⟨.right⟩).hom.hom z)
  have hH : IsOpen (H : Set G) := by
    rw [Subgroup.coe_inf]
    exact (hF _ _).inter (hF _ _)
  refine isOpen_stab_of_le hH ?_
  intro g hg
  change (c.pt.ρ g).asHom.hom z = z
  refine Concrete.isLimit_ext _ hc' _ _ ?_
  rintro ⟨j⟩
  refine (hom_ρ_apply (c.π.app ⟨j⟩) g z).trans ?_
  cases j
  · exact hg.1
  · exact hg.2

theorem isDiscreteAction_isClosedUnderBinaryProducts :
    (IsDiscreteAction.{u} G).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact isDiscreteAction_of_isLimit_pair G p.isLimit p.prop_diag_obj

theorem isDiscreteAction_isClosedUnderFiniteProducts :
    (IsDiscreteAction.{u} G).IsClosedUnderFiniteProducts :=
  haveI := isDiscreteAction_containsZero G
  haveI := isDiscreteAction_isClosedUnderSubobjects G
  haveI := isDiscreteAction_isClosedUnderBinaryProducts G
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- Discrete `G`-modules, as a type synonym of `DiscreteGMod G` carrying the abelian
structure of a full subcategory of `G`-modules (for every topological group `G`). -/
def DiscMod : Type (u + 1) := DiscreteGMod.{u} G

instance : Category.{u} (DiscMod G) := inferInstanceAs (Category (DiscreteGMod G))

/-- The abelian structure of `DiscMod G` (closure properties are used locally only, so
that no abelian instance is added to `DiscreteGMod G` itself). -/
instance : Abelian (DiscMod G) :=
  haveI := isDiscreteAction_containsZero G
  haveI := isDiscreteAction_isClosedUnderSubobjects G
  haveI := isDiscreteAction_isClosedUnderQuotients G
  haveI := isDiscreteAction_isClosedUnderFiniteProducts G
  inferInstanceAs (Abelian (IsDiscreteAction.{u} G).FullSubcategory)

/-- The inclusion of discrete modules into all `G`-modules. -/
def DiscMod.ι : DiscMod G ⥤ Action AddCommGrpCat.{u} G := (IsDiscreteAction.{u} G).ι

instance : (DiscMod.ι G).Full := inferInstanceAs (IsDiscreteAction.{u} G).ι.Full
instance : (DiscMod.ι G).Faithful := inferInstanceAs (IsDiscreteAction.{u} G).ι.Faithful
instance : (DiscMod.ι G).Additive := ⟨fun {_ _ _ _} => rfl⟩

instance : (DiscMod.ι G).PreservesMonomorphisms :=
  haveI := isDiscreteAction_containsZero G
  haveI := isDiscreteAction_isClosedUnderSubobjects G
  (IsDiscreteAction.{u} G).preservesMonomorphisms_ι_of_isNormalEpiCategory

variable {G}

/-- The underlying `G`-module of a discrete module. -/
abbrev DiscMod.obj (M : DiscMod G) : Action AddCommGrpCat.{u} G :=
  ObjectProperty.FullSubcategory.obj (P := IsDiscreteAction.{u} G) M

omit [IsTopologicalGroup G] in
lemma DiscMod.isOpen_stab (M : DiscMod G) (x : M.obj.V) :
    IsOpen {g : G | (M.obj.ρ g).asHom.hom x = x} :=
  ObjectProperty.FullSubcategory.property (P := IsDiscreteAction.{u} G) M x

/-- A discrete module from a `G`-module with open stabilizers. -/
abbrev DiscMod.mk (M : Action AddCommGrpCat.{u} G) (hM : IsDiscreteAction G M) : DiscMod G :=
  (⟨M, hM⟩ : (IsDiscreteAction.{u} G).FullSubcategory)

/-- A morphism of discrete modules from a morphism of `G`-modules. -/
abbrev DiscMod.homMk {M N : DiscMod G} (f : M.obj ⟶ N.obj) : M ⟶ N :=
  ObjectProperty.homMk (P := IsDiscreteAction.{u} G) f

omit [IsTopologicalGroup G] in
@[ext]
lemma DiscMod.hom_ext {M N : DiscMod G} {f g : M ⟶ N}
    (h : ∀ x, f.hom.hom.hom x = g.hom.hom.hom x) : f = g := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext x
  exact h x

@[simp]
lemma DiscMod.add_apply {M N : DiscMod G} (f g : M ⟶ N) (x : M.obj.V) :
    (f + g).hom.hom.hom x =
      f.hom.hom.hom x + g.hom.hom.hom x := rfl

end Closure

section Smooth

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The elements with open stabilizer of a `G`-module. -/
def smoothSubgroup (M : Action AddCommGrpCat.{u} G) : AddSubgroup M.V where
  carrier := {x | IsOpen {g : G | (M.ρ g).asHom.hom x = x}}
  zero_mem' := by
    change IsOpen _
    convert isOpen_univ
    ext g
    simp
  add_mem' {a b} ha hb := by
    change IsOpen _
    refine isOpen_stab_of_le (H := stabSubgroup M a ⊓ stabSubgroup M b)
      (by rw [Subgroup.coe_inf]; exact IsOpen.inter ha hb) ?_
    intro g hg
    change (M.ρ g).asHom.hom (a + b) = a + b
    rw [map_add, show (M.ρ g).asHom.hom a = a from hg.1, show (M.ρ g).asHom.hom b = b from hg.2]
  neg_mem' {a} ha := by
    have ha' : IsOpen {g : G | (M.ρ g).asHom.hom a = a} := ha
    have he : {g : G | (M.ρ g).asHom.hom (-a) = -a} = {g : G | (M.ρ g).asHom.hom a = a} := by
      ext g
      simp only [Set.mem_ofPred_eq, map_neg, neg_inj]
    change IsOpen {g : G | (M.ρ g).asHom.hom (-a) = -a}
    rw [he]
    exact ha'

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma rho_inv_apply_eq_iff (M : Action AddCommGrpCat.{u} G) (g : G) (x y : M.V) :
    (M.ρ g⁻¹).asHom.hom y = x ↔ y = (M.ρ g).asHom.hom x := by
  constructor
  · intro h
    rw [← h, ← rho_mul_apply, mul_inv_cancel, rho_one_apply]
  · intro h
    rw [h, ← rho_mul_apply, inv_mul_cancel, rho_one_apply]

lemma smul_mem_smoothSubgroup (M : Action AddCommGrpCat.{u} G) (g : G) {x : M.V}
    (hx : x ∈ smoothSubgroup M) : (M.ρ g).asHom.hom x ∈ smoothSubgroup M := by
  have hx' : IsOpen {k : G | (M.ρ k).asHom.hom x = x} := hx
  have hc : Continuous fun h : G => g⁻¹ * h * g := by fun_prop
  have he : {h : G | (M.ρ h).asHom.hom ((M.ρ g).asHom.hom x) = (M.ρ g).asHom.hom x} =
      (fun h : G => g⁻¹ * h * g) ⁻¹' {k : G | (M.ρ k).asHom.hom x = x} := by
    ext h
    change _ ↔ (M.ρ (g⁻¹ * h * g)).asHom.hom x = x
    rw [rho_mul_apply, rho_mul_apply, rho_inv_apply_eq_iff]
    exact Iff.rfl
  change IsOpen {h : G | (M.ρ h).asHom.hom ((M.ρ g).asHom.hom x) = (M.ρ g).asHom.hom x}
  rw [he]
  exact hx'.preimage hc

/-- A `G`-stable additive subgroup of a `G`-module, as a `G`-module. -/
def subAction (M : Action AddCommGrpCat.{u} G) (S : AddSubgroup M.V)
    (hS : ∀ (g : G) (x : M.V), x ∈ S → (M.ρ g).asHom.hom x ∈ S) : Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of S
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom
        (((M.ρ g).asHom.hom.comp S.subtype).codRestrict S (fun x => hS g x.1 x.2)))
      map_one' := by
        ext x
        exact rho_one_apply M x.1
      map_mul' := fun a b => by
        ext x
        exact rho_mul_apply M a b x.1 }

/-- The inclusion of a `G`-stable subgroup. -/
def subActionι (M : Action AddCommGrpCat.{u} G) (S : AddSubgroup M.V) (hS) :
    subAction M S hS ⟶ M where
  hom := AddCommGrpCat.ofHom S.subtype
  comm g := by
    ext x
    rfl

/-- Corestriction of a morphism with image in a `G`-stable subgroup. -/
def subActionLift {N M : Action AddCommGrpCat.{u} G} (f : N ⟶ M) (S : AddSubgroup M.V) (hS)
    (hf : ∀ x, f.hom.hom x ∈ S) : N ⟶ subAction M S hS where
  hom := AddCommGrpCat.ofHom (f.hom.hom.codRestrict S hf)
  comm g := by
    ext x
    exact Subtype.ext (hom_ρ_apply f g x)

/-- The smooth part `M^sm` of a `G`-module: elements with open stabilizer. -/
def smoothAction (M : Action AddCommGrpCat.{u} G) : Action AddCommGrpCat.{u} G :=
  subAction M (smoothSubgroup M) (fun g _ hx => smul_mem_smoothSubgroup M g hx)

lemma smoothAction_isDiscrete (M : Action AddCommGrpCat.{u} G) :
    IsDiscreteAction G (smoothAction M) := by
  intro x
  have h2 : IsOpen {g : G | (M.ρ g).asHom.hom x.1 = x.1} := x.2
  convert h2 using 1
  ext g
  exact Subtype.ext_iff

/-- The inclusion of the smooth part. -/
def smoothι (M : Action AddCommGrpCat.{u} G) : smoothAction M ⟶ M := subActionι _ _ _

/-- A morphism into `M` from a module whose image is smooth factors through `M^sm`. -/
def smoothLift {N M : Action AddCommGrpCat.{u} G} (f : N ⟶ M)
    (hf : ∀ x, f.hom.hom x ∈ smoothSubgroup M) : N ⟶ smoothAction M :=
  subActionLift f _ _ hf

lemma smoothSubgroup_map {M N : Action AddCommGrpCat.{u} G} (f : M ⟶ N) {x : M.V}
    (hx : x ∈ smoothSubgroup M) : f.hom.hom x ∈ smoothSubgroup N := by
  refine isOpen_stab_of_le (H := stabSubgroup M x) hx ?_
  intro g hg
  change (N.ρ g).asHom.hom (f.hom.hom x) = f.hom.hom x
  rw [← hom_ρ_apply]
  exact congrArg f.hom.hom hg

variable (G) in
/-- The smooth-part functor `Action AddCommGrpCat G ⥤ DiscMod G`. -/
def smooth : Action AddCommGrpCat.{u} G ⥤ DiscMod G where
  obj M := DiscMod.mk (smoothAction M) (smoothAction_isDiscrete M)
  map {M N} f := DiscMod.homMk (smoothLift (smoothι M ≫ f) (fun x => smoothSubgroup_map f x.2))
  map_id M := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

variable (G) in
/-- The inclusion of discrete modules is left adjoint to the smooth part
(the smooth part is the largest discrete submodule). -/
def smoothAdjunction : DiscMod.ι G ⊣ smooth G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N M =>
        { toFun := fun f => DiscMod.homMk (smoothLift f (fun x =>
            smoothSubgroup_map f (N.isOpen_stab x)))
          invFun := fun f => f.hom ≫ smoothι M
          left_inv := fun f => by
            apply Action.Hom.ext
            ext x
            rfl
          right_inv := fun f => by
            ext x
            rfl }
      homEquiv_naturality_left_symm := fun f g => by
        apply Action.Hom.ext
        ext x
        rfl
      homEquiv_naturality_right := fun f g => by
        ext x
        rfl }

end Smooth

section EnoughInjectives

variable (G : Type u) [Group G]

scoped instance : (Action.forget AddCommGrpCat.{u} G).PreservesMonomorphisms where
  preserves f _ := (AddCommGrpCat.mono_iff_injective _).2 (injective_of_mono f)

scoped instance evaluation_singleObj_reflectsMonomorphisms :
    ((evaluation (SingleObj G) AddCommGrpCat.{u}).obj (SingleObj.star G)).ReflectsMonomorphisms where
  reflects {F F'} f hf := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    exact hf

scoped instance evaluation_singleObj_preservesMonomorphisms :
    ((evaluation (SingleObj G) AddCommGrpCat.{u}).obj (SingleObj.star G)).PreservesMonomorphisms where
  preserves {F F'} f hf := by
    rw [NatTrans.mono_iff_mono_app] at hf
    exact hf _

scoped instance enoughInjectives_singleObj : EnoughInjectives (SingleObj G ⥤ AddCommGrpCat.{u}) :=
  EnoughInjectives.of_adjunction (evaluationAdjunctionLeft AddCommGrpCat.{u} (SingleObj.star G))

scoped instance enoughInjectives_action : EnoughInjectives (Action AddCommGrpCat.{u} G) :=
  EnoughInjectives.of_equivalence (Action.functorCategoryEquivalence AddCommGrpCat.{u} G).functor

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Discrete `G`-modules have enough injectives: the smooth part of an injective
`G`-module is injective (Serre, *Galois Cohomology*, I.2.2). -/
instance enoughInjectives_discMod : EnoughInjectives (DiscMod G) :=
  EnoughInjectives.of_adjunction (smoothAdjunction G)

end EnoughInjectives

end ZInQ.Contrib.HochschildSerre
