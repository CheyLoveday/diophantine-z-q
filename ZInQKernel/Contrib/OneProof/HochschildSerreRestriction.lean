module

public import ZInQKernel.Contrib.OneProof.HochschildSerreInvariants
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Restriction of discrete modules and its exactness

For a continuous homomorphism `φ : G' →* G` of topological groups, a discrete
`G`-module is a discrete `G'`-module through `φ` (Serre, *Galois Cohomology*, I.2.5;
Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I.5). This gives

* `comapFunctor φ hφ : DiscMod G ⥤ DiscMod G'`, and in particular the restriction
  `resFunctor H : DiscMod G ⥤ DiscMod H` to a subgroup `H` (with the subspace topology);
* the underlying-group functor `forgetDisc G : DiscMod G ⥤ AddCommGrpCat`, which is
  faithful and exact;
* exactness of `comapFunctor φ hφ` (hence of restriction): it commutes with the
  underlying-group functors, and those are faithful and exact.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section Forget

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The underlying abelian group of a discrete module. -/
abbrev forgetDisc : DiscMod G ⥤ AddCommGrpCat.{u} := DiscMod.ι G ⋙ Action.forget _ G

instance : (forgetDisc G).Faithful := inferInstanceAs (DiscMod.ι G ⋙ Action.forget _ G).Faithful

instance : (forgetDisc G).Additive := inferInstanceAs (DiscMod.ι G ⋙ Action.forget _ G).Additive

instance discModι_preservesHomology : (DiscMod.ι G).PreservesHomology :=
  have := (smoothAdjunction G).leftAdjoint_preservesColimits
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

instance : PreservesFiniteLimits (DiscMod.ι G) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance : PreservesFiniteColimits (DiscMod.ι G) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

instance forgetDisc_preservesHomology : (forgetDisc G).PreservesHomology :=
  ((Functor.exact_tfae (forgetDisc G)).out 4 3).mp
    (⟨inferInstance, inferInstance⟩ :
      PreservesFiniteLimits (forgetDisc G) ∧ PreservesFiniteColimits (forgetDisc G))

end Forget

section Comap

variable {G G' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
lemma comap_isDiscrete (φ : G' →* G) (hφ : Continuous φ) (M : DiscMod G) :
    IsDiscreteAction G' ((Action.res AddCommGrpCat.{u} φ).obj M.obj) := by
  intro x
  exact (M.isOpen_stab x).preimage hφ

/-- A discrete `G`-module regarded as a discrete `G'`-module through a continuous
homomorphism `φ : G' →* G`. -/
def comapFunctor (φ : G' →* G) (hφ : Continuous φ) : DiscMod G ⥤ DiscMod G' where
  obj M := DiscMod.mk _ (comap_isDiscrete φ hφ M)
  map f := DiscMod.homMk ((Action.res AddCommGrpCat.{u} φ).map f.hom)
  map_id M := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

instance comapFunctor_additive (φ : G' →* G) (hφ : Continuous φ) : (comapFunctor φ hφ).Additive :=
  ⟨fun {_ _ _ _} => by ext x; rfl⟩

/-- Pulling back does not change the underlying abelian group. -/
def comapForgetIso (φ : G' →* G) (hφ : Continuous φ) :
    comapFunctor φ hφ ⋙ forgetDisc G' ≅ forgetDisc G :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

lemma comapFunctor_map_exact (φ : G' →* G) (hφ : Continuous φ) (S : ShortComplex (DiscMod G))
    (hS : S.Exact) : (S.map (comapFunctor φ hφ)).Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forgetDisc G')]
  exact hS.map (forgetDisc G)

/-- **Pulling back discrete modules is exact.** -/
instance comapFunctor_preservesHomology (φ : G' →* G) (hφ : Continuous φ) :
    (comapFunctor φ hφ).PreservesHomology :=
  ((Functor.exact_tfae (comapFunctor φ hφ)).out 2 3).mp (comapFunctor_map_exact φ hφ)

instance (φ : G' →* G) (hφ : Continuous φ) : PreservesFiniteLimits (comapFunctor φ hφ) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance (φ : G' →* G) (hφ : Continuous φ) : PreservesFiniteColimits (comapFunctor φ hφ) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end Comap

section Restriction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Restriction `DiscMod G ⥤ DiscMod H` to a subgroup `H` with the subspace topology
(Serre, *Galois Cohomology*, I.2.5; NSW I.5). -/
def resFunctor (H : Subgroup G) : DiscMod G ⥤ DiscMod H :=
  comapFunctor H.subtype continuous_subtype_val

instance (H : Subgroup G) : (resFunctor H).Additive :=
  comapFunctor_additive H.subtype continuous_subtype_val

instance resFunctor_preservesHomology (H : Subgroup G) : (resFunctor H).PreservesHomology :=
  comapFunctor_preservesHomology H.subtype continuous_subtype_val

/-- **Restriction is exact** (left exact). -/
instance resFunctor_preservesFiniteLimits (H : Subgroup G) :
    PreservesFiniteLimits (resFunctor H) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- **Restriction is exact** (right exact). -/
instance resFunctor_preservesFiniteColimits (H : Subgroup G) :
    PreservesFiniteColimits (resFunctor H) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end Restriction

end ZInQ.Contrib.HochschildSerre
