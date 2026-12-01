module

public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisCohomology
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Algebra.Category.Grp.EpiMono

/-! # Discrete modules over a topological group and inflation

Let `H` be a topological group (for instance `G_{K,S} = Gal(K_S/K)`). A discrete
`H`-module is an `H`-module in which the stabilizer of every element is open
(Stacks, Definition 59.57.1, tag 0A2H).

* The discrete `H`-modules are closed, inside all `H`-modules, under the zero object,
  kernels, cokernels and finite products; hence they form an abelian category
  `DiscreteModCat H`. This category is a type synonym of `DiscreteGMod H`, so that its
  abelian structure (the full-subcategory one) never competes with the abelian
  structure that `DiscreteGMod (Ω ≃ₐ[K] Ω)` carries by transport from étale sheaves.
* `H^q(H, M)` is `Ext^q(ℤ, M)` in `DiscreteModCat H`, the `q`-th right derived functor
  of `M ↦ M^H` (Stacks, Definition 59.57.2); in degree `0`,
  `Hom(ℤ, M) = M^H` (`homTrivialEquivInvariantsS`).
* For a continuous homomorphism `π : Gal(Ω/K) →* H`, restriction of the action along
  `π` is an exact functor `inflation π hπ` into discrete `Gal(Ω/K)`-modules. It induces
  the inflation maps `H^q(H, M) → H^q(Gal(Ω/K), M)` on Ext groups (`inflationExt`),
  natural in `M`, and bijective in degree `0` when `π` is surjective.

**Ext universes.** For `H : Type u`, the category `DiscreteModCat H` lives in
`Type (u+1)` with morphisms in `Type u`; its Ext groups are taken in universe `u+1`
(`HasExt.standard`). The Ext groups of discrete `Gal(Ω/K)`-modules are those of the
field package, in universe `u` (Grothendieck abelian category). The map on Ext along an
exact functor allows different universes on source and target, so `inflationExt` goes
directly from `Ext.{u+1}` to `Ext.{u}`; no change of universe is needed.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits ZeroObject Abelian ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.EtaleGaloisComparison

section Closure

variable (H : Type u) [Group H] [TopologicalSpace H]

omit [TopologicalSpace H] in
variable {H} in
/-- A morphism of `H`-modules commutes with the action, elementwise. -/
lemma hom_rho_apply {M N : Action AddCommGrpCat.{u} H} (f : M ⟶ N) (g : H) (x : M.V) :
    f.hom.hom ((M.ρ g).asHom.hom x) = (N.ρ g).asHom.hom (f.hom.hom x) :=
  congrArg (fun h => h.hom x) (f.comm g)

/-- Discreteness is invariant under isomorphism of `H`-modules. -/
theorem isDiscreteAction_isClosedUnderIsomorphisms :
    (IsDiscreteAction H).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    intro y
    have key : ∀ z : Y.V, e.hom.hom.hom (e.inv.hom.hom z) = z := fun z =>
      congrArg (fun φ : Y ⟶ Y => φ.hom.hom z) e.inv_hom_id
    have hset : {g : H | (Y.ρ g).asHom.hom y = y} =
        {g : H | (X.ρ g).asHom.hom (e.inv.hom.hom y) = e.inv.hom.hom y} := by
      ext g
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        rw [← hom_rho_apply, h]
      · intro h
        rw [← key ((Y.ρ g).asHom.hom y), hom_rho_apply, h, key]
    rw [hset]
    exact hX _

/-- A finite limit of discrete `H`-modules is discrete: the stabilizer of an element
of the limit is the intersection of the stabilizers of its finitely many components. -/
theorem isDiscreteAction_of_isLimit {J : Type} [SmallCategory J] [Finite J]
    {F : J ⥤ Action AddCommGrpCat.{u} H} {c : Cone F} (hc : IsLimit c)
    (hF : ∀ j, IsDiscreteAction H (F.obj j)) : IsDiscreteAction H c.pt := by
  intro x
  have hset : {g : H | (c.pt.ρ g).asHom.hom x = x} =
      ⋂ j, {g : H | ((F.obj j).ρ g).asHom.hom ((c.π.app j).hom.hom x) =
        (c.π.app j).hom.hom x} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h j
      rw [← hom_rho_apply]
      exact congrArg _ h
    · intro h
      have hc' := isLimitOfPreserves (Action.forget AddCommGrpCat.{u} H) hc
      exact Concrete.isLimit_ext _ hc' _ _ (fun j => (hom_rho_apply _ _ _).trans (h j))
  rw [hset]
  exact isOpen_iInter_of_finite (fun j => hF j _)

/-- Discrete `H`-modules are closed under finite limits of any given finite shape. -/
theorem isDiscreteAction_isClosedUnderLimitsOfShape (J : Type) [SmallCategory J] [Finite J] :
    (IsDiscreteAction H).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact isDiscreteAction_of_isLimit H p.isLimit p.prop_diag_obj

/-- The zero `H`-module is discrete. -/
theorem isDiscreteAction_containsZero : (IsDiscreteAction H).ContainsZero :=
  ⟨⟨0, isZero_zero _, isDiscreteAction_of_isLimit H (isZero_zero _).isTerminal
    (fun j => j.as.elim)⟩⟩

/-- Discrete `H`-modules are closed under kernels. -/
theorem isDiscreteAction_isClosedUnderKernels : (IsDiscreteAction H).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    exact isDiscreteAction_of_isLimit H hk (by rintro (_ | _); exacts [hf.1, hf.2])

/-- Discrete `H`-modules are closed under finite products. -/
theorem isDiscreteAction_isClosedUnderFiniteProducts :
    (IsDiscreteAction H).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := isDiscreteAction_isClosedUnderLimitsOfShape H (Discrete J)

/-- Discrete `H`-modules are closed under cokernels: the cokernel map is surjective, and
the stabilizer of an image contains the stabilizer of a preimage. -/
theorem isDiscreteAction_isClosedUnderCokernels [IsTopologicalGroup H] :
    (IsDiscreteAction H).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    have hepi : Epi k.π := Cofork.IsColimit.epi hk
    have hepi' : Epi ((Action.forget AddCommGrpCat.{u} H).map k.π) :=
      Functor.map_epi _ _
    have hsurj : Function.Surjective k.π.hom.hom :=
      (AddCommGrpCat.epi_iff_surjective _).1 hepi'
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    change IsOpen ((stabSubgroup k.pt (k.π.hom.hom x) : Subgroup H) : Set H)
    refine Subgroup.isOpen_mono (H₁ := stabSubgroup _ x) ?_ (hf.2 x)
    intro g hg
    change (k.pt.ρ g).asHom.hom (k.π.hom.hom x) = k.π.hom.hom x
    rw [← hom_rho_apply]
    exact congrArg _ hg

end Closure

/-- The category `Mod_H` of discrete `H`-modules (Stacks, Definition 59.57.1), as a type
synonym of `DiscreteGMod H` carrying the abelian structure of a full subcategory. -/
def DiscreteModCat (H : Type u) [Group H] [TopologicalSpace H] : Type (u + 1) :=
  DiscreteGMod H

namespace DiscreteModCat

variable (H : Type u) [Group H] [TopologicalSpace H]

/-- The category structure of `DiscreteModCat H` (that of the full subcategory). -/
instance instCategory : Category.{u} (DiscreteModCat H) :=
  inferInstanceAs (Category (DiscreteGMod H))

/-- `DiscreteModCat H` is abelian: discrete modules contain zero and are closed under
kernels, cokernels and finite products inside the abelian category of `H`-modules. -/
instance instAbelian [IsTopologicalGroup H] : Abelian (DiscreteModCat H) :=
  letI := isDiscreteAction_containsZero H
  letI := isDiscreteAction_isClosedUnderKernels H
  letI := isDiscreteAction_isClosedUnderCokernels H
  letI := isDiscreteAction_isClosedUnderFiniteProducts H
  inferInstanceAs (Abelian (DiscreteGMod H))

/-- Ext groups in `DiscreteModCat H`, in universe `u+1`. -/
instance instHasExt [IsTopologicalGroup H] : HasExt.{u + 1} (DiscreteModCat H) :=
  HasExt.standard _

/-- The inclusion of discrete `H`-modules into all `H`-modules. -/
def ι : DiscreteModCat H ⥤ Action AddCommGrpCat.{u} H :=
  ObjectProperty.ι _

end DiscreteModCat

section Trivial

variable (H : Type u) [Group H] [TopologicalSpace H]

/-- The trivial discrete `H`-module `ℤ` (as `ULift ℤ`). -/
def trivialZS : DiscreteModCat H :=
  trivialZ H

variable {H} [IsTopologicalGroup H]

/-- `Hom_{Mod_H}(ℤ, M) = M^H`. -/
def homTrivialEquivInvariantsS (M : DiscreteModCat H) :
    (trivialZS H ⟶ M) ≃+ invariants (ObjectProperty.FullSubcategory.obj M) ⊤ :=
  homTrivialEquivInvariants M

end Trivial

section Inflation

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable K Ω]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (Ω ≃ₐ[K] Ω) →* H) (hπ : Continuous π)

/-- Inflation: a discrete `H`-module, viewed as a `Gal(Ω/K)`-module through `π`. It is
discrete because `π` is continuous. -/
def inflation : DiscreteModCat H ⥤ DiscreteGMod (Ω ≃ₐ[K] Ω) :=
  ObjectProperty.lift _ (DiscreteModCat.ι H ⋙ Action.res AddCommGrpCat.{u} π)
    (fun M x => (ObjectProperty.FullSubcategory.property M x).preimage hπ)

/-- Inflation followed by the forgetful functors is the forgetful functor. -/
def inflationForgetIso :
    DiscreteModCat.ι H ⋙ Action.forget AddCommGrpCat.{u} H ≅
      inflation π hπ ⋙ (IsDiscreteAction (Ω ≃ₐ[K] Ω)).ι ⋙
        Action.forget AddCommGrpCat.{u} (Ω ≃ₐ[K] Ω) :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Inflation is additive. -/
instance inflation_additive : (inflation π hπ).Additive where
  map_add := rfl

/-- Inflation is left exact. -/
instance inflation_preservesFiniteLimits : PreservesFiniteLimits (inflation π hπ) := by
  have hK := isDiscreteAction_isClosedUnderKernels H
  have : ∀ {X Y : DiscreteModCat H} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (inflation π hπ) := by
    intro X Y f
    have h1 : PreservesLimit (parallelPair f 0) (DiscreteModCat.ι H) :=
      (IsDiscreteAction H).preservesKernels_ι f
    have h2 : PreservesLimit (parallelPair f 0) (inflation π hπ ⋙
        (IsDiscreteAction (Ω ≃ₐ[K] Ω)).ι ⋙ Action.forget AddCommGrpCat.{u} (Ω ≃ₐ[K] Ω)) :=
      preservesLimit_of_natIso _ (inflationForgetIso π hπ)
    exact preservesLimit_of_reflects_of_preserves (inflation π hπ)
      ((IsDiscreteAction (Ω ≃ₐ[K] Ω)).ι ⋙ Action.forget AddCommGrpCat.{u} (Ω ≃ₐ[K] Ω))
  exact Functor.preservesFiniteLimits_of_preservesKernels _

/-- Inflation is right exact. -/
instance inflation_preservesFiniteColimits : PreservesFiniteColimits (inflation π hπ) := by
  have hK := isDiscreteAction_isClosedUnderCokernels H
  have : ∀ {X Y : DiscreteModCat H} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (inflation π hπ) := by
    intro X Y f
    have h1 : PreservesColimit (parallelPair f 0) (DiscreteModCat.ι H) :=
      (IsDiscreteAction H).preservesCokernels_ι f
    have h2 : PreservesColimit (parallelPair f 0) (inflation π hπ ⋙
        (IsDiscreteAction (Ω ≃ₐ[K] Ω)).ι ⋙ Action.forget AddCommGrpCat.{u} (Ω ≃ₐ[K] Ω)) :=
      preservesColimit_of_natIso _ (inflationForgetIso π hπ)
    exact preservesColimit_of_reflects_of_preserves (inflation π hπ)
      ((IsDiscreteAction (Ω ≃ₐ[K] Ω)).ι ⋙ Action.forget AddCommGrpCat.{u} (Ω ≃ₐ[K] Ω))
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- The inflation of the trivial module `ℤ` is the trivial module `ℤ`. -/
def inflationTrivialIso : (inflation π hπ).obj (trivialZS H) ≅ trivialZ (Ω ≃ₐ[K] Ω) :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl))

/-- The inflation map `H^q(H, M) → H^q(Gal(Ω/K), M)` on Ext groups: the map on Ext
along the exact functor `inflation π hπ` (from `Ext.{u+1}` to `Ext.{u}` directly),
followed by the identification of the inflated `ℤ` with `ℤ`. -/
def inflationExt (M : DiscreteModCat H) (q : ℕ) :
    Ext.{u + 1} (trivialZS H) M q →+
      Ext.{u} (trivialZ (Ω ≃ₐ[K] Ω)) ((inflation π hπ).obj M) q :=
  (extIsoLeft (inflationTrivialIso π hπ) q).toAddMonoidHom.comp
    ((inflation π hπ).mapExtAddHom (trivialZS H) M q)

lemma inflationExt_apply (M : DiscreteModCat H) (q : ℕ) (e : Ext.{u + 1} (trivialZS H) M q) :
    inflationExt π hπ M q e =
      (Ext.mk₀ (inflationTrivialIso π hπ).inv).comp (e.mapExactFunctor (inflation π hπ))
        (zero_add q) :=
  rfl

/-- Naturality of inflation in the module. -/
theorem inflationExt_comp_mk₀ {M N : DiscreteModCat H} (f : M ⟶ N) {q : ℕ}
    (e : Ext.{u + 1} (trivialZS H) M q) :
    inflationExt π hπ N q (e.comp (Ext.mk₀ f) (add_zero q)) =
      (inflationExt π hπ M q e).comp (Ext.mk₀ ((inflation π hπ).map f)) (add_zero q) := by
  rw [inflationExt_apply, inflationExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

lemma inflationExt_mk₀ (M : DiscreteModCat H) (f : trivialZS H ⟶ M) :
    inflationExt π hπ M 0 (Ext.mk₀ f) =
      Ext.mk₀ ((inflationTrivialIso π hπ).inv ≫ (inflation π hπ).map f) := by
  rw [inflationExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- In degree `0`, inflation is bijective when `π` is surjective: both sides are the
invariants `M^H = M^{Gal(Ω/K)}`. -/
theorem inflationExt_zero_bijective (hsurj : Function.Surjective π) (M : DiscreteModCat H) :
    Function.Bijective (inflationExt π hπ M 0) := by
  constructor
  · intro x y hxy
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [inflationExt_mk₀, inflationExt_mk₀] at hxy
    have h2 : (inflation π hπ).map f = (inflation π hπ).map g :=
      (cancel_epi _).1 ((Ext.mk₀_bijective _ _).1 hxy)
    congr 1
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    exact congrArg (fun φ => φ.hom.hom) h2
  · intro z
    obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    let m := homTrivialEquivInvariants _ h
    have hm : (m.1 : (ObjectProperty.FullSubcategory.obj M).V) ∈
        invariants (ObjectProperty.FullSubcategory.obj M) ⊤ := by
      intro σ _
      obtain ⟨τ, rfl⟩ := hsurj σ
      exact m.2 τ (Subgroup.mem_top τ)
    refine ⟨Ext.mk₀ ((homTrivialEquivInvariantsS M).symm ⟨m.1, hm⟩), ?_⟩
    rw [inflationExt_mk₀]
    congr 1
    apply (homTrivialEquivInvariants _).injective
    apply Subtype.ext
    exact one_zsmul (m.1 : (ObjectProperty.FullSubcategory.obj M).V)

end Inflation

end ZInQ.Contrib.EtaleGaloisComparison
