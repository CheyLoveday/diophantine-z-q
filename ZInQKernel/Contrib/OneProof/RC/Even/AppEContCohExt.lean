import ZInQKernel.Contrib.OneProof.HochschildSerreExtInjRes
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.CocycleComparison
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero

/-!
# Milne's `Ext^r_G(ℤ, N) = H^r(G, N)` for discrete modules (cited leaf)

Lane (c), task D1. This file compares the `ℤ`-linear `Ext` on the category `DiscMod G` of discrete
`G`-modules (C2's `CategoryTheory.Abelian.Ext (trivialZDisc G) N r`) with Mathlib's
continuous-cochain cohomology `continuousCohomology r`, through the functor `discModToTopRep G`
that gives a discrete module the discrete topology.

## Labels

* **PRINTED** — `MilneADTExtContCoh`: Milne, *Arithmetic Duality Theorems*, 2nd ed., I §0, p. 4:
  "Ext^r_G(M, −) is the r-th right derived functor of N ↦ Hom_G(M, N) … In particular,
  Ext^r_G(ℤ, N) = H^r(G, N)", with `H^r(G, N)` defined by continuous cochains (p. 2), for `G`
  profinite and `N` a discrete `G`-module. Edition flag as for row F4 (second edition; whether it
  counts as printed is the owner's call).
* **ELEMENTARY STEP** — `MilneADTExtContCohNat`: the same identification, natural in `N`. Milne
  does not print the naturality; it holds because both sides are universal δ-functors on discrete
  `G`-modules (effaceable in positive degrees and equal to `N^G` in degree zero).
* **PROVED** — the functor `discModToTopRep` and its smoothness `discModToTopRep_isSmoothDiscrete`;
  `milneADTExtContCoh_of_nat` (the natural version gives the leaf); and the degree-zero case
  `milneADTExtContCoh_zero`, where both sides are the invariants `N^G` for every topological group
  (so degree zero is not an assumption).

## Reading

`H^r(G, N)` is read as Mathlib's `continuousCohomology r` of `N` with the discrete topology:
homogeneous continuous cochains, curried as `C(G, C(G, …, N))`, and their `G`-invariants. For a
profinite `G` and a discrete `N` these compute Milne's inhomogeneous continuous cochains of p. 2.
`TauCeti.ContCohomology.cocycleEquiv1` and `cocycleEquiv2` (for `TauCeti.ofDiscreteModule`, which
is the object map of `discModToTopRep`) give the explicit comparison in degrees one and two.

`Ext` is the derived-category `Ext` of the abelian category `DiscMod G`. By C2's
`discModExtAddEquivHomologyHom` it is the cohomology of `Hom_G(ℤ, L^•)` for an injective
resolution `L^•`, which is Milne's definition on p. 4.
-/

noncomputable section

universe w u

open CategoryTheory Abelian ZInQ.Contrib.HochschildSerre

namespace ZInQ.Manuscript.RC.Even.AppE

/-! ### Discrete `G`-modules as topological representations -/

section Functor

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The carrier of a discrete `G`-module `N`, as a type of its own. It gets the discrete topology,
which leaves the underlying additive group `N.obj.V` untouched. -/
def DiscModCarrier (N : DiscMod G) : Type u := N.obj.V

/-- The additive group of `DiscModCarrier G N` is that of `N`. -/
local instance instAddCommGroupDiscModCarrier (N : DiscMod G) :
    AddCommGroup (DiscModCarrier G N) :=
  inferInstanceAs (AddCommGroup N.obj.V)

/-- `DiscModCarrier G N` carries the discrete topology. -/
local instance instTopologicalSpaceDiscModCarrier (N : DiscMod G) :
    TopologicalSpace (DiscModCarrier G N) := ⊥

/-- The topology of `DiscModCarrier G N` is discrete. -/
local instance instDiscreteTopologyDiscModCarrier (N : DiscMod G) :
    DiscreteTopology (DiscModCarrier G N) := ⟨rfl⟩

/-- The `G`-action on `DiscModCarrier G N` is the action of `N`. -/
local instance instDistribMulActionDiscModCarrier (N : DiscMod G) :
    DistribMulAction G (DiscModCarrier G N) where
  smul g x := (N.obj.ρ g).asHom.hom x
  one_smul x := by
    change (N.obj.ρ 1).asHom.hom x = x
    simp
    rfl
  mul_smul g h x := by
    change (N.obj.ρ (g * h)).asHom.hom x = (N.obj.ρ g).asHom.hom ((N.obj.ρ h).asHom.hom x)
    simp
    rfl
  smul_zero g := map_zero (N.obj.ρ g).asHom.hom
  smul_add g x y := map_add (N.obj.ρ g).asHom.hom x y

variable {G} in
/-- The underlying `ℤ`-linear map of a morphism of discrete `G`-modules. -/
def discModCarrierMap {N N' : DiscMod G} (f : N ⟶ N') :
    DiscModCarrier G N →ₗ[ℤ] DiscModCarrier G N' :=
  f.hom.hom.hom.toIntLinearMap

variable {G} in
/-- The underlying map of a morphism of discrete `G`-modules is `G`-equivariant. -/
theorem discModCarrierMap_smul {N N' : DiscMod G} (f : N ⟶ N') (g : G)
    (x : DiscModCarrier G N) :
    discModCarrierMap f (g • x) = g • discModCarrierMap f x :=
  congrArg (fun φ => φ.hom x) (f.hom.comm g)

/-- **Discrete `G`-modules as topological representations** (PROVED): a discrete `G`-module goes
to its underlying group with the discrete topology and the given action
(`TauCeti.ofDiscreteModule`), and a morphism to its underlying map. -/
def discModToTopRep : DiscMod G ⥤ TopRep ℤ G where
  obj N := TauCeti.ofDiscreteModule ℤ G (DiscModCarrier G N)
  map f := TauCeti.ofDiscreteModuleMap (discModCarrierMap f) (discModCarrierMap_smul f)
  map_id N := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

/-- **`discModToTopRep` lands in the smooth discrete objects** (PROVED): the module is discrete and
every point stabilizer is open, which is the defining property of `DiscMod G`. So the image of `N`
is a discrete `G`-module with continuous action, as in Milne, ADT I §0. -/
theorem discModToTopRep_isSmoothDiscrete (N : DiscMod G) :
    TauCeti.IsSmoothDiscrete ℤ ((discModToTopRep G).obj N) where
  discreteTopology := instDiscreteTopologyDiscModCarrier G N
  stabilizer_isOpen x := N.property x

end Functor

/-! ### The leaf and its natural form -/

section Leaf

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Milne's `Ext^r_G(ℤ, N) = H^r(G, N)`** (PRINTED; Milne, *Arithmetic Duality Theorems*, 2nd ed.,
I §0, p. 4: "Ext^r_G(M, −) is the r-th right derived functor of N ↦ Hom_G(M, N) … In particular,
Ext^r_G(ℤ, N) = H^r(G, N)", with `H^r` defined by continuous cochains on p. 2; edition flag as for
row F4). For a profinite `G` (compact and totally disconnected) and every discrete `G`-module `N`,
the `Ext` of `DiscMod G` from the trivial module `ℤ` is the continuous-cochain cohomology of `N`
with the discrete topology, in every degree `r`. -/
def MilneADTExtContCoh [CompactSpace G] [TotallyDisconnectedSpace G]
    [HasExt.{w} (DiscMod G)] : Prop :=
  ∀ (N : DiscMod G) (r : ℕ),
    Nonempty (Ext.{w} (trivialZDisc G) N r ≃+ continuousCohomology r ((discModToTopRep G).obj N))

/-- **Milne's identification, natural in `N`** (ELEMENTARY STEP; not printed verbatim). The
additive equivalences `e N r` can be chosen compatible with every morphism `f : N ⟶ N'`: on `Ext`,
`f` acts by composition with `Ext.mk₀ f`; on continuous cohomology, by
`ContinuousCohomology.map` along the identity of `G`. This holds because both sides are universal
δ-functors on discrete `G`-modules (effaceable in positive degrees, equal to `N^G` in degree zero).
`milneADTExtContCoh_of_nat` recovers the PRINTED leaf from it. -/
def MilneADTExtContCohNat [CompactSpace G] [TotallyDisconnectedSpace G]
    [HasExt.{w} (DiscMod G)] : Prop :=
  ∃ e : ∀ (N : DiscMod G) (r : ℕ),
      Ext.{w} (trivialZDisc G) N r ≃+ continuousCohomology r ((discModToTopRep G).obj N),
    ∀ {N N' : DiscMod G} (f : N ⟶ N') (r : ℕ) (ξ : Ext.{w} (trivialZDisc G) N r),
      e N' r (ξ.comp (Ext.mk₀ f) (add_zero r)) =
        ContinuousCohomology.map (ContinuousMonoidHom.id G) ((discModToTopRep G).map f) r
          (e N r ξ)

/-- **The natural form gives the leaf** (PROVED). -/
theorem milneADTExtContCoh_of_nat [CompactSpace G] [TotallyDisconnectedSpace G]
    [HasExt.{w} (DiscMod G)] (h : MilneADTExtContCohNat.{w} G) : MilneADTExtContCoh.{w} G := by
  obtain ⟨e, -⟩ := h
  intro N r
  exact ⟨e N r⟩

end Leaf

/-! ### Degree zero: both sides are the invariants -/

section DegreeZero

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- C2's invariants of `N` are the invariants of `(discModToTopRep G).obj N` (PROVED). -/
def invariantsAddEquivDiscModToTopRep (N : DiscMod G) :
    ZInQ.Contrib.EtaleFieldGalois.invariants N.obj ⊤ ≃+
      ((discModToTopRep G).obj N).ρ.invariants where
  toFun m := ⟨m.1, (ContRepresentation.mem_invariants _).2 fun g => m.2 g (Subgroup.mem_top g)⟩
  invFun m := ⟨m.1, fun g _ => (ContRepresentation.mem_invariants _).1 m.2 g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Degree zero, `Ext` side** (PROVED): `Ext^0_{DiscMod G}(ℤ, N) ≃+ N^G`, from `Ext^0 = Hom` and
C2's `Hom_G(ℤ, −) ≅ (−)^G`. -/
def extZeroAddEquivInvariants [HasExt.{w} (DiscMod G)] (N : DiscMod G) :
    Ext.{w} (trivialZDisc G) N 0 ≃+ ZInQ.Contrib.EtaleFieldGalois.invariants N.obj ⊤ :=
  Ext.addEquiv₀.trans ((coyonedaTrivialIsoInvariantsTop G).app N).addCommGroupIsoToAddEquiv

/-- **Degree zero, continuous side** (PROVED): `H^0_cts(G, N) ≃+ N^G`, from Mathlib's
`ContinuousCohomology.zeroIso`. -/
def contCohZeroAddEquivInvariants (N : DiscMod G) :
    continuousCohomology 0 ((discModToTopRep G).obj N) ≃+
      ZInQ.Contrib.EtaleFieldGalois.invariants N.obj ⊤ :=
  (ContinuousCohomology.zeroIso _).toContinuousLinearEquiv.toAddEquiv.trans
    (invariantsAddEquivDiscModToTopRep G N).symm

/-- **The leaf holds in degree zero** (PROVED; non-vacuity check): for every topological group `G`
and every discrete `G`-module `N`, `Ext^0_{DiscMod G}(ℤ, N) ≃+ H^0_cts(G, N)`, both sides being
`N^G`. -/
theorem milneADTExtContCoh_zero [HasExt.{w} (DiscMod G)] (N : DiscMod G) :
    Nonempty (Ext.{w} (trivialZDisc G) N 0 ≃+ continuousCohomology 0 ((discModToTopRep G).obj N)) :=
  ⟨(extZeroAddEquivInvariants G N).trans (contCohZeroAddEquivInvariants G N).symm⟩

end DegreeZero

end ZInQ.Manuscript.RC.Even.AppE
