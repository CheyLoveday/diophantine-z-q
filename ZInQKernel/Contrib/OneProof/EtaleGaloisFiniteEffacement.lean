import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohNat
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Effacing degree-two classes by finite coinduced modules

Setting: `G` a compact, totally disconnected, Hausdorff topological group (a profinite group) and
`N` a finite discrete `G`-module.

## The finite coinduced module

For an open normal subgroup `U` of `G` acting trivially on `N`, the functions `f : G → N` with
`f (t * u) = f t` for `u ∈ U` (functions on `G / U`) form a discrete `G`-module `I_U(N)` under
`(g • f) t = g • f (g⁻¹ * t)` (`coindDisc`): `U` fixes every such function. The constant functions
give a monomorphism `N ⟶ I_U(N)` (`coindι`), and `I_U(N)` is finite of cardinality
`|N| ^ [G : U]` (`coindDisc_card`).

## Effacement in degree two (`exists_coind_ext_comp_eq_zero`)

Every class `x ∈ Ext²(ℤ, N)` dies in `Ext²(ℤ, I_U(N))` for a suitable `U`. Through the natural
isomorphism `Ext^r(ℤ, −) ≃ H^r_cts(G, −)` (`milneADTExtContCohNat_holds`) and the comparison of
canonical and inhomogeneous continuous `2`-cocycles (`cocycleEquiv2`), `x` is represented by a
continuous inhomogeneous `2`-cocycle `c : G × G → N`. As `G × G` is compact and `N` discrete
and finite, there is an open normal `U`, acting trivially on `N`, with `c (u * s, h * u') = c (s, h)`
for `u, u' ∈ U` (`exists_openNormal_biinvariant`). The `1`-cochain `b g = (t ↦ t • c (t⁻¹, g))`
takes values in `I_U(N)`, is locally constant, and the cocycle identity at `(t⁻¹, g, h)` gives
`d b = ι ∘ c` (`comp_mem_B2_coind`). Naturality of the isomorphism then gives
`x ∘ ι = 0`. -/

open CategoryTheory Abelian ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.Even.AppE
  ZInQ.Contrib.EtaleFieldGalois

noncomputable section

universe w u

namespace ZInQ.Contrib.EtaleGaloisComparison

/-! ### A topological lemma -/

section Topology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A function on `G` invariant under right translation by an open subgroup is continuous. -/
theorem continuous_of_mul_right_invariant {X : Type*} [TopologicalSpace X] (U : Subgroup G)
    (hU : IsOpen (U : Set G)) (f : G → X) (hf : ∀ g, ∀ u ∈ U, f (g * u) = f g) :
    Continuous f := by
  refine ((IsLocallyConstant.iff_eventually_eq f).2 fun x => ?_).continuous
  have hO : IsOpen ((fun y => x⁻¹ * y) ⁻¹' (U : Set G)) :=
    hU.preimage (continuous_const.mul continuous_id)
  have hx : x ∈ (fun y => x⁻¹ * y) ⁻¹' (U : Set G) := by
    simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]
    exact U.one_mem
  filter_upwards [hO.mem_nhds hx] with y hy
  have h := hf x (x⁻¹ * y) hy
  rwa [mul_inv_cancel_left] at h

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Bi-invariance of a continuous function on `G × G` with finite discrete values.** Inside any
open neighbourhood `O` of `1` there is an open normal subgroup `U` with
`c (u * s, h * u') = c (s, h)` for all `u, u' ∈ U`. -/
theorem exists_openNormal_biinvariant {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (c : G × G → X) (hc : Continuous c) (O : Set G) (hO : IsOpen O) (h1 : (1 : G) ∈ O) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ U.Normal ∧ (U : Set G) ⊆ O ∧
      ∀ s h u u', u ∈ U → u' ∈ U → c (u * s, h * u') = c (s, h) := by
  let c' : G × G → X := fun p => c (p.1⁻¹, p.2)
  have hc' : Continuous c' := hc.comp (continuous_fst.inv.prodMk continuous_snd)
  have hfin : Finite (Set.range c') := (isCompact_range hc').finite_of_discrete
  let K : Set.range c' → Set (G × G) := fun x => c' ⁻¹' {x.1}
  have hK : ∀ x, IsClopen (K x) := fun x => (isClopen_discrete {x.1}).preimage hc'
  choose V hV hKV using fun x => compact_open_separated_mul_right (hK x).isClosed.isCompact
    (hK x).isOpen (subset_refl (K x))
  have hVall : (⋂ x, V x) ∈ nhds ((1 : G), (1 : G)) := Filter.iInter_mem.2 hV
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hVall
  have hAB1 : (1 : G) ∈ interior (A ∩ B) := mem_interior_iff_mem_nhds.2 (Filter.inter_mem hA hB)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_interior.inter hO) ⟨hAB1, h1⟩
  refine ⟨(H.toOpenSubgroup : Subgroup G), H.toOpenSubgroup.isOpen, H.isNormal',
    fun g hg => (hH hg).2, ?_⟩
  intro s h u u' hu hu'
  have huAB : u⁻¹ ∈ A ∩ B := interior_subset (hH (H.toOpenSubgroup.inv_mem hu)).1
  have hu'AB : u' ∈ A ∩ B := interior_subset (hH hu').1
  have hmem : ((u⁻¹, u') : G × G) ∈ ⋂ x, V x := hAB ⟨huAB.1, hu'AB.2⟩
  let x : Set.range c' := ⟨c' (s⁻¹, h), (s⁻¹, h), rfl⟩
  have hp : ((s⁻¹, h) : G × G) ∈ K x := rfl
  have hq : ((s⁻¹, h) : G × G) * (u⁻¹, u') ∈ K x :=
    hKV x (Set.mul_mem_mul hp (Set.mem_iInter.1 hmem x))
  have e1 : c (u * s, h * u') = c' ((s⁻¹, h) * (u⁻¹, u')) := by
    simp only [c', Prod.mk_mul_mk, mul_inv_rev, inv_inv]
  have e2 : c (s, h) = c' (s⁻¹, h) := by simp only [c', inv_inv]
  rw [e1, e2]
  exact hq

end Topology

/-! ### The finite coinduced module -/

section Coind

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The functions `G → N` invariant under right translation by `U` (functions on `G / U`). -/
def coindSub (N : DiscMod G) (U : Subgroup G) : AddSubgroup (G → N.obj.V) where
  carrier := {f | ∀ t, ∀ u ∈ U, f (t * u) = f t}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {a b} ha hb t u hu => by
    simp only [Pi.add_apply, ha t u hu, hb t u hu]
  neg_mem' := fun {a} ha t u hu => by
    simp only [Pi.neg_apply, ha t u hu]

/-- The action `(g • f) t = g • f (g⁻¹ * t)` on `coindSub N U`. -/
def coindMap (N : DiscMod G) (U : Subgroup G) (g : G) : coindSub N U →+ coindSub N U where
  toFun f := ⟨fun t => (N.obj.ρ g).asHom.hom (f.1 (g⁻¹ * t)), fun t u hu => by
    show (N.obj.ρ g).asHom.hom (f.1 (g⁻¹ * (t * u))) = (N.obj.ρ g).asHom.hom (f.1 (g⁻¹ * t))
    rw [← mul_assoc, f.2 (g⁻¹ * t) u hu]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (N.obj.ρ g).asHom.hom)
  map_add' a b := Subtype.ext (funext fun t => map_add (N.obj.ρ g).asHom.hom (a.1 _) (b.1 _))

theorem coindMap_apply (N : DiscMod G) (U : Subgroup G) (g : G) (f : coindSub N U) (t : G) :
    (coindMap N U g f).1 t = (N.obj.ρ g).asHom.hom (f.1 (g⁻¹ * t)) := rfl

/-- The coinduced `G`-module `I_U(N)` (functions on `G / U` with values in `N`). -/
def coindAction (N : DiscMod G) (U : Subgroup G) : Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of (coindSub N U)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom (coindMap N U g))
      map_one' := by
        ext f t
        change (N.obj.ρ 1).asHom.hom (f.1 (1⁻¹ * t)) = f.1 t
        rw [inv_one, one_mul, rho_one_apply]
      map_mul' := fun a b => by
        ext f t
        change (N.obj.ρ (a * b)).asHom.hom (f.1 ((a * b)⁻¹ * t)) =
          (N.obj.ρ a).asHom.hom ((N.obj.ρ b).asHom.hom (f.1 (b⁻¹ * (a⁻¹ * t))))
        rw [rho_mul_apply, mul_inv_rev, mul_assoc] }

theorem coindAction_ρ_apply (N : DiscMod G) (U : Subgroup G) (g : G) (f : coindSub N U) :
    ((coindAction N U).ρ g).asHom.hom f = coindMap N U g f := rfl

/-- `U` fixes every element of `I_U(N)` when `U` is normal and acts trivially on `N`; so
`I_U(N)` is a discrete module when `U` is open. -/
theorem coindAction_isDiscrete [IsTopologicalGroup G] (N : DiscMod G) (U : Subgroup G)
    (hUo : IsOpen (U : Set G)) (hUn : U.Normal)
    (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n) :
    IsDiscreteAction G (coindAction N U) := by
  intro f
  change coindSub N U at f
  refine isOpen_stab_of_le hUo fun u hu => ?_
  change coindMap N U u f = f
  apply Subtype.ext
  funext t
  change (N.obj.ρ u).asHom.hom (f.1 (u⁻¹ * t)) = f.1 t
  rw [htriv u hu]
  have hc : t⁻¹ * u⁻¹ * t⁻¹⁻¹ ∈ U := hUn.conj_mem _ (U.inv_mem hu) _
  have he : u⁻¹ * t = t * (t⁻¹ * u⁻¹ * t⁻¹⁻¹) := by group
  rw [he, f.2 t _ hc]

/-- The finite coinduced discrete module `I_U(N)`. -/
abbrev coindDisc [IsTopologicalGroup G] (N : DiscMod G) (U : Subgroup G)
    (hUo : IsOpen (U : Set G)) (hUn : U.Normal)
    (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n) : DiscMod G :=
  DiscMod.mk (coindAction N U) (coindAction_isDiscrete N U hUo hUn htriv)

/-- The constant functions `N → I_U(N)`. -/
def coindConst (N : DiscMod G) (U : Subgroup G) : N.obj.V →+ coindSub N U where
  toFun n := ⟨fun _ => n, fun _ _ _ => rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion of the constant functions, a morphism of discrete modules `N ⟶ I_U(N)`. -/
def coindι [IsTopologicalGroup G] (N : DiscMod G) (U : Subgroup G)
    (hUo : IsOpen (U : Set G)) (hUn : U.Normal)
    (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n) :
    N ⟶ coindDisc N U hUo hUn htriv :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (coindConst N U)
      comm := fun g => by
        ext n
        rfl }

theorem coindι_apply [IsTopologicalGroup G] (N : DiscMod G) (U : Subgroup G)
    (hUo : IsOpen (U : Set G)) (hUn : U.Normal)
    (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n) (n : N.obj.V) (t : G) :
    ((coindι N U hUo hUn htriv).hom.hom.hom n).1 t = n := rfl

theorem coindι_mono [IsTopologicalGroup G] (N : DiscMod G) (U : Subgroup G)
    (hUo : IsOpen (U : Set G)) (hUn : U.Normal)
    (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n) :
    Mono (coindι N U hUo hUn htriv) := by
  have : Mono ((DiscMod.ι G).map (coindι N U hUo hUn htriv)) :=
    mono_of_injective _ fun a b h => by
      have := congrArg (fun f : coindSub N U => f.1 1) h
      exact this
  exact (DiscMod.ι G).mono_of_mono_map this

/-- `coindSub N U` is the group of functions on `G / U`. -/
def coindSubEquiv (N : DiscMod G) (U : Subgroup G) : coindSub N U ≃ (G ⧸ U → N.obj.V) where
  toFun f := Quotient.lift f.1 fun a b hab => by
    have h : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.1 hab
    have := f.2 a _ h
    rw [mul_inv_cancel_left] at this
    exact this.symm
  invFun φ := ⟨fun t => φ (QuotientGroup.mk t), fun t u hu => by
    exact congrArg φ (QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact U.inv_mem hu))⟩
  left_inv f := rfl
  right_inv φ := funext fun q => Quotient.inductionOn' q fun _ => rfl

theorem coindDisc_finite [IsTopologicalGroup G] [CompactSpace G] (N : DiscMod G)
    [Finite N.obj.V] (U : Subgroup G) (hUo : IsOpen (U : Set G)) (hUn : U.Normal)
    (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n) :
    Finite (coindDisc N U hUo hUn htriv).obj.V := by
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  exact Finite.of_equiv _ (coindSubEquiv N U).symm

theorem coindDisc_card [IsTopologicalGroup G] [CompactSpace G] (N : DiscMod G)
    (U : Subgroup G) (hUo : IsOpen (U : Set G)) (hUn : U.Normal)
    (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n) :
    Nat.card (coindDisc N U hUo hUn htriv).obj.V = Nat.card N.obj.V ^ Nat.card (G ⧸ U) := by
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  rw [← Nat.card_fun]
  exact Nat.card_congr (coindSubEquiv N U)

end Coind

/-! ### The coboundary in the coinduced module -/

section Coboundary

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **The coboundary formula.** If `c₀ : G × G → N` satisfies the inhomogeneous `2`-cocycle
identity and `c₀ (u * s, h * u') = c₀ (s, h)` for `u, u' ∈ U`, the `1`-cochain
`b g = (t ↦ t • c₀ (t⁻¹, g))` takes values in `I_U(N)`, is invariant under right translation by
`U`, and `g • b h - b (g * h) + b g` is the constant function `c₀ (g, h)`. -/
theorem exists_coind_coboundary (N : DiscMod G) (U : Subgroup G)
    (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n) (c₀ : G × G → N.obj.V)
    (hcoc : ∀ g h j, c₀ (g * h, j) + c₀ (g, h) = (N.obj.ρ g).asHom.hom (c₀ (h, j)) + c₀ (g, h * j))
    (hcU : ∀ s h u u', u ∈ U → u' ∈ U → c₀ (u * s, h * u') = c₀ (s, h)) :
    ∃ b : G → coindSub N U, (∀ g, ∀ u ∈ U, b (g * u) = b g) ∧
      ∀ g h, coindMap N U g (b h) - b (g * h) + b g = coindConst N U (c₀ (g, h)) := by
  let b : G → coindSub N U := fun g =>
    ⟨fun t => (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g)), fun t u hu => by
      have h1 := hcU (t⁻¹) g u⁻¹ 1 (U.inv_mem hu) U.one_mem
      rw [mul_one] at h1
      show (N.obj.ρ (t * u)).asHom.hom (c₀ ((t * u)⁻¹, g)) = (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g))
      rw [mul_inv_rev, h1, rho_mul_apply, htriv u hu]⟩
  refine ⟨b, fun g u hu => ?_, fun g h => ?_⟩
  · apply Subtype.ext
    funext t
    have h1 := hcU (t⁻¹) g 1 u U.one_mem hu
    rw [one_mul] at h1
    change (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g * u)) = (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g))
    rw [h1]
  · apply Subtype.ext
    funext t
    have e := congrArg (N.obj.ρ t).asHom.hom (hcoc t⁻¹ g h)
    rw [map_add, map_add, ← rho_mul_apply, mul_inv_cancel, rho_one_apply] at e
    change (N.obj.ρ g).asHom.hom ((N.obj.ρ (g⁻¹ * t)).asHom.hom (c₀ ((g⁻¹ * t)⁻¹, h))) -
        (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g * h)) + (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g)) =
      c₀ (g, h)
    rw [← rho_mul_apply, mul_inv_cancel_left, mul_inv_rev, inv_inv]
    calc (N.obj.ρ t).asHom.hom (c₀ (t⁻¹ * g, h)) - (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g * h)) +
          (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g))
        = ((N.obj.ρ t).asHom.hom (c₀ (t⁻¹ * g, h)) + (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g))) -
          (N.obj.ρ t).asHom.hom (c₀ (t⁻¹, g * h)) := by abel
      _ = c₀ (g, h) := by rw [e]; abel

attribute [local instance] instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier
  instDiscreteTopologyDiscModCarrier instDistribMulActionDiscModCarrier

variable [IsTopologicalGroup G]

/-- **The image of an invariant continuous `2`-cocycle in `I_U(N)` is a coboundary.** -/
theorem comp_mem_B2_coind (N : DiscMod G) (U : Subgroup G) (hUo : IsOpen (U : Set G))
    (hUn : U.Normal) (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n)
    (c : TauCeti.ContCohomology.Z2 G (DiscModCarrier G N))
    (hcU : ∀ s h u u', u ∈ U → u' ∈ U → c.1 (u * s, h * u') = c.1 (s, h)) :
    (fun p => (discModCarrierMap (coindι N U hUo hUn htriv) (c.1 p) :
        DiscModCarrier G (coindDisc N U hUo hUn htriv))) ∈
      TauCeti.ContCohomology.B2 G (DiscModCarrier G (coindDisc N U hUo hUn htriv)) := by
  have hcoc := (TauCeti.ContCohomology.mem_Z2_iff.1 c.2).2
  obtain ⟨b, hbU, hb⟩ := exists_coind_coboundary N U htriv (fun p => (c.1 p : N.obj.V))
    (fun g h j => hcoc g h j) hcU
  let b' : G → DiscModCarrier G (coindDisc N U hUo hUn htriv) := fun g => b g
  refine TauCeti.ContCohomology.mem_B2_iff.2 ⟨b', ?_, ?_⟩
  · exact continuous_of_mul_right_invariant U hUo b' hbU
  · funext ⟨g, h⟩
    rw [TauCeti.ContCohomology.d1_apply]
    exact hb g h

end Coboundary

/-! ### Effacement in degree two -/

section Effacement

attribute [local instance] instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier
  instDiscreteTopologyDiscModCarrier instDistribMulActionDiscModCarrier

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action of `G` on `DiscModCarrier G N` is continuous (open stabilizers). -/
theorem discModCarrier_continuousSMul (N : DiscMod G) : ContinuousSMul G (DiscModCarrier G N) :=
  (discModToTopRep_isSmoothDiscrete G N).continuousSMul

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Effacement in degree two by a finite coinduced module.** For a finite discrete module `N`,
every class `x ∈ Ext²(ℤ, N)` dies in `Ext²(ℤ, I_U(N))` for some open normal subgroup `U` acting
trivially on `N`. -/
theorem exists_coind_ext_comp_eq_zero [HasExt.{w} (DiscMod G)] (N : DiscMod G) [Finite N.obj.V]
    (x : Ext.{w} (trivialZDisc G) N 2) :
    ∃ (U : Subgroup G) (hUo : IsOpen (U : Set G)) (hUn : U.Normal)
      (htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n),
      x.comp (Ext.mk₀ (coindι N U hUo hUn htriv)) (add_zero 2) = 0 := by
  obtain ⟨e, he⟩ := milneADTExtContCohNat_holds.{w} G
  have := discModCarrier_continuousSMul N
  obtain ⟨z, hz⟩ := HomologicalComplex.homologyπ_surjective _ 2 (e N 2 x)
  set c := (TauCeti.ContCohomology.cocycleEquiv2 G (DiscModCarrier G N)).symm z with hc
  have hzc : z = TauCeti.ContCohomology.cocycleEquiv2 G (DiscModCarrier G N) c :=
    (AddEquiv.apply_symm_apply _ _).symm
  have hcont : Continuous c.1 := (TauCeti.ContCohomology.mem_Z2_iff.1 c.2).1
  let O : Set G := ⋂ n : N.obj.V, {g | (N.obj.ρ g).asHom.hom n = n}
  have hO : IsOpen O := isOpen_iInter_of_finite fun n => DiscMod.isOpen_stab N n
  have h1 : (1 : G) ∈ O := Set.mem_iInter.2 fun n => rho_one_apply _ n
  obtain ⟨U, hUo, hUn, hUO, hcU⟩ := exists_openNormal_biinvariant c.1 hcont O hO h1
  have htriv : ∀ u ∈ U, ∀ n : N.obj.V, (N.obj.ρ u).asHom.hom n = n :=
    fun u hu n => Set.mem_iInter.1 (hUO hu) n
  refine ⟨U, hUo, hUn, htriv, ?_⟩
  have := discModCarrier_continuousSMul (coindDisc N U hUo hUn htriv)
  apply (e (coindDisc N U hUo hUn htriv) 2).injective
  rw [he (coindι N U hUo hUn htriv) 2 x, map_zero, ← hz, hzc]
  have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G)
      ((discModToTopRep G).map (coindι N U hUo hUn htriv))) 2)
    (TauCeti.ContCohomology.cocycleEquiv2 G (DiscModCarrier G N) c)
  simp only [ConcreteCategory.comp_apply] at hnat
  refine hnat.trans ?_
  have key := TauCeti.ContCohomology.cocycleEquiv2_naturality G (DiscModCarrier G N) G
    (DiscModCarrier G (coindDisc N U hUo hUn htriv)) (ContinuousMonoidHom.id G)
    (discModCarrierMap (coindι N U hUo hUn htriv)).toAddMonoidHom
    (fun g m => discModCarrierMap_smul (coindι N U hUo hUn htriv) g m) c
  have key' : (HomologicalComplex.cyclesMap (ContinuousCohomology.cochainsMap
      (ContinuousMonoidHom.id G) ((discModToTopRep G).map (coindι N U hUo hUn htriv))) 2).hom
        (TauCeti.ContCohomology.cocycleEquiv2 G (DiscModCarrier G N) c) =
      TauCeti.ContCohomology.cocycleEquiv2 G (DiscModCarrier G (coindDisc N U hUo hUn htriv))
        (TauCeti.ContCohomology.cocyclesMap2 G (DiscModCarrier G N) G
          (DiscModCarrier G (coindDisc N U hUo hUn htriv)) (ContinuousMonoidHom.id G)
          (discModCarrierMap (coindι N U hUo hUn htriv)).toAddMonoidHom
          continuous_of_discreteTopology
          (fun g m => discModCarrierMap_smul (coindι N U hUo hUn htriv) g m) c) := key
  rw [key']
  have hB := comp_mem_B2_coind N U hUo hUn htriv c hcU
  obtain ⟨w, hw⟩ := (TauCeti.ContCohomology.mem_B2_iff_cocycleEquiv2_mem_range G
    (DiscModCarrier G (coindDisc N U hUo hUn htriv))
    (TauCeti.ContCohomology.cocyclesMap2 G (DiscModCarrier G N) G
      (DiscModCarrier G (coindDisc N U hUo hUn htriv)) (ContinuousMonoidHom.id G)
      (discModCarrierMap (coindι N U hUo hUn htriv)).toAddMonoidHom
      continuous_of_discreteTopology
      (fun g m => discModCarrierMap_smul (coindι N U hUo hUn htriv) g m) c)).1 hB
  rw [← hw]
  show (HomologicalComplex.homologyπ (TopRep.homogeneousCochains (TauCeti.ofDiscreteModule ℤ G
      (DiscModCarrier G (coindDisc N U hUo hUn htriv)))) 2).hom
    ((HomologicalComplex.toCycles (TopRep.homogeneousCochains (TauCeti.ofDiscreteModule ℤ G
      (DiscModCarrier G (coindDisc N U hUo hUn htriv)))) 1 2).hom w) = 0
  have h0 := ConcreteCategory.congr_hom (HomologicalComplex.toCycles_comp_homologyπ
    (TopRep.homogeneousCochains (TauCeti.ofDiscreteModule ℤ G
      (DiscModCarrier G (coindDisc N U hUo hUn htriv)))) 1 2) w
  rw [ConcreteCategory.comp_apply] at h0
  exact h0.trans rfl

/-- **Effacement in degree two**, packaged: a finite discrete module `I` with a monomorphism
`j : N ⟶ I`, `|I| = |N| ^ m`, and `x ∘ j = 0`. -/
theorem exists_finite_ext_comp_eq_zero [HasExt.{w} (DiscMod G)] (N : DiscMod G) [Finite N.obj.V]
    (x : Ext.{w} (trivialZDisc G) N 2) :
    ∃ (I : DiscMod G) (j : N ⟶ I), Mono j ∧ Finite I.obj.V ∧
      (∃ m : ℕ, Nat.card I.obj.V = Nat.card N.obj.V ^ m) ∧
      x.comp (Ext.mk₀ j) (add_zero 2) = 0 := by
  obtain ⟨U, hUo, hUn, htriv, hx⟩ := exists_coind_ext_comp_eq_zero N x
  exact ⟨coindDisc N U hUo hUn htriv, coindι N U hUo hUn htriv, coindι_mono N U hUo hUn htriv,
    coindDisc_finite N U hUo hUn htriv, ⟨_, coindDisc_card N U hUo hUn htriv⟩, hx⟩

end Effacement

end ZInQ.Contrib.EtaleGaloisComparison
