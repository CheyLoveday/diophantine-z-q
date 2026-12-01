module

public import ZInQKernel.Contrib.OneProof.HochschildSerreRestriction
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Order.Zorn
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group

/-! # Restriction to an arbitrary subgroup preserves injectives (reduction to open subgroups)

Let `D` be a profinite group and `I ≤ D` any subgroup (closed in the application, but
closedness is not needed). We show: if restriction of discrete modules to every *open*
subgroup `U ≤ D` sends an injective discrete `D`-module `J` to an injective discrete
`U`-module, then `(resFunctor I).obj J` is injective in `DiscMod I`
(Serre, *Galois Cohomology*, I.2.2–2.5; Neukirch–Schmidt–Wingberg, *Cohomology of
Number Fields*, I.3, I.5–I.6).

The proof is a Baer-type argument:

* (Zorn) For a mono `i : A ⟶ B` in `DiscMod I` and `f : A ⟶ res J`, consider the
  `I`-equivariant partial additive maps `B ⇀ J` extending `f` (as `LinearPMap ℤ`); chains
  have upper bounds (directed suprema), so there is a maximal one.
* (One step) Given an equivariant partial map `p` with domain `S` and `b ∈ B`, the stabilizer
  of `b` contains `I ∩ V` for an open normal subgroup `V` of `D`; the span `N` of the (finite)
  orbit `I • b` is a finitely generated abelian group on which `I ∩ V` acts trivially, so
  `p (S ∩ N)` is fixed by an open normal `V' ≤ V`. Then `N` is a discrete module over the open
  subgroup `U = I ⊔ V'` (through `U / V' ≅ I / (I ∩ V')`), `S ∩ N` is a `U`-submodule and `p`
  is `U`-equivariant on it; injectivity of `res_U J` extends `p|_{S ∩ N}` to `N`, and the
  glued map on `S + N` extends `p`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section PartialMaps

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

open Classical in
/-- The extension by zero of a partial additive map (avoids dependent subtypes). -/
def pmapVal (p : E →ₗ.[ℤ] F) (x : E) : F :=
  if h : x ∈ p.domain then p ⟨x, h⟩ else 0

lemma pmapVal_of_mem (p : E →ₗ.[ℤ] F) {x : E} (h : x ∈ p.domain) : pmapVal p x = p ⟨x, h⟩ := by
  unfold pmapVal
  split_ifs
  rfl

lemma pmapVal_zero (p : E →ₗ.[ℤ] F) : pmapVal p 0 = 0 := by
  rw [pmapVal_of_mem p p.domain.zero_mem]
  exact p.map_zero

lemma pmapVal_add (p : E →ₗ.[ℤ] F) {x y : E} (hx : x ∈ p.domain) (hy : y ∈ p.domain) :
    pmapVal p (x + y) = pmapVal p x + pmapVal p y := by
  rw [pmapVal_of_mem p (p.domain.add_mem hx hy), pmapVal_of_mem p hx, pmapVal_of_mem p hy]
  exact p.map_add ⟨x, hx⟩ ⟨y, hy⟩

lemma pmapVal_of_le {p q : E →ₗ.[ℤ] F} (hpq : p ≤ q) {x : E} (hx : x ∈ p.domain) :
    pmapVal q x = pmapVal p x := by
  rw [pmapVal_of_mem q (hpq.1 hx), pmapVal_of_mem p hx]
  have h2 := hpq.2
  exact (h2 (show ((⟨x, hx⟩ : p.domain) : E) = ((⟨x, hpq.1 hx⟩ : q.domain) : E) from rfl)).symm

end PartialMaps

section Equivariant

variable {D : Type u} [Group D] {I : Subgroup D}

/-- A partial additive map `B ⇀ M` from an `I`-module to a `D`-module whose domain is
`I`-stable and which is `I`-equivariant. -/
def IsEquivPMap (B : Action AddCommGrpCat.{u} I) (M : Action AddCommGrpCat.{u} D)
    (p : B.V →ₗ.[ℤ] M.V) : Prop :=
  ∀ (g : I) (x : B.V), x ∈ p.domain → (B.ρ g).asHom.hom x ∈ p.domain ∧
    pmapVal p ((B.ρ g).asHom.hom x) = (M.ρ (g : D)).asHom.hom (pmapVal p x)

variable {B : Action AddCommGrpCat.{u} I} {M : Action AddCommGrpCat.{u} D}

lemma isEquivPMap_sSup {c : Set (B.V →ₗ.[ℤ] M.V)} (hc : DirectedOn (· ≤ ·) c)
    (hne : c.Nonempty) (h : ∀ p ∈ c, IsEquivPMap B M p) :
    IsEquivPMap B M (LinearPMap.sSup c hc) := by
  intro g x hx
  obtain ⟨p, hp, hxp⟩ := (LinearPMap.mem_domain_sSup_iff hne hc).1 hx
  have hle := LinearPMap.le_sSup hc hp
  obtain ⟨h1, h2⟩ := h p hp g x hxp
  refine ⟨hle.1 h1, ?_⟩
  rw [pmapVal_of_le hle h1, pmapVal_of_le hle hxp, h2]

lemma isEquivPMap_sup {p G : B.V →ₗ.[ℤ] M.V} (hp : IsEquivPMap B M p) (hG : IsEquivPMap B M G)
    (h : ∀ (x : p.domain) (y : G.domain), (x : B.V) = y → p x = G y) :
    IsEquivPMap B M (p.sup G h) := by
  intro g x hx
  have hx' : x ∈ p.domain ⊔ G.domain := hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
  have hpq := LinearPMap.left_le_sup p G h
  have hGq := LinearPMap.right_le_sup p G h
  obtain ⟨hy1, hy2⟩ := hp g y hy
  obtain ⟨hz1, hz2⟩ := hG g z hz
  have hmem : (B.ρ g).asHom.hom y + (B.ρ g).asHom.hom z ∈ (p.sup G h).domain :=
    Submodule.add_mem _ (hpq.1 hy1) (hGq.1 hz1)
  rw [map_add]
  refine ⟨hmem, ?_⟩
  rw [pmapVal_add _ (hpq.1 hy1) (hGq.1 hz1), pmapVal_add _ (hpq.1 hy) (hGq.1 hz), map_add,
    pmapVal_of_le hpq hy1, pmapVal_of_le hGq hz1, pmapVal_of_le hpq hy, pmapVal_of_le hGq hz,
    hy2, hz2]

/-- Zorn's lemma for equivariant partial extensions: if every equivariant partial map can be
extended equivariantly to contain any given element, then an equivariant partial map extending
`fa` along `ia` extends to an equivariant map on all of `B`. -/
theorem exists_total_ext {α : Type*} (ia : α → B.V) (fa : α → M.V) (p₀ : B.V →ₗ.[ℤ] M.V)
    (h₀ : IsEquivPMap B M p₀) (h₀' : ∀ a, ia a ∈ p₀.domain ∧ pmapVal p₀ (ia a) = fa a)
    (step : ∀ p : B.V →ₗ.[ℤ] M.V, IsEquivPMap B M p → ∀ b : B.V,
      ∃ q, IsEquivPMap B M q ∧ p ≤ q ∧ b ∈ q.domain) :
    ∃ m : B.V →ₗ.[ℤ] M.V, IsEquivPMap B M m ∧ (∀ a, pmapVal m (ia a) = fa a) ∧
      ∀ b, b ∈ m.domain := by
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀
    {p : B.V →ₗ.[ℤ] M.V | IsEquivPMap B M p ∧ ∀ a, ia a ∈ p.domain ∧ pmapVal p (ia a) = fa a}
    (fun c hcs hc y hy => by
      refine ⟨LinearPMap.sSup c hc.directedOn,
        ⟨isEquivPMap_sSup _ ⟨y, hy⟩ (fun p hp => (hcs hp).1), fun a => ?_⟩,
        fun z hz => LinearPMap.le_sSup _ hz⟩
      have hle := LinearPMap.le_sSup hc.directedOn hy
      obtain ⟨h1, h2⟩ := (hcs hy).2 a
      exact ⟨hle.1 h1, by rw [pmapVal_of_le hle h1, h2]⟩)
    p₀ ⟨h₀, h₀'⟩
  obtain ⟨hm1, hm2⟩ := hm.prop
  refine ⟨m, hm1, fun a => (hm2 a).2, fun b => ?_⟩
  obtain ⟨q, hq, hmq, hb⟩ := step m hm1 b
  have hqs : IsEquivPMap B M q ∧ ∀ a, ia a ∈ q.domain ∧ pmapVal q (ia a) = fa a :=
    ⟨hq, fun a => ⟨hmq.1 (hm2 a).1, by rw [pmapVal_of_le hmq (hm2 a).1]; exact (hm2 a).2⟩⟩
  exact (hm.le_of_ge hqs hmq).1 hb

/-- The partial map `i(a) ↦ f(a)` on the image of an injective map `i`. -/
def basePMap {E F H : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup H]
    (i : E →+ F) (hi : Function.Injective i) (f : E →+ H) : F →ₗ.[ℤ] H where
  domain := LinearMap.range i.toIntLinearMap
  toFun := f.toIntLinearMap ∘ₗ (LinearEquiv.ofInjective i.toIntLinearMap hi).symm.toLinearMap

lemma basePMap_ext {E F H : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup H]
    (i : E →+ F) (hi : Function.Injective i) (f : E →+ H) (a : E) :
    i a ∈ (basePMap i hi f).domain ∧ pmapVal (basePMap i hi f) (i a) = f a := by
  have hmem : i a ∈ (basePMap i hi f).domain := ⟨a, rfl⟩
  refine ⟨hmem, ?_⟩
  rw [pmapVal_of_mem _ hmem]
  show f ((LinearEquiv.ofInjective i.toIntLinearMap hi).symm ⟨i a, hmem⟩) = f a
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (LinearEquiv.ofInjective_apply i.toIntLinearMap (h := hi) a).symm

lemma basePMap_isEquiv {A : Action AddCommGrpCat.{u} I} (i : A.V →+ B.V)
    (hi : Function.Injective i) (f : A.V →+ M.V)
    (hi_eq : ∀ (g : I) (a : A.V), i ((A.ρ g).asHom.hom a) = (B.ρ g).asHom.hom (i a))
    (hf_eq : ∀ (g : I) (a : A.V), f ((A.ρ g).asHom.hom a) = (M.ρ (g : D)).asHom.hom (f a)) :
    IsEquivPMap B M (basePMap i hi f) := by
  intro g x hx
  obtain ⟨a, ha⟩ := LinearMap.mem_range.1 hx
  have ha' : x = i a := ha.symm
  subst ha'
  have h := basePMap_ext i hi f ((A.ρ g).asHom.hom a)
  rw [hi_eq] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, (basePMap_ext i hi f a).2, hf_eq]

/-- An equivariant partial map defined everywhere, as a morphism of `I`-modules. -/
def totalHom (m : B.V →ₗ.[ℤ] M.V) (hm : IsEquivPMap B M m) (hdom : ∀ b, b ∈ m.domain) :
    B ⟶ (Action.res AddCommGrpCat.{u} I.subtype).obj M where
  hom := AddCommGrpCat.ofHom
    { toFun := pmapVal m
      map_zero' := pmapVal_zero m
      map_add' := fun x y => pmapVal_add m (hdom x) (hdom y) }
  comm g := by
    ext x
    exact (hm g x (hdom x)).2

end Equivariant

section Orbit

variable {D : Type u} [Group D] {I : Subgroup D}

/-- The additive subgroup (`ℤ`-submodule) spanned by the `I`-orbit of `b`. -/
def orbitSpan (B : Action AddCommGrpCat.{u} I) (b : B.V) : Submodule ℤ B.V :=
  Submodule.span ℤ (Set.range fun g : I => (B.ρ g).asHom.hom b)

lemma mem_orbitSpan_self (B : Action AddCommGrpCat.{u} I) (b : B.V) : b ∈ orbitSpan B b :=
  Submodule.subset_span ⟨1, rho_one_apply B b⟩

lemma orbitSpan_stable (B : Action AddCommGrpCat.{u} I) (b : B.V) :
    ∀ (g : I) (x : B.V), x ∈ orbitSpan B b → (B.ρ g).asHom.hom x ∈ orbitSpan B b := by
  intro g x hx
  have hle : orbitSpan B b ≤ (orbitSpan B b).comap (B.ρ g).asHom.hom.toIntLinearMap := by
    rw [orbitSpan, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show (B.ρ g).asHom.hom ((B.ρ h).asHom.hom b) ∈ _
    rw [← rho_mul_apply]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  exact hle hx

lemma orbitSpan_triv (B : Action AddCommGrpCat.{u} I) (b : B.V) (V : Subgroup D) (hVn : V.Normal)
    (hVb : ∀ g : I, (g : D) ∈ V → (B.ρ g).asHom.hom b = b) :
    ∀ k : I, (k : D) ∈ V → ∀ x ∈ orbitSpan B b, (B.ρ k).asHom.hom x = x := by
  intro k hk x hx
  have hle : orbitSpan B b ≤
      LinearMap.ker ((B.ρ k).asHom.hom.toIntLinearMap - LinearMap.id) := by
    rw [orbitSpan, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    show (B.ρ k).asHom.hom ((B.ρ h).asHom.hom b) = (B.ρ h).asHom.hom b
    have hc : ((h⁻¹ * k * h : I) : D) ∈ V := by
      have := hVn.conj_mem (k : D) hk ((h : D)⁻¹)
      simpa using this
    rw [← rho_mul_apply, show k * h = h * (h⁻¹ * k * h) by group, rho_mul_apply, hVb _ hc]
  have h3 := hle hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h3
  exact h3

lemma orbitSpan_fg [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    (B : Action AddCommGrpCat.{u} I) (b : B.V) (V : Subgroup D) (hVo : IsOpen (V : Set D))
    (hVb : ∀ g : I, (g : D) ∈ V → (B.ρ g).asHom.hom b = b) : (orbitSpan B b).FG := by
  have : Finite (D ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine Submodule.fg_span ((Set.finite_range
    fun q : I ⧸ V.subgroupOf I => (B.ρ q.out).asHom.hom b).subset ?_)
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (V.subgroupOf I) g
  refine ⟨(g : I ⧸ V.subgroupOf I), ?_⟩
  show (B.ρ (g : I ⧸ V.subgroupOf I).out).asHom.hom b = (B.ρ g).asHom.hom b
  rw [hk, rho_mul_apply, hVb (k : I) k.2]

end Orbit

section Profinite

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [ZeroDimensionalSpace D]

lemma exists_openNormal_subset {W : Set D} (hW : IsOpen W) (h1 : (1 : D) ∈ W) :
    ∃ V : Subgroup D, V.Normal ∧ IsOpen (V : Set D) ∧ (V : Set D) ⊆ W := by
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  exact ⟨H.toSubgroup, H.isNormal', H.isOpen', hH⟩

lemma exists_openNormal_fix {I : Subgroup D} (B : DiscMod I) (b : B.obj.V) :
    ∃ V : Subgroup D, V.Normal ∧ IsOpen (V : Set D) ∧
      ∀ g : I, (g : D) ∈ V → (B.obj.ρ g).asHom.hom b = b := by
  obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.mp (B.isOpen_stab b)
  have h1 : (1 : D) ∈ t := by
    have : (1 : I) ∈ Subtype.val ⁻¹' t := by
      rw [hts]
      exact rho_one_apply B.obj b
    exact this
  obtain ⟨V, hVn, hVo, hVt⟩ := exists_openNormal_subset ht h1
  refine ⟨V, hVn, hVo, fun g hg => ?_⟩
  have : g ∈ Subtype.val ⁻¹' t := hVt hg
  rw [hts] at this
  exact this

lemma exists_openNormal_fix_values (J : DiscMod D) {E : Type*} [AddCommGroup E]
    (p : E →ₗ.[ℤ] J.obj.V) (N : Submodule ℤ E) (hN : N.FG) (V : Subgroup D)
    (hVo : IsOpen (V : Set D)) :
    ∃ V' : Subgroup D, V'.Normal ∧ IsOpen (V' : Set D) ∧ V' ≤ V ∧
      ∀ x ∈ p.domain ⊓ N, ∀ d ∈ V', (J.obj.ρ d).asHom.hom (pmapVal p x) = pmapVal p x := by
  obtain ⟨t, ht, hspan⟩ := Submodule.fg_def.1 (Submodule.FG.of_le hN
    (inf_le_right : p.domain ⊓ N ≤ N))
  have hsub : ∀ x ∈ t, x ∈ p.domain := fun x hx => by
    have : x ∈ p.domain ⊓ N := hspan ▸ Submodule.subset_span hx
    exact (Submodule.mem_inf.1 this).1
  let W : Set D :=
    (⋂ x ∈ t, {d : D | (J.obj.ρ d).asHom.hom (pmapVal p x) = pmapVal p x}) ∩ V
  have hWo : IsOpen W := (ht.isOpen_biInter fun x _ => J.isOpen_stab _).inter hVo
  have hW1 : (1 : D) ∈ W := ⟨Set.mem_iInter₂.2 fun x _ => rho_one_apply _ _, V.one_mem⟩
  obtain ⟨V', hV'n, hV'o, hV'W⟩ := exists_openNormal_subset hWo hW1
  refine ⟨V', hV'n, hV'o, fun d hd => (hV'W hd).2, ?_⟩
  let Q : Submodule ℤ E :=
    ((invariants J.obj V').toIntSubmodule.comap p.toFun).map p.domain.subtype
  have hle : p.domain ⊓ N ≤ Q := by
    rw [← hspan, Submodule.span_le]
    intro x hx
    refine Submodule.mem_map.2 ⟨⟨x, hsub x hx⟩, ?_, rfl⟩
    rw [Submodule.mem_comap, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe]
    intro d hd
    have h := Set.mem_iInter₂.1 (hV'W hd).1 x hx
    rw [pmapVal_of_mem p (hsub x hx)] at h
    exact h
  intro x hx d hd
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 (hle hx)
  rw [Submodule.mem_comap, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule,
    SetLike.mem_coe] at hy
  change (J.obj.ρ d).asHom.hom (pmapVal p (y : E)) = pmapVal p (y : E)
  rw [pmapVal_of_mem p y.2]
  exact hy d hd

end Profinite

section Extend

variable {D : Type u} [Group D]

/-- An `I`-action on which `I ∩ V'` acts trivially, as an action of `I ⧸ (I ∩ V')`. -/
def extendLift (I V' : Subgroup D) [V'.Normal] (X : Action AddCommGrpCat.{u} I)
    (hX : ∀ k : I, (k : D) ∈ V' → X.ρ k = 1) : I ⧸ V'.subgroupOf I →* End X.V :=
  QuotientGroup.lift (V'.subgroupOf I) X.ρ (fun k hk => (MonoidHom.mem_ker).2 (hX k hk))

/-- An `I`-action on which `I ∩ V'` acts trivially, as an action of `I ⊔ V'` (for `V'`
normal), through the second isomorphism theorem `(I ⊔ V') / V' ≅ I / (I ∩ V')`. -/
def extendAction (I V' : Subgroup D) [V'.Normal] (X : Action AddCommGrpCat.{u} I)
    (hX : ∀ k : I, (k : D) ∈ V' → X.ρ k = 1) : Action AddCommGrpCat.{u} ↥(I ⊔ V') where
  V := X.V
  ρ := (extendLift I V' X hX).comp
    ((QuotientGroup.quotientInfEquivProdNormalQuotient I V').symm.toMonoidHom.comp
      (QuotientGroup.mk' (V'.subgroupOf (I ⊔ V'))))

variable (I V' : Subgroup D) [V'.Normal] (X : Action AddCommGrpCat.{u} I)
  (hX : ∀ k : I, (k : D) ∈ V' → X.ρ k = 1)

lemma extendAction_ρ (u : ↥(I ⊔ V')) : (extendAction I V' X hX).ρ u =
    extendLift I V' X hX ((QuotientGroup.quotientInfEquivProdNormalQuotient I V').symm
      (u : ↥(I ⊔ V') ⧸ V'.subgroupOf (I ⊔ V'))) := rfl

lemma extendLift_mk (g : I) : extendLift I V' X hX (g : I ⧸ V'.subgroupOf I) = X.ρ g :=
  rfl

lemma quotientInfEquiv_mk (g : I) :
    QuotientGroup.quotientInfEquivProdNormalQuotient I V' (g : I ⧸ V'.subgroupOf I) =
      ((Subgroup.inclusion (le_sup_left : I ≤ I ⊔ V') g : ↥(I ⊔ V')) :
        ↥(I ⊔ V') ⧸ V'.subgroupOf (I ⊔ V')) := rfl

lemma extendAction_exists (u : ↥(I ⊔ V')) :
    ∃ g : I, (g : D)⁻¹ * (u : D) ∈ V' ∧ (extendAction I V' X hX).ρ u = X.ρ g := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    ((QuotientGroup.quotientInfEquivProdNormalQuotient I V').symm
      (u : ↥(I ⊔ V') ⧸ V'.subgroupOf (I ⊔ V')))
  refine ⟨g, ?_, ?_⟩
  · have h1 : QuotientGroup.quotientInfEquivProdNormalQuotient I V' (g : I ⧸ V'.subgroupOf I) =
        (u : ↥(I ⊔ V') ⧸ V'.subgroupOf (I ⊔ V')) := by
      rw [hg]
      exact MulEquiv.apply_symm_apply _ _
    rw [quotientInfEquiv_mk] at h1
    have h3 := QuotientGroup.eq.1 h1
    rw [Subgroup.mem_subgroupOf] at h3
    simpa using h3
  · rw [extendAction_ρ, ← hg, extendLift_mk]

lemma extendAction_ρ_incl (g : I) :
    (extendAction I V' X hX).ρ ⟨(g : D), Subgroup.mem_sup_left g.2⟩ = X.ρ g := by
  rw [extendAction_ρ]
  have : (QuotientGroup.quotientInfEquivProdNormalQuotient I V').symm
      ((⟨(g : D), Subgroup.mem_sup_left g.2⟩ : ↥(I ⊔ V')) : ↥(I ⊔ V') ⧸ V'.subgroupOf (I ⊔ V')) =
      (g : I ⧸ V'.subgroupOf I) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [this, extendLift_mk]

lemma extendAction_ρ_of_mem {u : ↥(I ⊔ V')} (hu : (u : D) ∈ V') :
    (extendAction I V' X hX).ρ u = 1 := by
  rw [extendAction_ρ, (QuotientGroup.eq_one_iff u).2 (Subgroup.mem_subgroupOf.2 hu), map_one,
    map_one]
  rfl

lemma extendAction_isDiscrete [TopologicalSpace D] [IsTopologicalGroup D]
    (hV' : IsOpen (V' : Set D)) : IsDiscreteAction ↥(I ⊔ V') (extendAction I V' X hX) := by
  intro x
  refine isOpen_stab_of_le (H := V'.subgroupOf (I ⊔ V')) ?_ ?_
  · rw [Subgroup.coe_subgroupOf]
    exact hV'.preimage continuous_subtype_val
  · intro u hu
    change ((extendAction I V' X hX).ρ u).asHom.hom x = x
    rw [extendAction_ρ_of_mem I V' X hX (Subgroup.mem_subgroupOf.1 hu)]
    rfl

end Extend

section Step

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {I : Subgroup D}

/-- An `I`-stable additive subgroup of an `I`-module, as an `I`-module. -/
abbrev spanAction (B : Action AddCommGrpCat.{u} I) (N : Submodule ℤ B.V)
    (hNst : ∀ (g : I) (x : B.V), x ∈ N → (B.ρ g).asHom.hom x ∈ N) : Action AddCommGrpCat.{u} I :=
  subAction B N.toAddSubgroup hNst

omit [TopologicalSpace D] [IsTopologicalGroup D] in
lemma spanAction_ρ_eq_one (V' : Subgroup D) (B : Action AddCommGrpCat.{u} I)
    (N : Submodule ℤ B.V) (hNst : ∀ (g : I) (x : B.V), x ∈ N → (B.ρ g).asHom.hom x ∈ N)
    (hNtriv : ∀ k : I, (k : D) ∈ V' → ∀ x ∈ N, (B.ρ k).asHom.hom x = x) (k : I)
    (hk : (k : D) ∈ V') : (spanAction B N hNst).ρ k = 1 := by
  ext x
  exact Subtype.ext (hNtriv k hk x.1 x.2)

/-- **The one-step extension over the open subgroup `I ⊔ V'`.** If `N` is an `I`-stable
subgroup on which `I ∩ V'` acts trivially and `p` is `V'`-invariant on `S ∩ N`, then
injectivity of `res_{I ⊔ V'} J` gives an equivariant map on `N` agreeing with `p`
on `S ∩ N`. -/
theorem exists_equiv_on_span (J : DiscMod D) {V' : Subgroup D} [V'.Normal]
    (hV'o : IsOpen (V' : Set D)) (hJ : Injective ((resFunctor (I ⊔ V')).obj J))
    (B : Action AddCommGrpCat.{u} I) (p : B.V →ₗ.[ℤ] J.obj.V) (hp : IsEquivPMap B J.obj p)
    (N : Submodule ℤ B.V) (hNst : ∀ (g : I) (x : B.V), x ∈ N → (B.ρ g).asHom.hom x ∈ N)
    (hNtriv : ∀ k : I, (k : D) ∈ V' → ∀ x ∈ N, (B.ρ k).asHom.hom x = x)
    (hfix : ∀ x ∈ p.domain ⊓ N, ∀ d ∈ V', (J.obj.ρ d).asHom.hom (pmapVal p x) = pmapVal p x) :
    ∃ G : B.V →ₗ.[ℤ] J.obj.V, G.domain = N ∧ IsEquivPMap B J.obj G ∧
      ∀ x ∈ p.domain ⊓ N, pmapVal G x = pmapVal p x := by
  let X := spanAction B N hNst
  have hX := spanAction_ρ_eq_one V' B N hNst hNtriv
  let N' := extendAction I V' X hX
  let N'D : DiscMod ↥(I ⊔ V') := DiscMod.mk N' (extendAction_isDiscrete I V' X hX hV'o)
  let SN : AddSubgroup N'.V := p.domain.toAddSubgroup.comap N.toAddSubgroup.subtype
  have hSN : ∀ (u : ↥(I ⊔ V')) (x : N'.V), x ∈ SN → (N'.ρ u).asHom.hom x ∈ SN := by
    intro u x hx
    obtain ⟨g, -, hg⟩ := extendAction_exists I V' X hX u
    rw [hg]
    exact (hp g x.1 hx).1
  let A' := subAction N' SN hSN
  have hA' : IsDiscreteAction ↥(I ⊔ V') A' := fun x => by
    have h2 := N'D.isOpen_stab x.1
    convert h2 using 1
    ext u
    exact Subtype.ext_iff
  let A'D : DiscMod ↥(I ⊔ V') := DiscMod.mk A' hA'
  let ι' : A'D ⟶ N'D := DiscMod.homMk (subActionι N' SN hSN)
  have : Mono ι' := (DiscMod.ι _).mono_of_mono_map
    (mono_of_injective ((DiscMod.ι _).map ι') (fun a b h => Subtype.ext h))
  let fA : A'.V →+ J.obj.V :=
    { toFun := fun x => pmapVal p x.1.1
      map_zero' := pmapVal_zero p
      map_add' := fun x y => pmapVal_add p x.2 y.2 }
  let fH : A' ⟶ ((resFunctor (I ⊔ V')).obj J).obj :=
    { hom := AddCommGrpCat.ofHom fA
      comm := fun u => by
        ext x
        change pmapVal p ((N'.ρ u).asHom.hom x.1).1 = (J.obj.ρ (u : D)).asHom.hom (pmapVal p x.1.1)
        obtain ⟨g, hgu, hg⟩ := extendAction_exists I V' X hX u
        have hxS : (x.1.1 : B.V) ∈ p.domain ⊓ N := Submodule.mem_inf.2 ⟨x.2, x.1.2⟩
        have e1 : (J.obj.ρ (u : D)).asHom.hom (pmapVal p x.1.1) =
            (J.obj.ρ (g : D)).asHom.hom (pmapVal p x.1.1) := by
          rw [show (u : D) = (g : D) * ((g : D)⁻¹ * (u : D)) by group, rho_mul_apply,
            hfix _ hxS _ hgu]
        rw [e1, hg]
        exact (hp g _ x.2).2 }
  obtain ⟨g', hg'⟩ := hJ.factors (DiscMod.homMk fH) ι'
  let GL : N →ₗ[ℤ] J.obj.V :=
    { toFun := fun x => g'.hom.hom.hom x
      map_add' := fun x y => map_add g'.hom.hom.hom x y
      map_smul' := fun c x => map_zsmul g'.hom.hom.hom c x }
  let G : B.V →ₗ.[ℤ] J.obj.V := ⟨N, GL⟩
  refine ⟨G, rfl, ?_, ?_⟩
  · intro g x hx
    refine ⟨hNst g x hx, ?_⟩
    rw [pmapVal_of_mem G (hNst g x hx), pmapVal_of_mem G hx]
    have h1 : g'.hom.hom.hom ((N'.ρ ⟨(g : D), Subgroup.mem_sup_left g.2⟩).asHom.hom ⟨x, hx⟩) =
        (J.obj.ρ (g : D)).asHom.hom (g'.hom.hom.hom ⟨x, hx⟩) :=
      hom_ρ_apply g'.hom _ _
    rw [extendAction_ρ_incl] at h1
    exact h1
  · intro x hx
    rw [pmapVal_of_mem G (Submodule.mem_inf.1 hx).2]
    have h2 := congrArg (fun φ => φ.hom.hom.hom
      (⟨⟨x, (Submodule.mem_inf.1 hx).2⟩, (Submodule.mem_inf.1 hx).1⟩ : A'D.obj.V)) hg'
    exact h2

variable [CompactSpace D] [ZeroDimensionalSpace D]

/-- **One-step extension** (Serre I.2.2; NSW I.3): an equivariant partial map can be extended
equivariantly to contain any given element. -/
theorem exists_isEquivPMap_extend (J : DiscMod D)
    (hJ : ∀ U : Subgroup D, IsOpen (U : Set D) → Injective ((resFunctor U).obj J))
    (B : DiscMod I) (p : B.obj.V →ₗ.[ℤ] J.obj.V) (hp : IsEquivPMap B.obj J.obj p)
    (b : B.obj.V) : ∃ q, IsEquivPMap B.obj J.obj q ∧ p ≤ q ∧ b ∈ q.domain := by
  obtain ⟨V, hVn, hVo, hVb⟩ := exists_openNormal_fix B b
  have hst := orbitSpan_stable B.obj b
  have htriv := orbitSpan_triv B.obj b V hVn hVb
  have hfg := orbitSpan_fg B.obj b V hVo hVb
  obtain ⟨V', hV'n, hV'o, hV'V, hfix⟩ := exists_openNormal_fix_values J p (orbitSpan B.obj b) hfg
    V hVo
  have := hV'n
  obtain ⟨G, hGd, hGe, hGa⟩ := exists_equiv_on_span J hV'o
    (hJ _ (Subgroup.isOpen_mono le_sup_right hV'o)) B.obj p hp (orbitSpan B.obj b) hst
    (fun k hk x hx => htriv k (hV'V hk) x hx) hfix
  have hcompat : ∀ (x : p.domain) (y : G.domain), (x : B.obj.V) = y → p x = G y := by
    intro x y hxy
    have hyS : (y : B.obj.V) ∈ p.domain := hxy ▸ x.2
    have hyN : (y : B.obj.V) ∈ orbitSpan B.obj b := hGd ▸ y.2
    have e1 : p x = pmapVal p (x : B.obj.V) := (pmapVal_of_mem p x.2).symm
    have e2 : G y = pmapVal G (y : B.obj.V) := (pmapVal_of_mem G y.2).symm
    rw [e1, e2, hxy, hGa _ (Submodule.mem_inf.2 ⟨hyS, hyN⟩)]
  refine ⟨p.sup G hcompat, isEquivPMap_sup hp hGe hcompat, LinearPMap.left_le_sup _ _ _, ?_⟩
  have hb : b ∈ G.domain := by
    rw [hGd]
    exact mem_orbitSpan_self B.obj b
  exact (LinearPMap.right_le_sup p G hcompat).1 hb

/-- Restriction to an arbitrary subgroup `I` preserves injectivity of `J`, provided restriction
to every open subgroup does (Serre I.2.2–2.5; NSW I.3, I.5). -/
theorem injective_res_of_forall_open {J : DiscMod D}
    (hJ : ∀ U : Subgroup D, IsOpen (U : Set D) → Injective ((resFunctor U).obj J))
    (I : Subgroup D) : Injective ((resFunctor I).obj J) := by
  constructor
  intro A B f i hi
  have hinj : Function.Injective i.hom.hom.hom := injective_of_mono ((DiscMod.ι I).map i)
  obtain ⟨m, hm, hmext, hdom⟩ := exists_total_ext (B := B.obj) (M := J.obj)
    (fun a => i.hom.hom.hom a) (fun a => f.hom.hom.hom a)
    (basePMap i.hom.hom.hom hinj f.hom.hom.hom)
    (basePMap_isEquiv i.hom.hom.hom hinj f.hom.hom.hom (hom_ρ_apply i.hom)
      (hom_ρ_apply f.hom))
    (basePMap_ext i.hom.hom.hom hinj f.hom.hom.hom)
    (fun p hp b => exists_isEquivPMap_extend J hJ B p hp b)
  exact ⟨DiscMod.homMk (totalHom m hm hdom), DiscMod.hom_ext fun a => hmext a⟩

end Step

/-- **Restriction to any subgroup of a profinite group preserves injectives, given the case of
open subgroups** (Serre, *Galois Cohomology*, I.2.2–2.5; NSW I.3, I.5–I.6). Closedness of `I`
is not needed. -/
theorem resFunctor_injective_of_open {D : Type u} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D]
    (hopen : ∀ (U : Subgroup D), IsOpen (U : Set D) → ∀ (J : DiscMod D), Injective J →
      Injective ((resFunctor U).obj J))
    (I : Subgroup D) (J : DiscMod D) (hJ : Injective J) : Injective ((resFunctor I).obj J) :=
  injective_res_of_forall_open (fun U hU => hopen U hU J hJ) I

end ZInQ.Contrib.HochschildSerre
