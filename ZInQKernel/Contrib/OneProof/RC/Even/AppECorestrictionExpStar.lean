import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Corestriction, cup product with a logarithm, and the dual exponential

This file works with explicit cochains in degrees `0` and `1`.

Kato, Astérisque 295, §9.3, p. 187, defines the dual exponential as the composite
`H¹(K, V) → H¹(K, B⁰_dR ⊗ V) ≅← H⁰(K, B⁰_dR ⊗ V) = D⁰_dR(V)`, "where the middle isomorphism
is the product with the element log(χ_cyclo) ∈ H¹(K, ℤ_p)".

We prove an abstract form of the fact that this dual exponential commutes with corestriction
(on the left) and with the trace (sum over a transversal) on the invariants, and that twisting
by a character that is trivial on the subgroup turns that trace into the character-weighted sum.

Main results:
* `ExpStar.Transversal.corFun_mem_Z1`, `ExpStar.Transversal.corFun_mem_B1`,
  `ExpStar.Transversal.corH1`: corestriction on explicit cochains and on `H¹`;
* `ExpStar.Transversal.corFun_sub_mem_B1`, `ExpStar.Transversal.corH1_indep`: independence of
  the transversal;
* `ExpStar.Transversal.projection_formula`, `ExpStar.Transversal.corH1_cupH1`: the projection
  formula `cor (res ℓ ∪ y) = ℓ ∪ cor₀ y`;
* `ExpStar.Transversal.corH1_mapH1`: coefficient functoriality of corestriction;
* `ExpStar.Transversal.expStar_corH1`: the dual-exponential statement;
* `ExpStar.Twist.mem_H0_iff`, `ExpStar.Twist.cor0Fun_of`: twisting by a finite-order character;
* `ExpStar.Transversal.continuous_corFun`: continuity of corestricted cochains.
-/

universe u v w x

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Finset

section Defs

variable (G : Type u) [Group G] (W : Type v) [AddCommGroup W] [DistribMulAction G W]

/-- Degree-zero cohomology: the invariants `W^G`, as an additive subgroup of `W`. -/
def H0 : AddSubgroup W where
  carrier := {w | ∀ g : G, g • w = w}
  zero_mem' := by
    show ∀ g : G, g • (0 : W) = 0
    intro g
    exact smul_zero g
  add_mem' := by
    intro a b ha hb
    have ha' : ∀ g : G, g • a = a := ha
    have hb' : ∀ g : G, g • b = b := hb
    show ∀ g : G, g • (a + b) = a + b
    intro g
    rw [smul_add, ha' g, hb' g]
  neg_mem' := by
    intro a ha
    have ha' : ∀ g : G, g • a = a := ha
    show ∀ g : G, g • (-a) = -a
    intro g
    rw [smul_neg, ha' g]

theorem mem_H0 {w : W} : w ∈ H0 G W ↔ ∀ g : G, g • w = w := Iff.rfl

/-- Crossed homomorphisms `f (g h) = f g + g • f h`: the degree-one cocycles `Z¹(G, W)`. -/
def Z1 : AddSubgroup (G → W) where
  carrier := {f | ∀ g h : G, f (g * h) = f g + g • f h}
  zero_mem' := by
    show ∀ g h : G, (0 : G → W) (g * h) = (0 : G → W) g + g • (0 : G → W) h
    intro g h
    simp
  add_mem' := by
    intro a b ha hb
    have ha' : ∀ g h : G, a (g * h) = a g + g • a h := ha
    have hb' : ∀ g h : G, b (g * h) = b g + g • b h := hb
    show ∀ g h : G, (a + b) (g * h) = (a + b) g + g • (a + b) h
    intro g h
    simp only [Pi.add_apply, ha' g h, hb' g h, smul_add]
    abel
  neg_mem' := by
    intro a ha
    have ha' : ∀ g h : G, a (g * h) = a g + g • a h := ha
    show ∀ g h : G, (-a) (g * h) = (-a) g + g • (-a) h
    intro g h
    simp only [Pi.neg_apply, ha' g h, smul_neg, neg_add]

theorem mem_Z1 {f : G → W} : f ∈ Z1 G W ↔ ∀ g h : G, f (g * h) = f g + g • f h := Iff.rfl

/-- Principal crossed homomorphisms `g ↦ g • m - m`: the degree-one coboundaries `B¹(G, W)`. -/
def B1 : AddSubgroup (G → W) where
  carrier := {f | ∃ m : W, ∀ g : G, f g = g • m - m}
  zero_mem' := by
    show ∃ m : W, ∀ g : G, (0 : G → W) g = g • m - m
    exact ⟨0, fun g => by simp⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨m, hm⟩ : ∃ m : W, ∀ g : G, a g = g • m - m := ha
    obtain ⟨n, hn⟩ : ∃ m : W, ∀ g : G, b g = g • m - m := hb
    show ∃ m : W, ∀ g : G, (a + b) g = g • m - m
    exact ⟨m + n, fun g => by simp only [Pi.add_apply, hm g, hn g, smul_add]; abel⟩
  neg_mem' := by
    intro a ha
    obtain ⟨m, hm⟩ : ∃ m : W, ∀ g : G, a g = g • m - m := ha
    show ∃ m : W, ∀ g : G, (-a) g = g • m - m
    exact ⟨-m, fun g => by simp only [Pi.neg_apply, hm g, smul_neg]; abel⟩

theorem mem_B1 {f : G → W} : f ∈ B1 G W ↔ ∃ m : W, ∀ g : G, f g = g • m - m := Iff.rfl

/-- Every coboundary is a cocycle. -/
theorem B1_le_Z1 : B1 G W ≤ Z1 G W := by
  intro f hf
  obtain ⟨m, hm⟩ := (mem_B1 G W).1 hf
  refine (mem_Z1 G W).2 fun g h => ?_
  simp only [hm, mul_smul, smul_sub]
  abel

/-- Degree-one cohomology `H¹(G, W) = Z¹(G, W) ⧸ B¹(G, W)`. -/
abbrev H1 := Z1 G W ⧸ (B1 G W).addSubgroupOf (Z1 G W)

/-- The class of a cocycle in `H¹(G, W)`. -/
def H1.mk : Z1 G W →+ H1 G W := QuotientAddGroup.mk' _

theorem H1.mk_surjective : Function.Surjective (H1.mk G W) :=
  QuotientAddGroup.mk'_surjective _

/-- A cocycle has trivial class exactly when it is a coboundary. -/
theorem H1.mk_eq_zero_iff (f : Z1 G W) : H1.mk G W f = 0 ↔ (f : G → W) ∈ B1 G W := by
  rw [H1.mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf]

/-- Two cocycles have the same class exactly when they differ by a coboundary. -/
theorem H1.mk_eq_mk_iff (f f' : Z1 G W) :
    H1.mk G W f = H1.mk G W f' ↔ ((f : G → W) - f') ∈ B1 G W := by
  rw [← sub_eq_zero, ← map_sub, H1.mk_eq_zero_iff]
  rfl

end Defs

section Map

variable {A : Type u} [Group A] {B : Type w} [Group B]
  {V : Type v} [AddCommGroup V] [DistribMulAction A V]
  {W : Type x} [AddCommGroup W] [DistribMulAction B W]

/-- A map on cochains preserving cocycles and coboundaries induces a map on `H¹`. -/
def H1map (F : (A → V) →+ (B → W)) (hZ : ∀ f ∈ Z1 A V, F f ∈ Z1 B W)
    (hB : ∀ f ∈ B1 A V, F f ∈ B1 B W) : H1 A V →+ H1 B W :=
  QuotientAddGroup.map _ _ ((F.comp (Z1 A V).subtype).codRestrict (Z1 B W) fun f => hZ f f.2)
    (by
      intro f hf
      rw [AddSubgroup.mem_addSubgroupOf] at hf
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
      exact hB _ hf)

theorem H1map_mk (F : (A → V) →+ (B → W)) (hZ : ∀ f ∈ Z1 A V, F f ∈ Z1 B W)
    (hB : ∀ f ∈ B1 A V, F f ∈ B1 B W) (f : Z1 A V) :
    H1map F hZ hB (H1.mk A V f) = H1.mk B W ⟨F f, hZ f f.2⟩ := rfl

end Map

section Cup

variable {G : Type u} [Group G] {R : Type w} [CommRing R]
  {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Module R W] [SMulCommClass G R W]

/-- `ℓ : G → R` is a homomorphism to the additive group of `R`: `ℓ (g h) = ℓ g + ℓ h`. -/
def IsLogHom (ℓ : G → R) : Prop := ∀ g h : G, ℓ (g * h) = ℓ g + ℓ h

theorem IsLogHom.map_mul {ℓ : G → R} (hℓ : IsLogHom ℓ) (g h : G) : ℓ (g * h) = ℓ g + ℓ h :=
  hℓ g h

/-- The cup product cochain `g ↦ ℓ g • y`. -/
def cupFun (ℓ : G → R) (y : W) : G → W := fun g => ℓ g • y

/-- For invariant `y`, the cochain `g ↦ ℓ g • y` is a crossed homomorphism. -/
theorem cupFun_mem_Z1 {ℓ : G → R} (hℓ : IsLogHom ℓ) {y : W} (hy : y ∈ H0 G W) :
    cupFun ℓ y ∈ Z1 G W := by
  refine (mem_Z1 G W).2 fun g h => ?_
  simp only [cupFun]
  rw [hℓ.map_mul, add_smul, smul_comm g (ℓ h) y, (mem_H0 G W).1 hy g]

variable (W) in
/-- Cup product with `ℓ` on cocycles, `W^G → Z¹(G, W)`. -/
def cupZ1 {ℓ : G → R} (hℓ : IsLogHom ℓ) : H0 G W →+ Z1 G W where
  toFun y := ⟨cupFun ℓ (y : W), cupFun_mem_Z1 hℓ y.2⟩
  map_zero' := Subtype.ext (funext fun g => by simp [cupFun])
  map_add' a b := Subtype.ext (funext fun g => by simp [cupFun, smul_add])

variable (W) in
/-- Cup product with `ℓ`, `W^G → H¹(G, W)`. -/
def cupH1 {ℓ : G → R} (hℓ : IsLogHom ℓ) : H0 G W →+ H1 G W :=
  (H1.mk G W).comp (cupZ1 W hℓ)

theorem cupH1_apply {ℓ : G → R} (hℓ : IsLogHom ℓ) (y : H0 G W) :
    cupH1 W hℓ y = H1.mk G W ⟨cupFun ℓ (y : W), cupFun_mem_Z1 hℓ y.2⟩ := rfl

end Cup

section Res

variable {G : Type u} [Group G] (H : Subgroup G)
  {W : Type v} [AddCommGroup W] [DistribMulAction G W]

/-- Restriction of a function on `G` to the subgroup `H`. -/
def resFun {X : Type w} (f : G → X) : H → X := fun h => f h

/-- The restriction of an additive homomorphism `ℓ` is again one. -/
theorem IsLogHom.res {R : Type w} [CommRing R] {ℓ : G → R} (hℓ : IsLogHom ℓ) :
    IsLogHom (resFun H ℓ) := fun a b => hℓ a b

/-- Restriction preserves cocycles. -/
theorem resFun_mem_Z1 {f : G → W} (hf : f ∈ Z1 G W) : resFun H f ∈ Z1 H W :=
  fun a b => (mem_Z1 G W).1 hf a b

/-- Restriction preserves coboundaries. -/
theorem resFun_mem_B1 {f : G → W} (hf : f ∈ B1 G W) : resFun H f ∈ B1 H W := by
  obtain ⟨m, hm⟩ := (mem_B1 G W).1 hf
  exact ⟨m, fun a => hm a⟩

/-- Restriction on cochains as an additive map. -/
def resHom : (G → W) →+ (H → W) where
  toFun := resFun H
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction `H¹(G, W) → H¹(H, W)`. -/
def resH1 : H1 G W →+ H1 H W :=
  H1map (resHom H) (fun _ hf => resFun_mem_Z1 H hf) (fun _ hf => resFun_mem_B1 H hf)

/-- `G`-invariants are `H`-invariants. -/
theorem H0_le_res {y : W} (hy : y ∈ H0 G W) : y ∈ H0 H W := fun a => (mem_H0 G W).1 hy a

omit [DistribMulAction G W] in
/-- Restriction of the cup product is the cup product with the restricted `ℓ`. -/
theorem resFun_cupFun {R : Type w} [CommRing R] [Module R W] (ℓ : G → R) (y : W) :
    resFun H (cupFun ℓ y) = cupFun (resFun H ℓ) y := rfl

end Res

section Equivariant

variable (G : Type u) [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {W : Type w} [AddCommGroup W] [DistribMulAction G W]

/-- `φ` is `G`-equivariant. -/
def IsEquivariant (φ : V →+ W) : Prop := ∀ (g : G) (v : V), φ (g • v) = g • φ v

variable {G}

theorem IsEquivariant.res {φ : V →+ W} (hφ : IsEquivariant G φ) (H : Subgroup G) :
    IsEquivariant H φ := fun a v => hφ a v

/-- Push-forward of cochains along `φ`. -/
def mapHom (φ : V →+ W) : (G → V) →+ (G → W) := φ.compLeft G

omit [Group G] [DistribMulAction G V] [DistribMulAction G W] in
theorem mapHom_apply (φ : V →+ W) (f : G → V) (g : G) : mapHom φ f g = φ (f g) := rfl

theorem mapHom_mem_Z1 {φ : V →+ W} (hφ : IsEquivariant G φ) {f : G → V} (hf : f ∈ Z1 G V) :
    mapHom φ f ∈ Z1 G W := by
  refine (mem_Z1 G W).2 fun g h => ?_
  simp only [mapHom_apply, (mem_Z1 G V).1 hf g h, map_add, hφ g]

theorem mapHom_mem_B1 {φ : V →+ W} (hφ : IsEquivariant G φ) {f : G → V} (hf : f ∈ B1 G V) :
    mapHom φ f ∈ B1 G W := by
  obtain ⟨m, hm⟩ := (mem_B1 G V).1 hf
  exact ⟨φ m, fun g => by simp only [mapHom_apply, hm g, map_sub, hφ g]⟩

/-- Coefficient map `φ_* : H¹(G, V) → H¹(G, W)`. -/
def mapH1 {φ : V →+ W} (hφ : IsEquivariant G φ) : H1 G V →+ H1 G W :=
  H1map (mapHom φ) (fun _ hf => mapHom_mem_Z1 hφ hf) (fun _ hf => mapHom_mem_B1 hφ hf)

end Equivariant

section Transversal

/-- A left transversal of `G ⧸ H`: a section `s` of the projection `G → G ⧸ H`, so that
`G` is the disjoint union of the cosets `s q • H`. -/
structure Transversal {G : Type u} [Group G] (H : Subgroup G) where
  /-- The chosen representative of each left coset. -/
  s : G ⧸ H → G
  /-- `s q` represents `q`. -/
  mk_s : ∀ q : G ⧸ H, ((s q : G) : G ⧸ H) = q

variable {G : Type u} [Group G] {H : Subgroup G}

/-- Left transversals exist. -/
noncomputable def Transversal.ofOut (H : Subgroup G) : Transversal H :=
  ⟨fun q => Quotient.out q, fun q => QuotientGroup.out_eq' q⟩

namespace Transversal

variable (T : Transversal H)

/-- For `g ∈ G`, `g • s q = s (g • q) • h` with `h = s (g • q)⁻¹ g s q ∈ H`. -/
theorem mem (g : G) (q : G ⧸ H) : (T.s (g • q))⁻¹ * g * T.s q ∈ H := by
  have h1 : ((T.s (g • q) : G) : G ⧸ H) = ((g * T.s q : G) : G ⧸ H) := by
    rw [T.mk_s, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, T.mk_s]
  rw [mul_assoc]
  exact QuotientGroup.eq.mp h1

/-- The element `h_q(g) = s (g • q)⁻¹ g s q` of `H`. -/
def hc (g : G) (q : G ⧸ H) : H := ⟨_, T.mem g q⟩

theorem coe_hc (g : G) (q : G ⧸ H) : (T.hc g q : G) = (T.s (g • q))⁻¹ * g * T.s q := rfl

theorem s_mul_hc (g : G) (q : G ⧸ H) : T.s (g • q) * (T.hc g q : G) = g * T.s q := by
  rw [coe_hc]
  group

theorem hc_mul (g₁ g₂ : G) (q : G ⧸ H) :
    T.hc (g₁ * g₂) q = T.hc g₁ (g₂ • q) * T.hc g₂ q := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_hc, coe_hc, coe_hc, mul_smul]
  group

/-- Two transversals differ by elements of `H`. -/
theorem inv_mul_mem (T' : Transversal H) (q : G ⧸ H) : (T.s q)⁻¹ * T'.s q ∈ H :=
  QuotientGroup.eq.mp (by rw [T.mk_s, T'.mk_s])

variable {W : Type v} [AddCommGroup W] [DistribMulAction G W]

theorem smul_s_eq {y : W} (hy : y ∈ H0 H W) (g : G) (q : G ⧸ H) :
    (g * T.s q) • y = T.s (g • q) • y := by
  rw [← T.s_mul_hc, mul_smul, ← Subgroup.smul_def, (mem_H0 H W).1 hy]

variable [Fintype (G ⧸ H)]

theorem sum_reindex {M : Type w} [AddCommMonoid M] (g : G) (F : G ⧸ H → M) :
    ∑ q, F (g • q) = ∑ q, F q :=
  Equiv.sum_comp (MulAction.toPerm g) F

/-- Corestriction on cochains: `(cor f)(g) = ∑_q s (g • q) • f (h_q(g))`. -/
def corFun (f : H → W) : G → W := fun g => ∑ q, T.s (g • q) • f (T.hc g q)

/-- Corestriction on cochains as an additive map. -/
def corHom : (H → W) →+ (G → W) where
  toFun := T.corFun
  map_zero' := funext fun g => by simp [corFun]
  map_add' a b := funext fun g => by simp [corFun, smul_add, sum_add_distrib]

/-- Item 4(a): corestriction sends `Z¹(H, W)` to `Z¹(G, W)`. -/
theorem corFun_mem_Z1 {f : H → W} (hf : f ∈ Z1 H W) : T.corFun f ∈ Z1 G W := by
  have hf' : ∀ a b : H, f (a * b) = f a + a • f b := hf
  refine (mem_Z1 G W).2 fun g₁ g₂ => ?_
  have key : ∀ q, T.s ((g₁ * g₂) • q) • f (T.hc (g₁ * g₂) q) =
      T.s (g₁ • (g₂ • q)) • f (T.hc g₁ (g₂ • q)) + g₁ • (T.s (g₂ • q) • f (T.hc g₂ q)) := by
    intro q
    rw [T.hc_mul, hf', smul_add, Subgroup.smul_def, ← mul_smul (T.s ((g₁ * g₂) • q)),
      mul_smul g₁ g₂ q, T.s_mul_hc, mul_smul g₁]
  simp only [corFun]
  rw [sum_congr rfl fun q _ => key q, sum_add_distrib, smul_sum]
  congr 1
  exact sum_reindex g₂ (fun q => T.s (g₁ • q) • f (T.hc g₁ q))

/-- Item 4(b): corestriction sends `B¹(H, W)` to `B¹(G, W)`: the corestriction of
`h ↦ h • m - m` is the coboundary of `∑_q s q • m`. -/
theorem corFun_mem_B1 {f : H → W} (hf : f ∈ B1 H W) : T.corFun f ∈ B1 G W := by
  obtain ⟨m, hm⟩ := (mem_B1 H W).1 hf
  refine ⟨∑ q, T.s q • m, fun g => ?_⟩
  have e : ∀ q, T.s (g • q) • ((T.hc g q : G) • m) = g • T.s q • m := fun q => by
    rw [← mul_smul, T.s_mul_hc, mul_smul]
  simp only [corFun, hm, smul_sub, Subgroup.smul_def, sum_sub_distrib, smul_sum, e]
  congr 1
  exact sum_reindex g (fun q => T.s q • m)

/-- Item 4(c): corestriction `H¹(H, W) → H¹(G, W)` attached to a transversal. -/
def corH1 : H1 H W →+ H1 G W :=
  H1map T.corHom (fun _ hf => T.corFun_mem_Z1 hf) (fun _ hf => T.corFun_mem_B1 hf)

theorem corH1_mk (f : Z1 H W) :
    T.corH1 (H1.mk H W f) = H1.mk G W ⟨T.corFun f, T.corFun_mem_Z1 f.2⟩ := rfl

/-- Degree-zero corestriction (the trace) `y ↦ ∑_q s q • y`. -/
def cor0Fun (y : W) : W := ∑ q, T.s q • y

/-- Item 3: the trace of an `H`-invariant vector is `G`-invariant. -/
theorem cor0Fun_mem_H0 {y : W} (hy : y ∈ H0 H W) : T.cor0Fun y ∈ H0 G W := by
  refine (mem_H0 G W).2 fun g => ?_
  simp only [cor0Fun, smul_sum, ← mul_smul, T.smul_s_eq hy]
  exact sum_reindex g (fun q => T.s q • y)

/-- Item 3: on `H`-invariants, the trace does not depend on the transversal. -/
theorem cor0Fun_indep (T' : Transversal H) {y : W} (hy : y ∈ H0 H W) :
    T.cor0Fun y = T'.cor0Fun y := by
  refine sum_congr rfl fun q _ => ?_
  have e : T'.s q = T.s q * ((⟨_, T.inv_mul_mem T' q⟩ : H) : G) := by
    simp
  rw [e, mul_smul, ← Subgroup.smul_def, (mem_H0 H W).1 hy]

/-- Degree-zero corestriction `W^H → W^G`. -/
def cor0Hom : H0 H W →+ H0 G W where
  toFun y := ⟨T.cor0Fun (y : W), T.cor0Fun_mem_H0 y.2⟩
  map_zero' := Subtype.ext (by simp [cor0Fun])
  map_add' a b := Subtype.ext (by simp [cor0Fun, smul_add, sum_add_distrib])

theorem coe_cor0Hom (y : H0 H W) : (T.cor0Hom y : W) = T.cor0Fun (y : W) := rfl

/-- Item 4(d): for a cocycle, changing the transversal changes the corestricted cochain by a
coboundary. -/
theorem corFun_sub_mem_B1 (T' : Transversal H) {f : H → W} (hf : f ∈ Z1 H W) :
    T'.corFun f - T.corFun f ∈ B1 G W := by
  have hf' : ∀ a b : H, f (a * b) = f a + a • f b := hf
  have f1 : f 1 = 0 := by
    have := hf' 1 1
    rw [mul_one, one_smul] at this
    simpa using this
  have finv : ∀ a : H, a • f a⁻¹ = -f a := by
    intro a
    have := hf' a a⁻¹
    rw [mul_inv_cancel, f1] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  let K : G ⧸ H → H := fun q => ⟨_, T.inv_mul_mem T' q⟩
  have hK : ∀ q, T'.s q = T.s q * (K q : G) := fun q => by simp [K]
  refine ⟨∑ q, T.s q • f (K q), fun g => ?_⟩
  have hc' : ∀ q, T'.hc g q = (K (g • q))⁻¹ * T.hc g q * K q := by
    intro q
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_hc, hK, mul_inv_rev]
    group
  have term : ∀ q, T'.s (g • q) • f (T'.hc g q) =
      T.s (g • q) • f (T.hc g q) + g • (T.s q • f (K q)) - T.s (g • q) • f (K (g • q)) := by
    intro q
    rw [hc', hf', hf', hK, mul_smul (T.s (g • q)), ← Subgroup.smul_def (K (g • q))]
    simp only [smul_add, finv, smul_inv_smul, smul_neg]
    rw [← mul_smul (K (g • q)), mul_inv_cancel_left, Subgroup.smul_def (T.hc g q) (f (K q)),
      ← mul_smul (T.s (g • q)), T.s_mul_hc, mul_smul g]
    abel
  simp only [Pi.sub_apply, corFun]
  have e : ∑ q, T.s (g • q) • f (K (g • q)) = ∑ q, T.s q • f (K q) :=
    sum_reindex g (fun q => T.s q • f (K q))
  rw [sum_congr rfl fun q _ => term q, sum_sub_distrib, sum_add_distrib, ← smul_sum, e]
  abel

/-- Item 4(d): the corestriction on `H¹` does not depend on the transversal. -/
theorem corH1_indep (T' : Transversal H) : T.corH1 (W := W) = T'.corH1 := by
  ext f
  show T.corH1 (H1.mk H W f) = T'.corH1 (H1.mk H W f)
  rw [corH1_mk, corH1_mk, H1.mk_eq_mk_iff]
  have := T.corFun_sub_mem_B1 T' f.2
  have h2 := neg_mem this
  simpa using h2

section Proj

variable {R : Type w} [CommRing R] [Module R W] [SMulCommClass G R W]

/-- Item 5 (projection formula): for `y ∈ W^H`, `cor (res ℓ ∪ y) - ℓ ∪ cor₀ y` is the
coboundary of `∑_q ℓ (s q) • s q • y`. -/
theorem projection_formula {ℓ : G → R} (hℓ : IsLogHom ℓ) {y : W} (hy : y ∈ H0 H W) :
    T.corFun (cupFun (resFun H ℓ) y) - cupFun ℓ (T.cor0Fun y) ∈ B1 G W := by
  refine ⟨∑ q, ℓ (T.s q) • T.s q • y, fun g => ?_⟩
  have hl : ∀ q, ℓ (T.hc g q) = ℓ g + ℓ (T.s q) - ℓ (T.s (g • q)) := by
    intro q
    have := hℓ.map_mul (T.s (g • q)) (T.hc g q)
    rw [T.s_mul_hc, hℓ.map_mul] at this
    linear_combination -this
  have hs : ∀ q, T.s (g • q) • y = g • T.s q • y := fun q => by
    rw [← mul_smul, T.smul_s_eq hy]
  have term : ∀ q, T.s (g • q) • (ℓ (T.hc g q) • y) =
      ℓ g • (T.s (g • q) • y) + g • (ℓ (T.s q) • T.s q • y)
        - ℓ (T.s (g • q)) • T.s (g • q) • y := by
    intro q
    rw [smul_comm (T.s (g • q)) (ℓ _) y, hl, sub_smul, add_smul, hs q,
      smul_comm g (ℓ (T.s q))]
  simp only [Pi.sub_apply, corFun, cupFun, resFun, cor0Fun]
  have e1 : ∑ q, T.s (g • q) • y = ∑ q, T.s q • y := sum_reindex g (fun q => T.s q • y)
  have e2 : ∑ q, ℓ (T.s (g • q)) • T.s (g • q) • y = ∑ q, ℓ (T.s q) • T.s q • y :=
    sum_reindex g (fun q => ℓ (T.s q) • T.s q • y)
  rw [sum_congr rfl fun q _ => term q, sum_sub_distrib, sum_add_distrib, ← smul_sum,
    ← smul_sum, e1, e2]
  abel

/-- Item 5 on cohomology: `cor₁ (res ℓ ∪ y) = ℓ ∪ cor₀ y` in `H¹(G, W)`. -/
theorem corH1_cupH1 {ℓ : G → R} (hℓ : IsLogHom ℓ) (y : H0 H W) :
    T.corH1 (cupH1 W (hℓ.res H) y) = cupH1 W hℓ (T.cor0Hom y) := by
  rw [cupH1_apply, corH1_mk, cupH1_apply, H1.mk_eq_mk_iff]
  exact T.projection_formula hℓ y.2

end Proj

section Functoriality

variable {V : Type x} [AddCommGroup V] [DistribMulAction G V]

/-- Item 6: corestriction commutes with an equivariant coefficient map on cochains. -/
theorem corFun_mapHom {φ : V →+ W} (hφ : IsEquivariant G φ) (f : H → V) :
    T.corFun (mapHom φ f) = mapHom φ (T.corFun f) := by
  funext g
  simp only [corFun, mapHom_apply, map_sum]
  exact sum_congr rfl fun q _ => (hφ _ _).symm

/-- Item 6 on cohomology: `cor₁ ∘ φ_* = φ_* ∘ cor₁`. -/
theorem corH1_mapH1 {φ : V →+ W} (hφ : IsEquivariant G φ) (x : H1 H V) :
    T.corH1 (mapH1 (hφ.res H) x) = mapH1 hφ (T.corH1 x) := by
  obtain ⟨f, rfl⟩ := H1.mk_surjective H V x
  exact congrArg (H1.mk G W) (Subtype.ext (T.corFun_mapHom hφ f))

end Functoriality

end Transversal

end Transversal

section ExpStar

variable {R : Type w} [CommRing R]

/-- The abstract dual exponential `exp* = (cup ℓ)⁻¹ ∘ ι_* : H¹(G, V) → W^G`, defined when cup
product with `ℓ` is a bijection `W^G → H¹(G, W)`. This mirrors Kato's definition of the dual
exponential as the composite `H¹(K, V) → H¹(K, B⁰_dR ⊗ V) ≅← H⁰(K, B⁰_dR ⊗ V)`, "where the
middle isomorphism is the product with the element log(χ_cyclo) ∈ H¹(K, ℤ_p)". -/
noncomputable def expStar {G : Type u} [Group G] {V : Type x} [AddCommGroup V]
    [DistribMulAction G V] {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Module R W]
    [SMulCommClass G R W] {ℓ : G → R} (hℓ : IsLogHom ℓ)
    (hbij : Function.Bijective (cupH1 W hℓ)) {ι : V →+ W} (hι : IsEquivariant G ι) :
    H1 G V → H0 G W :=
  fun x => (Equiv.ofBijective _ hbij).symm (mapH1 hι x)

theorem cupH1_expStar {G : Type u} [Group G] {V : Type x} [AddCommGroup V]
    [DistribMulAction G V] {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Module R W]
    [SMulCommClass G R W] {ℓ : G → R} (hℓ : IsLogHom ℓ)
    (hbij : Function.Bijective (cupH1 W hℓ)) {ι : V →+ W} (hι : IsEquivariant G ι)
    (x : H1 G V) : cupH1 W hℓ (expStar hℓ hbij hι x) = mapH1 hι x :=
  Equiv.ofBijective_apply_symm_apply _ hbij _

variable {G : Type u} [Group G] {H : Subgroup G} [Fintype (G ⧸ H)]
  {V : Type x} [AddCommGroup V] [DistribMulAction G V]
  {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Module R W] [SMulCommClass G R W]

/-- Item 7 (the dual-exponential statement): if cup product with `ℓ` is bijective
`W^G → H¹(G, W)` and cup product with `res ℓ` is bijective `W^H → H¹(H, W)`, then for every
`x ∈ H¹(H, V)` one has `exp*_G (cor₁ x) = cor₀ (exp*_H x)`: the dual exponential commutes with
corestriction, which on the invariants side is the trace `y ↦ ∑_q s q • y`. -/
theorem Transversal.expStar_corH1 (T : Transversal H) {ℓ : G → R} (hℓ : IsLogHom ℓ)
    (hbij : Function.Bijective (cupH1 W hℓ))
    (hbij' : Function.Bijective (cupH1 W (hℓ.res H)))
    {ι : V →+ W} (hι : IsEquivariant G ι) (x : H1 H V) :
    expStar hℓ hbij hι (T.corH1 x) = T.cor0Hom (expStar (hℓ.res H) hbij' (hι.res H) x) := by
  apply hbij.1
  rw [cupH1_expStar, ← T.corH1_cupH1 hℓ, cupH1_expStar, T.corH1_mapH1]

/-- Item 7, stated with `G ⧸ H` finite through `H.FiniteIndex` and with the corestriction and
trace taken along any transversal. -/
theorem Transversal.expStar_corH1_of_finiteIndex {G : Type u} [Group G] {H : Subgroup G}
    [H.FiniteIndex] {V : Type x} [AddCommGroup V] [DistribMulAction G V]
    {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Module R W] [SMulCommClass G R W]
    (T : Transversal H) {ℓ : G → R} (hℓ : IsLogHom ℓ)
    (hbij : Function.Bijective (cupH1 W hℓ))
    (hbij' : Function.Bijective (cupH1 W (hℓ.res H)))
    {ι : V →+ W} (hι : IsEquivariant G ι) (x : H1 H V) :
    letI _inst : Fintype (G ⧸ H) := Fintype.ofFinite _
    expStar hℓ hbij hι (T.corH1 x) = T.cor0Hom (expStar (hℓ.res H) hbij' (hι.res H) x) := by
  let _inst : Fintype (G ⧸ H) := Fintype.ofFinite _
  exact T.expStar_corH1 hℓ hbij hbij' hι x

end ExpStar

section Twist

variable {G : Type u} [Group G] {R : Type w} [CommRing R]

/-- The twist `W(χ)`: a type synonym for `W` on which `g` acts by `χ g • (g • -)`. -/
def Twist (_χ : G →* Rˣ) (W : Type v) : Type v := W

namespace Twist

variable (χ : G →* Rˣ) (W : Type v) [AddCommGroup W] [DistribMulAction G W] [Module R W]
  [SMulCommClass G R W]

instance instAddCommGroup : AddCommGroup (Twist χ W) := inferInstanceAs (AddCommGroup W)

instance instModule : Module R (Twist χ W) := inferInstanceAs (Module R W)

/-- The identity map `W → W(χ)`. -/
def of : W ≃+ Twist χ W := AddEquiv.refl W

/-- The twisted action `g • w = χ g • (g • w)`. -/
instance instDistribMulAction : DistribMulAction G (Twist χ W) where
  smul g w := of χ W (((χ g : Rˣ) : R) • g • (of χ W).symm w)
  one_smul w := by
    show of χ W (((χ 1 : Rˣ) : R) • (1 : G) • (of χ W).symm w) = w
    rw [map_one, Units.val_one, one_smul, one_smul, AddEquiv.apply_symm_apply]
  mul_smul g h w := by
    show of χ W (((χ (g * h) : Rˣ) : R) • (g * h) • (of χ W).symm w) =
      of χ W (((χ g : Rˣ) : R) • g • (of χ W).symm
        (of χ W (((χ h : Rˣ) : R) • h • (of χ W).symm w)))
    rw [AddEquiv.symm_apply_apply, map_mul, Units.val_mul, mul_smul g h, smul_comm g ((χ h : R)),
      mul_smul ((χ g : Rˣ) : R)]
  smul_zero g := by
    show of χ W (((χ g : Rˣ) : R) • g • (of χ W).symm 0) = 0
    rw [map_zero, smul_zero, smul_zero, map_zero]
  smul_add g a b := by
    show of χ W (((χ g : Rˣ) : R) • g • (of χ W).symm (a + b)) =
      of χ W (((χ g : Rˣ) : R) • g • (of χ W).symm a) +
        of χ W (((χ g : Rˣ) : R) • g • (of χ W).symm b)
    rw [map_add, smul_add, smul_add, map_add]

theorem smul_of (g : G) (w : W) :
    g • of χ W w = of χ W (((χ g : Rˣ) : R) • g • w) := rfl

instance instSMulCommClass : SMulCommClass G R (Twist χ W) where
  smul_comm g r w := by
    show (((χ g : Rˣ) : R) • g • (r • (of χ W).symm w) : W) =
      r • (((χ g : Rˣ) : R) • g • (of χ W).symm w)
    rw [smul_comm g r, smul_comm ((χ g : Rˣ) : R) r]

variable {χ W}

/-- Item 8: if `χ` is trivial on `H`, then `W(χ)^H = W^H`. -/
theorem mem_H0_iff {H : Subgroup G} (hχ : ∀ h ∈ H, χ h = 1) (w : W) :
    of χ W w ∈ H0 H (Twist χ W) ↔ w ∈ H0 H W := by
  rw [mem_H0, mem_H0]
  refine forall_congr' fun h => ?_
  rw [Subgroup.smul_def, Subgroup.smul_def, smul_of, hχ h h.2, Units.val_one, one_smul]
  exact (of χ W).injective.eq_iff

/-- Item 8: if `χ` is trivial on `H`, the twisted invariants are the image of `W^H`. -/
theorem H0_eq_map {H : Subgroup G} (hχ : ∀ h ∈ H, χ h = 1) :
    H0 H (Twist χ W) = (H0 H W).map (of χ W).toAddMonoidHom := by
  ext w
  rw [AddSubgroup.mem_map]
  constructor
  · intro hw
    refine ⟨(of χ W).symm w, ?_, (of χ W).apply_symm_apply w⟩
    rw [← mem_H0_iff hχ, AddEquiv.apply_symm_apply]
    exact hw
  · rintro ⟨v, hv, rfl⟩
    exact (mem_H0_iff hχ v).2 hv

/-- Item 8: for the twist `W(χ)`, the trace is the `χ`-weighted sum
`y ↦ ∑_q χ (s q) • (s q • y)`. -/
theorem cor0Fun_of {H : Subgroup G} [Fintype (G ⧸ H)] (T : Transversal H) (y : W) :
    T.cor0Fun (of χ W y) = of χ W (∑ q, ((χ (T.s q) : Rˣ) : R) • T.s q • y) := by
  rw [Transversal.cor0Fun, map_sum]
  rfl

end Twist

end Twist

section Continuity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  [Fintype (G ⧸ H)] {W : Type v} [AddCommGroup W] [DistribMulAction G W] [TopologicalSpace W]
  [ContinuousAdd W] [ContinuousConstSMul G W]

/-- Item 9: if `H` is open in `G` and `f : H → W` is continuous, then the corestricted cochain
`cor f : G → W` is continuous. -/
theorem Transversal.continuous_corFun (T : Transversal H) (hH : IsOpen (H : Set G))
    {f : H → W} (hf : Continuous f) : Continuous (T.corFun f) := by
  refine continuous_finsetSum _ fun q _ => ?_
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  -- near `g₀`, the coset `g • q` is constant
  have hU : ∀ᶠ g in nhds g₀, g • q = g₀ • q := by
    have hopen : IsOpen {g : G | (g₀ * T.s q)⁻¹ * (g * T.s q) ∈ H} :=
      hH.preimage ((continuous_const.mul (continuous_id.mul continuous_const)))
    have hmem : g₀ ∈ {g : G | (g₀ * T.s q)⁻¹ * (g * T.s q) ∈ H} := by
      simp only [Set.mem_ofPred_eq, inv_mul_cancel]
      exact H.one_mem
    filter_upwards [hopen.mem_nhds hmem] with g hg
    have e := QuotientGroup.eq.mpr hg
    rw [← smul_eq_mul, ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
      ← MulAction.Quotient.smul_mk, T.mk_s] at e
    exact e.symm
  have hcont : ContinuousAt (fun g => T.hc g q) g₀ := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have h1 : (fun g : G => (T.s (g₀ • q))⁻¹ * g * T.s q) =ᶠ[nhds g₀]
        (Subtype.val ∘ fun g => T.hc g q) := by
      filter_upwards [hU] with g hg
      simp only [Function.comp_apply, coe_hc, hg]
    exact ContinuousAt.congr
      ((continuous_const.mul continuous_id).mul continuous_const).continuousAt h1
  have h2 : (fun g : G => T.s (g₀ • q) • f (T.hc g q)) =ᶠ[nhds g₀]
      (fun g => T.s (g • q) • f (T.hc g q)) := by
    filter_upwards [hU] with g hg
    rw [hg]
  exact ContinuousAt.congr
    ((continuous_const_smul (T.s (g₀ • q))).continuousAt.comp (hf.continuousAt.comp hcont)) h2

end Continuity

end ZInQ.Manuscript.RC.Even.ExpStar
