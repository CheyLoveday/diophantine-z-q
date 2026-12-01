import Mathlib

/-!
# Inverse limits over `ℕ` for the top-degree descent

This file collects elementary facts about sequential inverse limits of additive commutative
groups, used in the top-degree step of the Iwasawa descent.

For a family `X : ℕ → Type*` of additive commutative groups with transition maps
`t n : X (n+1) →+ X n` we define the inverse limit `invLim X t` as the additive subgroup of
compatible elements of `∀ n, X n`, and for a compatible family of maps `s n : X n →+ Y n`
the induced map `invLimMap s hs : invLim X t →+ invLim Y u`.

Main results:

* `invLimMap_surjective`: levelwise surjective maps between inverse systems of *finite*
  groups induce a surjection on inverse limits (Mittag-Leffler / König's lemma).
* `invLimMap_ker`: the kernel of the induced map is computed levelwise.
* `invLimQuotEquiv`, `invLimQuotEquivOfLevel`: the resulting isomorphism of the quotient of
  the inverse limit by the levelwise kernel ("closed augmentation submodule") with the target
  inverse limit.
* `invLim_finite_of_card_le`: an inverse limit of finite groups of uniformly bounded order is
  finite, with the same bound.
* `addTorsion_finite`: a group containing a finite-index subgroup which embeds into a
  torsion-free group has finite torsion, of order at most the index. This consumes the
  statement (Milne, *Arithmetic Duality Theorems*, I Lemma 3.3) that the relevant group has an
  open subgroup of finite index isomorphic to `R ^ dim(A)`; see `addTorsion_finite_of_equiv_pi`.
-/

universe u₁ u₂ u₃ u₄

namespace ZInQ.Contrib.TopDegreeDescent

open CategoryTheory

section InverseLimit

/-- The inverse limit of a sequential inverse system `(X n, t n : X (n+1) →+ X n)` of additive
commutative groups: the additive subgroup of `∀ n, X n` consisting of the compatible families,
i.e. those `x` with `t n (x (n+1)) = x n` for all `n`. -/
def invLim (X : ℕ → Type u₁) [∀ n, AddCommGroup (X n)] (t : ∀ n, X (n + 1) →+ X n) :
    AddSubgroup (∀ n, X n) where
  carrier := {x | ∀ n, t n (x (n + 1)) = x n}
  zero_mem' := by
    intro n
    simp
  add_mem' := by
    intro a b ha hb n
    simp only [Set.mem_ofPred_eq] at ha hb
    simp [ha n, hb n]
  neg_mem' := by
    intro a ha n
    simp only [Set.mem_ofPred_eq] at ha
    simp [ha n]

variable {X : ℕ → Type u₁} [∀ n, AddCommGroup (X n)] {t : ∀ n, X (n + 1) →+ X n}
variable {Y : ℕ → Type u₂} [∀ n, AddCommGroup (Y n)] {u : ∀ n, Y (n + 1) →+ Y n}

theorem mem_invLim {x : ∀ n, X n} : x ∈ invLim X t ↔ ∀ n, t n (x (n + 1)) = x n :=
  Iff.rfl

/-- Compatibility of an element of the inverse limit with the transition maps. -/
theorem invLim_compat (x : invLim X t) (n : ℕ) :
    t n ((x : ∀ n, X n) (n + 1)) = (x : ∀ n, X n) n :=
  x.2 n

/-- Two elements of the inverse limit that differ at level `m` differ at every level `k ≥ m`,
because the transition maps are functions. -/
theorem invLim_ne_of_le {x y : invLim X t} {m k : ℕ} (hmk : m ≤ k)
    (h : (x : ∀ n, X n) m ≠ (y : ∀ n, X n) m) : (x : ∀ n, X n) k ≠ (y : ∀ n, X n) k := by
  induction k, hmk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    intro hk
    apply ih
    rw [← invLim_compat x k, ← invLim_compat y k, hk]

/-- The map of inverse limits induced by a compatible family of homomorphisms
`s n : X n →+ Y n`, i.e. one with `u n ∘ s (n+1) = s n ∘ t n`; it acts componentwise. -/
def invLimMap (s : ∀ n, X n →+ Y n) (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x)) :
    invLim X t →+ invLim Y u where
  toFun x := ⟨fun n => s n ((x : ∀ n, X n) n), fun n => by
    simp only
    rw [hs, invLim_compat x n]⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    simp
  map_add' := by
    intro a b
    apply Subtype.ext
    funext n
    simp

@[simp]
theorem invLimMap_apply_coe (s : ∀ n, X n →+ Y n)
    (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x)) (x : invLim X t) (n : ℕ) :
    ((invLimMap s hs x : invLim Y u) : ∀ n, Y n) n = s n ((x : ∀ n, X n) n) :=
  rfl

/-- **Mittag-Leffler for finite groups.** If each `s n : X n →+ Y n` is surjective and each
`X n` is finite, then the induced map of inverse limits is surjective. The fibres of the
`s n` over a compatible family `y` form an inverse system of nonempty finite sets, which has
a section by König's lemma. -/
theorem invLimMap_surjective (s : ∀ n, X n →+ Y n)
    (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x))
    (hsurj : ∀ n, Function.Surjective (s n)) (hfin : ∀ n, Finite (X n)) :
    Function.Surjective (invLimMap s hs) := by
  intro y
  let F : ℕ → Type u₁ := fun n => {a : X n // s n a = (y : ∀ n, Y n) n}
  let φ : ∀ n, F (n + 1) → F n := fun n a =>
    ⟨t n a.1, by rw [← hs, a.2]; exact invLim_compat y n⟩
  let G : ℕᵒᵖ ⥤ Type u₁ := Functor.ofOpSequence (X := F) (fun n => TypeCat.ofHom (φ n))
  have : ∀ j : ℕᵒᵖ, Finite (G.obj j) := fun j => by
    change Finite {a : X j.unop // s j.unop a = (y : ∀ n, Y n) j.unop}
    infer_instance
  have : ∀ j : ℕᵒᵖ, Nonempty (G.obj j) := fun j => by
    change Nonempty {a : X j.unop // s j.unop a = (y : ∀ n, Y n) j.unop}
    obtain ⟨a, ha⟩ := hsurj j.unop ((y : ∀ n, Y n) j.unop)
    exact ⟨⟨a, ha⟩⟩
  obtain ⟨σ, hσ⟩ := nonempty_sections_of_finite_inverse_system G
  refine ⟨⟨fun n => (σ (Opposite.op n)).1, fun n => ?_⟩, ?_⟩
  · have h := hσ (homOfLE (Nat.le_add_right n 1)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ] at h
    exact congrArg Subtype.val h
  · apply Subtype.ext
    funext n
    exact (σ (Opposite.op n)).2

/-- The levelwise subgroup of the inverse limit cut out by a family of subgroups
`J n ≤ X n`: the compatible families `x` with `x n ∈ J n` for every `n`.

For a compatible family of subgroups (for instance the levelwise augmentation submodules),
this is the closed submodule of the inverse limit they generate: in the inverse-limit
topology, the closure of a compatible submodule is computed levelwise. We take this levelwise
description as the definition; no topology is needed here. -/
def levelSub (J : ∀ n, AddSubgroup (X n)) : AddSubgroup (invLim X t) where
  carrier := {x | ∀ n, (x : ∀ n, X n) n ∈ J n}
  zero_mem' := fun n => (J n).zero_mem
  add_mem' := fun ha hb n => (J n).add_mem (ha n) (hb n)
  neg_mem' := fun ha n => (J n).neg_mem (ha n)

theorem mem_levelSub {J : ∀ n, AddSubgroup (X n)} {x : invLim X t} :
    x ∈ levelSub (t := t) J ↔ ∀ n, (x : ∀ n, X n) n ∈ J n :=
  Iff.rfl

/-- The levelwise kernel of a family `s n : X n →+ Y n`, as a subgroup of the inverse limit:
the compatible families `x` with `s n (x n) = 0` for every `n`. -/
def levelKer (s : ∀ n, X n →+ Y n) : AddSubgroup (invLim X t) :=
  levelSub fun n => (s n).ker

theorem mem_levelKer {s : ∀ n, X n →+ Y n} {x : invLim X t} :
    x ∈ levelKer (t := t) s ↔ ∀ n, s n ((x : ∀ n, X n) n) = 0 := by
  simp only [levelKer, mem_levelSub, AddMonoidHom.mem_ker]

/-- The kernel of the induced map of inverse limits is the levelwise kernel. -/
theorem invLimMap_ker (s : ∀ n, X n →+ Y n) (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x)) :
    (invLimMap s hs).ker = levelKer s := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_levelKer]
  constructor
  · intro h n
    have h' := congrArg (fun z : invLim Y u => (z : ∀ n, Y n) n) h
    simpa using h'
  · intro h
    apply Subtype.ext
    funext n
    simpa using h n

/-- Under the hypotheses of `invLimMap_surjective`, the inverse limit of the `X n` modulo the
kernel of the induced map is isomorphic to the inverse limit of the `Y n`. -/
noncomputable def invLimQuotEquiv (s : ∀ n, X n →+ Y n)
    (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x))
    (hsurj : ∀ n, Function.Surjective (s n)) (hfin : ∀ n, Finite (X n)) :
    invLim X t ⧸ (invLimMap s hs).ker ≃+ invLim Y u :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ (invLimMap_surjective s hs hsurj hfin)

theorem invLimQuotEquiv_mk (s : ∀ n, X n →+ Y n)
    (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x))
    (hsurj : ∀ n, Function.Surjective (s n)) (hfin : ∀ n, Finite (X n)) (x : invLim X t) :
    invLimQuotEquiv s hs hsurj hfin (QuotientAddGroup.mk x) = invLimMap s hs x :=
  rfl

/-- Variant of `invLimQuotEquiv` for an arbitrary family of subgroups `J n ≤ X n` with
`J n = ker (s n)`: the quotient of the inverse limit by the levelwise subgroup `levelSub J`
(the closed submodule generated by the `J n`, e.g. the closed augmentation submodule) is
isomorphic to the inverse limit of the `Y n`. -/
noncomputable def invLimQuotEquivOfLevel (s : ∀ n, X n →+ Y n)
    (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x))
    (hsurj : ∀ n, Function.Surjective (s n)) (hfin : ∀ n, Finite (X n))
    (J : ∀ n, AddSubgroup (X n)) (hJ : ∀ n, J n = (s n).ker) :
    invLim X t ⧸ levelSub J ≃+ invLim Y u :=
  (QuotientAddGroup.quotientAddEquivOfEq (by
      rw [invLimMap_ker, levelKer]
      congr 1
      funext n
      exact hJ n)).trans
    (invLimQuotEquiv s hs hsurj hfin)

theorem invLimQuotEquivOfLevel_mk (s : ∀ n, X n →+ Y n)
    (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x))
    (hsurj : ∀ n, Function.Surjective (s n)) (hfin : ∀ n, Finite (X n))
    (J : ∀ n, AddSubgroup (X n)) (hJ : ∀ n, J n = (s n).ker) (x : invLim X t) :
    invLimQuotEquivOfLevel s hs hsurj hfin J hJ (QuotientAddGroup.mk x) = invLimMap s hs x :=
  rfl

/-- Any finite set of elements of the inverse limit is separated at a single level: there is
`N` such that evaluation at level `N` is injective on the set. -/
theorem invLim_exists_level_injOn (S : Finset (invLim Y u)) :
    ∃ N, Set.InjOn (fun x : invLim Y u => (x : ∀ n, Y n) N) (S : Set (invLim Y u)) := by
  classical
  have hex : ∀ p : invLim Y u × invLim Y u, ∃ m : ℕ,
      p.1 ≠ p.2 → (p.1 : ∀ n, Y n) m ≠ (p.2 : ∀ n, Y n) m := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨0, fun h => absurd hp h⟩
    · have : (p.1 : ∀ n, Y n) ≠ (p.2 : ∀ n, Y n) := fun h => hp (Subtype.ext h)
      obtain ⟨m, hm⟩ := Function.ne_iff.mp this
      exact ⟨m, fun _ => hm⟩
  choose m hm using hex
  refine ⟨(S ×ˢ S).sup m, ?_⟩
  intro a ha b hb hab
  by_contra hne
  have hle : m (a, b) ≤ (S ×ˢ S).sup m :=
    Finset.le_sup (f := m) (Finset.mem_product.mpr ⟨ha, hb⟩)
  exact invLim_ne_of_le hle (hm (a, b) hne) hab

/-- Every finite subset of an inverse limit of finite groups of order at most `C` has at most
`C` elements. -/
theorem invLim_finset_card_le (hfin : ∀ n, Finite (Y n)) {C : ℕ}
    (hC : ∀ n, Nat.card (Y n) ≤ C) (S : Finset (invLim Y u)) : S.card ≤ C := by
  classical
  obtain ⟨N, hN⟩ := invLim_exists_level_injOn S
  have : Fintype (Y N) := Fintype.ofFinite (Y N)
  calc S.card = (S.image fun x : invLim Y u => (x : ∀ n, Y n) N).card :=
        (Finset.card_image_of_injOn hN).symm
    _ ≤ Fintype.card (Y N) := Finset.card_le_univ _
    _ = Nat.card (Y N) := (Nat.card_eq_fintype_card).symm
    _ ≤ C := hC N

/-- An inverse limit of finite groups of order at most `C` is finite. -/
theorem invLim_finite (hfin : ∀ n, Finite (Y n)) {C : ℕ} (hC : ∀ n, Nat.card (Y n) ≤ C) :
    Finite (invLim Y u) := by
  by_contra h
  rw [not_finite_iff_infinite] at h
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (invLim Y u) (C + 1)
  have := invLim_finset_card_le hfin hC S
  omega

/-- An inverse limit of finite groups of order at most `C` has order at most `C`. -/
theorem invLim_natCard_le (hfin : ∀ n, Finite (Y n)) {C : ℕ} (hC : ∀ n, Nat.card (Y n) ≤ C) :
    Nat.card (invLim Y u) ≤ C := by
  have := invLim_finite (u := u) hfin hC
  have : Fintype (invLim Y u) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact invLim_finset_card_le hfin hC _

/-- **Bounded finite inverse limits.** If every `Y n` is finite of order at most `C`, then the
inverse limit is finite of order at most `C`: any finite set of distinct elements of the limit
is already separated at a single level, since two compatible families that differ at some level
differ at every higher level. -/
theorem invLim_finite_of_card_le (hfin : ∀ n, Finite (Y n)) {C : ℕ}
    (hC : ∀ n, Nat.card (Y n) ≤ C) :
    Finite (invLim Y u) ∧ Nat.card (invLim Y u) ≤ C :=
  ⟨invLim_finite hfin hC, invLim_natCard_le hfin hC⟩

end InverseLimit

section Torsion

/-- **Torsion of a group with a torsion-free subgroup of finite index.** Let `E` be an additive
commutative group and `H ≤ E` a subgroup of finite index together with an injective homomorphism
into a torsion-free group `M`. Then the torsion subgroup of `E` is finite, of order at most
`[E : H]`: torsion elements meet `H` trivially, so the torsion subgroup injects into `E ⧸ H`.

This is the consumer of Milne, *Arithmetic Duality Theorems*, I Lemma 3.3, which provides an
open subgroup of finite index isomorphic to `R ^ dim(A)`; see `addTorsion_finite_of_equiv_pi`. -/
theorem addTorsion_finite {E : Type u₁} {M : Type u₂} [AddCommGroup E] [AddCommGroup M]
    (H : AddSubgroup E) [H.FiniteIndex] (f : H →+ M) (hf : Function.Injective f)
    (hM : ∀ m : M, ∀ k : ℕ, k ≠ 0 → k • m = 0 → m = 0) :
    Finite (AddCommGroup.torsion E) ∧ Nat.card (AddCommGroup.torsion E) ≤ H.index := by
  let g : AddCommGroup.torsion E →+ E ⧸ H :=
    (QuotientAddGroup.mk' H).comp (AddCommGroup.torsion E).subtype
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hxH : (x : E) ∈ H := (QuotientAddGroup.eq_zero_iff (x : E)).mp hx
    obtain ⟨k, hk, hkx⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp x.2
    have h1 : k • (⟨(x : E), hxH⟩ : H) = 0 := Subtype.ext (by simpa using hkx)
    have h2 : k • f ⟨(x : E), hxH⟩ = 0 := by rw [← map_nsmul, h1, map_zero]
    have h3 : f ⟨(x : E), hxH⟩ = 0 := hM _ k hk.ne' h2
    have h4 : (⟨(x : E), hxH⟩ : H) = 0 := hf (by rw [h3, map_zero])
    apply Subtype.ext
    simpa using congrArg Subtype.val h4
  have : Finite (E ⧸ H) := inferInstance
  exact ⟨Finite.of_injective g hg, Nat.card_le_card_of_injective g hg⟩

/-- Corollary of `addTorsion_finite`: if `E` has a subgroup `H` of finite index isomorphic to
`R ^ d` for a torsion-free additive group `R` (the shape provided by Milne, *Arithmetic Duality
Theorems*, I Lemma 3.3, with `d = dim(A)`), then the torsion of `E` is finite of order at most
`[E : H]`. -/
theorem addTorsion_finite_of_equiv_pi {E : Type u₁} {R : Type u₂} [AddCommGroup E]
    [AddCommGroup R] (H : AddSubgroup E) [H.FiniteIndex] {d : ℕ} (e : H ≃+ (Fin d → R))
    (hR : ∀ r : R, ∀ k : ℕ, k ≠ 0 → k • r = 0 → r = 0) :
    Finite (AddCommGroup.torsion E) ∧ Nat.card (AddCommGroup.torsion E) ≤ H.index := by
  refine addTorsion_finite H e.toAddMonoidHom e.injective ?_
  intro m k hk hkm
  funext i
  exact hR (m i) k hk (by simpa using congrFun hkm i)

/-- Corollary of `addTorsion_finite` for `R` a domain of characteristic zero (e.g. `ℤ_p`,
`ℚ_p`, `ℝ`): a group with a finite-index subgroup isomorphic to `R ^ d` has finite torsion of
order at most the index. -/
theorem addTorsion_finite_of_equiv_pi_ring {E : Type u₁} {R : Type u₂} [AddCommGroup E]
    [Ring R] [IsDomain R] [CharZero R] (H : AddSubgroup E) [H.FiniteIndex] {d : ℕ}
    (e : H ≃+ (Fin d → R)) :
    Finite (AddCommGroup.torsion E) ∧ Nat.card (AddCommGroup.torsion E) ≤ H.index := by
  refine addTorsion_finite_of_equiv_pi H e ?_
  intro r k hk hkr
  rw [nsmul_eq_mul] at hkr
  rcases mul_eq_zero.mp hkr with h | h
  · exact absurd (Nat.cast_eq_zero.mp h) hk
  · exact h

end Torsion

end ZInQ.Contrib.TopDegreeDescent
