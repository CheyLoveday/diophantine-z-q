import Mathlib

/-!
# K16 / App E central calibration, (U)-core: finite group algebra

Proved facts about `p`-primary components used by the (U)-core:

* `mem_primaryComponent_iff_nsmul`: `x` lies in the `p`-primary component iff `p ^ n • x = 0`
  for some `n`;
* `card_primaryComponent_eq_pow`: for a finite additive commutative group `A`,
  `#A{p} = p ^ v_p(#A)` (via a Sylow subgroup of `Multiplicative A`);
* `mem_primaryComponent_iff_of_finite`: in a finite `A`, the `p`-primary component is the
  `p ^ v_p(#A)`-torsion;
* `card_primaryComponent_of_torsion_equiv`: if every `p ^ n`-torsion set of `E` is equinumerous
  with that of a finite group `F`, then `#E{p} = p ^ v_p(#F)`;
* `torsionByNatEquiv`, `torsionByAddEquiv`: torsion submodules as sets, and their transport
  along an additive isomorphism;
* `finite_point_of_finite`: the points of a Weierstrass curve over a finite field form a finite
  type.

This file uses Mathlib only and declares no instances.
-/

universe u v

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

section PrimaryComponent

variable {A : Type u} [AddCommGroup A]

/-- Membership in the `p`-primary component, unfolded. -/
theorem mem_primaryComponent_iff_addOrderOf {p : ℕ} [Fact p.Prime] (x : A) :
    x ∈ AddCommGroup.primaryComponent A p ↔ ∃ n : ℕ, addOrderOf x = p ^ n :=
  AddCommGroup.mem_primaryComponent_iff_addOrderOf

/-- `x` lies in the `p`-primary component iff it is killed by some power of `p`. -/
theorem mem_primaryComponent_iff_nsmul (p : ℕ) (x : A) :
    x ∈ AddCommGroup.primaryComponent A p ↔ ∃ n : ℕ, p ^ n • x = 0 :=
  AddCommGroup.mem_primaryComponent

/-- In a finite commutative group, a Sylow `p`-subgroup consists exactly of the elements of
`p`-power order. -/
theorem mem_sylow_iff_orderOf {G : Type u} [CommGroup G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (g : G) : g ∈ P ↔ ∃ n : ℕ, orderOf g = p ^ n := by
  constructor
  · intro hg
    obtain ⟨k, hk⟩ := P.isPGroup' ⟨g, hg⟩
    have hk' : g ^ p ^ k = 1 := by
      have := congrArg Subtype.val hk
      simpa using this
    obtain ⟨m, -, hm⟩ :=
      (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (orderOf_dvd_of_pow_eq_one hk')
    exact ⟨m, hm⟩
  · rintro ⟨n, hn⟩
    have hP : IsPGroup p (Subgroup.zpowers g) :=
      IsPGroup.of_card (n := n) (by rw [Nat.card_zpowers, hn])
    obtain ⟨Q, hQ⟩ := hP.exists_le_sylow
    have := Sylow.unique_of_normal P (Subgroup.normal_of_isMulCommutative _)
    have hQP : Q = P := Subsingleton.elim _ _
    subst hQP
    exact hQ (Subgroup.mem_zpowers g)

/-- **`#A{p} = p ^ v_p(#A)`** for a finite additive commutative group `A` (PROVED). -/
theorem card_primaryComponent_eq_pow [Finite A] (p : ℕ) [Fact p.Prime] :
    Nat.card (AddCommGroup.primaryComponent A p) = p ^ (Nat.card A).factorization p := by
  obtain ⟨P⟩ : Nonempty (Sylow p (Multiplicative A)) := inferInstance
  have e : AddCommGroup.primaryComponent A p ≃ (P : Subgroup (Multiplicative A)) :=
    { toFun := fun x => ⟨Multiplicative.ofAdd x.1, (mem_sylow_iff_orderOf P _).2 (by
          rw [orderOf_ofAdd_eq_addOrderOf]
          exact (mem_primaryComponent_iff_addOrderOf x.1).1 x.2)⟩
      invFun := fun y => ⟨Multiplicative.toAdd y.1, by
          obtain ⟨n, hn⟩ := (mem_sylow_iff_orderOf P _).1 y.2
          refine (mem_primaryComponent_iff_addOrderOf _).2 ⟨n, ?_⟩
          rw [← orderOf_ofAdd_eq_addOrderOf]
          exact hn⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, P.card_eq_multiplicity]
  rfl

/-- In a finite `A`, the `p`-primary component is the `p ^ v_p(#A)`-torsion (PROVED). -/
theorem mem_primaryComponent_iff_of_finite [Finite A] {p : ℕ} [Fact p.Prime] (x : A) :
    x ∈ AddCommGroup.primaryComponent A p ↔ p ^ (Nat.card A).factorization p • x = 0 := by
  rw [mem_primaryComponent_iff_nsmul p]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, -, hko⟩ :=
      (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (addOrderOf_dvd_of_nsmul_eq_zero hn)
    have hdvd : p ^ k ∣ Nat.card A := hko ▸ addOrderOf_dvd_natCard x
    have hle := ((Fact.out : p.Prime).pow_dvd_iff_le_factorization Nat.card_pos.ne').1 hdvd
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hko]
    exact pow_dvd_pow p hle
  · intro h
    exact ⟨_, h⟩

/-- The `p`-primary component of a finite `A`, as a set, is the `p ^ v_p(#A)`-torsion set. -/
theorem primaryComponent_coe_eq_of_finite [Finite A] (p : ℕ) [Fact p.Prime] :
    (AddCommGroup.primaryComponent A p : Set A) =
      {x : A | p ^ (Nat.card A).factorization p • x = 0} := by
  ext x
  exact mem_primaryComponent_iff_of_finite x

/-- The `n`-torsion submodule, as the set `{x | n • x = 0}`. -/
def torsionByNatEquiv (A : Type u) [AddCommGroup A] (n : ℕ) :
    Submodule.torsionBy ℤ A (n : ℤ) ≃ {x : A | n • x = 0} :=
  Equiv.subtypeEquivRight fun x => by
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
    rfl

/-- An additive isomorphism restricts to the `m`-torsion submodules. -/
def torsionByAddEquiv {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (m : ℤ) : Submodule.torsionBy ℤ A m ≃+ Submodule.torsionBy ℤ B m where
  toFun x := ⟨e x.1, by
    rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 x.2,
      map_zero]⟩
  invFun y := ⟨e.symm y.1, by
    rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 y.2,
      map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

/-- **Transfer of `p`-primary cardinalities** (PROVED): if each `p ^ n`-torsion set of `E` is
equinumerous with the `p ^ n`-torsion set of a finite group `F`, then the `p`-primary component of
`E` has `p ^ v_p(#F)` elements. -/
theorem card_primaryComponent_of_torsion_equiv {E : Type u} {F : Type v} [AddCommGroup E]
    [AddCommGroup F] [Finite F] (p : ℕ) [Fact p.Prime]
    (h : ∀ n : ℕ, Nonempty ({x : E | p ^ n • x = 0} ≃ {y : F | p ^ n • y = 0})) :
    Nat.card (AddCommGroup.primaryComponent E p) = p ^ (Nat.card F).factorization p := by
  set w := (Nat.card F).factorization p with hw
  have hF : ∀ n : ℕ, w ≤ n → {y : F | p ^ n • y = 0} = {y : F | p ^ w • y = 0} := by
    intro n hn
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hy
      exact (mem_primaryComponent_iff_of_finite y).1
        ((mem_primaryComponent_iff_nsmul p y).2 ⟨n, hy⟩)
    · intro hy
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add, mul_comm, ← smul_smul, hy, smul_zero]
  have hfin : ∀ n : ℕ, Finite {x : E | p ^ n • x = 0} := fun n =>
    Finite.of_equiv _ (h n).some.symm
  have hE : (AddCommGroup.primaryComponent E p : Set E) = {x : E | p ^ w • x = 0} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    rw [mem_primaryComponent_iff_nsmul p]
    constructor
    · rintro ⟨n, hn⟩
      have hsub : {x : E | p ^ w • x = 0} ⊆ {x : E | p ^ (n + w) • x = 0} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        rw [pow_add, ← smul_smul, hy, smul_zero]
      have := hfin (n + w)
      have hcard : ({x : E | p ^ (n + w) • x = 0}).ncard ≤ ({x : E | p ^ w • x = 0}).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
          Nat.card_congr (h (n + w)).some, Nat.card_congr (h w).some, hF (n + w) (by omega)]
      have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
      have hx : x ∈ {x : E | p ^ (n + w) • x = 0} := by
        simp only [Set.mem_ofPred_eq]
        rw [pow_add, mul_comm, ← smul_smul, hn, smul_zero]
      rw [← heq] at hx
      exact hx
    · intro hx
      exact ⟨w, hx⟩
  have h1 : Nat.card (AddCommGroup.primaryComponent E p) = Nat.card {x : E | p ^ w • x = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [← SetLike.mem_coe, hE])
  have h2 : Nat.card (AddCommGroup.primaryComponent F p) = Nat.card {y : F | p ^ w • y = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [← SetLike.mem_coe, primaryComponent_coe_eq_of_finite p])
  rw [h1, Nat.card_congr (h w).some, ← h2, card_primaryComponent_eq_pow]

end PrimaryComponent

section Points

/-- **The points of a Weierstrass curve over a finite field form a finite type** (PROVED): they
inject into `Option (F × F)`. -/
theorem finite_point_of_finite {F : Type u} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) :
    Finite W.Point := by
  refine Finite.of_injective (fun P : W.Point => match P with
    | .zero => (none : Option (F × F))
    | .some x y _ => some (x, y)) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hP
  · rfl
  · simp at hP
  · simp at hP
  · simp only [Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    rfl

end Points

end ZInQ.Contrib.K16LocalCone
