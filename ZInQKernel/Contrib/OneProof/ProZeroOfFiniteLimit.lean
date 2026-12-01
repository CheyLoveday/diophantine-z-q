import Mathlib

/-!
# Inverse systems of finite groups with zero limit are pro-zero

Let `A : ℕ → Type*` be a family of finite additive commutative groups with transition maps
`t n : A (n + 1) →+ A n`.  For each level `n` the images of the iterated transitions
`imageAt t n m = (iterT' t m n).range` form a decreasing chain of subgroups of the finite group
`A n`, hence stabilize at a subgroup `stableImage t n`.  The stable images form an inverse system
with surjective transitions, so every element of a stable image lifts to a compatible family
(Mittag-Leffler).  Consequently, if the inverse limit is zero, then every stable image is zero,
i.e. for each `n` some iterated transition into `A n` vanishes (the system is pro-zero).

## Main results

* `ZInQ.Contrib.MjTorsionFree.exists_imageAt_stable`: the images stabilize.
* `ZInQ.Contrib.MjTorsionFree.map_stableImage`: `t n` maps the stable image at level `n + 1`
  onto the stable image at level `n`.
* `ZInQ.Contrib.MjTorsionFree.exists_compatible_lift`: elements of stable images lift to
  compatible families.
* `ZInQ.Contrib.MjTorsionFree.proZero_of_limit_zero`: zero limit implies pro-zero.
* `ZInQ.Contrib.MjTorsionFree.limit_zero_iff_proZero`: the converse also holds, so the two
  conditions are equivalent for finite systems.
-/

universe u₁

namespace ZInQ.Contrib.MjTorsionFree

section General

variable {A : ℕ → Type u₁} [∀ n, AddCommGroup (A n)]

/-- The iterated transition `A (n + m) →+ A n`, peeling off the top transition first. -/
def iterT' (t : ∀ n, A (n + 1) →+ A n) : ∀ m n, A (n + m) →+ A n
  | 0, n => AddMonoidHom.id (A n)
  | m + 1, n => (iterT' t m n).comp (t (n + m))

variable (t : ∀ n, A (n + 1) →+ A n)

theorem iterT'_zero_apply (n : ℕ) (a : A n) : iterT' t 0 n a = a := rfl

theorem iterT'_succ_apply (m n : ℕ) (a : A (n + (m + 1))) :
    iterT' t (m + 1) n a = iterT' t m n (t (n + m) a) := rfl

/-- Descending from level `L` to a level `k ≤ L` by applying transitions, by recursion on `L`.
This is an auxiliary, cast-free description of the iterated transitions. -/
def iterDesc (k : ℕ) : ∀ L : ℕ, k ≤ L → A L → A k
  | 0, h, a => cast (congrArg A (Nat.le_zero.mp h).symm) a
  | L + 1, h, a =>
    if h' : k ≤ L then iterDesc k L h' (t L a)
    else cast (congrArg A (by omega)) a

theorem iterDesc_succ_of_le {k L : ℕ} (h : k ≤ L + 1) (h' : k ≤ L) (a : A (L + 1)) :
    iterDesc t k (L + 1) h a = iterDesc t k L h' (t L a) := by
  rw [iterDesc, dite_eq_left h']

theorem iterDesc_self (k : ℕ) (h : k ≤ k) (a : A k) : iterDesc t k k h a = a := by
  cases k with
  | zero => exact cast_eq _ _
  | succ j =>
    rw [iterDesc, dite_eq_right (by omega)]
    exact cast_eq _ _

theorem apply_iterDesc_succ (k : ℕ) :
    ∀ (L : ℕ) (h : k + 1 ≤ L) (y : A L),
      t k (iterDesc t (k + 1) L h y) = iterDesc t k L (by omega) y
  | 0, h, _ => absurd h (by omega)
  | L + 1, h, y => by
    by_cases h' : k + 1 ≤ L
    · rw [iterDesc_succ_of_le t h h', apply_iterDesc_succ k L h' (t L y),
        iterDesc_succ_of_le t _ (by omega)]
    · obtain rfl : L = k := by omega
      rw [iterDesc_succ_of_le t _ le_rfl, iterDesc_self, iterDesc_self]

theorem iterT'_eq_iterDesc (m n : ℕ) (y : A (n + m)) :
    iterT' t m n y = iterDesc t n (n + m) (Nat.le_add_right n m) y := by
  induction m with
  | zero => exact (iterDesc_self t n _ y).symm
  | succ m ih =>
    rw [iterT'_succ_apply, ih]
    exact (iterDesc_succ_of_le t (k := n) (L := n + m) _ (Nat.le_add_right n m) y).symm

/-- A compatible family is recovered from its higher levels by the iterated transitions. -/
theorem iterT'_compat (x : ∀ k, A k) (hx : ∀ k, t k (x (k + 1)) = x k) (m n : ℕ) :
    iterT' t m n (x (n + m)) = x n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show iterT' t m n (t (n + m) (x (n + m + 1))) = x n
    rw [hx, ih]

/-- The image of the `m`-fold iterated transition into level `n`. -/
def imageAt (n m : ℕ) : AddSubgroup (A n) := (iterT' t m n).range

theorem mem_imageAt_iff {n m : ℕ} {a : A n} :
    a ∈ imageAt t n m ↔
      ∃ (L : ℕ) (hL : n + m = L) (y : A L), iterDesc t n L (by omega) y = a := by
  rw [imageAt, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨n + m, rfl, y, (iterT'_eq_iterDesc t m n y).symm⟩
  · rintro ⟨L, rfl, y, rfl⟩
    exact ⟨y, iterT'_eq_iterDesc t m n y⟩

theorem imageAt_succ_le (n m : ℕ) : imageAt t n (m + 1) ≤ imageAt t n m := by
  intro a ha
  rw [imageAt, AddMonoidHom.mem_range] at ha ⊢
  obtain ⟨y, rfl⟩ := ha
  exact ⟨t (n + m) y, rfl⟩

theorem imageAt_antitone (n : ℕ) : Antitone (imageAt t n) :=
  antitone_nat_of_succ_le (imageAt_succ_le t n)

theorem map_imageAt_succ (n m : ℕ) :
    (imageAt t (n + 1) m).map (t n) = imageAt t n (m + 1) := by
  ext a
  rw [AddSubgroup.mem_map, mem_imageAt_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [mem_imageAt_iff] at hb
    obtain ⟨L, hL, y, rfl⟩ := hb
    exact ⟨L, by omega, y, (apply_iterDesc_succ t n L _ y).symm⟩
  · rintro ⟨L, hL, y, rfl⟩
    exact ⟨iterDesc t (n + 1) L (by omega) y, (mem_imageAt_iff t).mpr ⟨L, by omega, y, rfl⟩,
      apply_iterDesc_succ t n L _ y⟩

/-- Pro-zero implies zero limit (no finiteness needed). -/
theorem limit_zero_of_proZero
    (h : ∀ n, ∃ m, ∀ y : A (n + m), iterT' t m n y = 0) :
    ∀ x : ∀ k, A k, (∀ k, t k (x (k + 1)) = x k) → ∀ k, x k = 0 := by
  intro x hx k
  obtain ⟨m, hm⟩ := h k
  rw [← iterT'_compat t x hx m k]
  exact hm _

end General

section Finite

variable {A : ℕ → Type u₁} [∀ n, AddCommGroup (A n)] [∀ n, Finite (A n)]
variable (t : ∀ n, A (n + 1) →+ A n)

/-- The images into a finite level eventually stabilize. -/
theorem exists_imageAt_stable (n : ℕ) : ∃ M, ∀ m ≥ M, imageAt t n m = imageAt t n M := by
  classical
  have hex : ∃ c, ∃ M, Nat.card (imageAt t n M) = c := ⟨_, 0, rfl⟩
  obtain ⟨M, hM⟩ := Nat.find_spec hex
  refine ⟨M, fun m hm => ?_⟩
  apply AddSubgroup.eq_of_le_of_card_ge (imageAt_antitone t n hm)
  rw [hM]
  exact Nat.find_min' hex ⟨m, rfl⟩

/-- An index from which the images into level `n` are constant. -/
noncomputable def stableIndex (n : ℕ) : ℕ := Classical.choose (exists_imageAt_stable t n)

/-- The stable image at level `n`. -/
noncomputable def stableImage (n : ℕ) : AddSubgroup (A n) := imageAt t n (stableIndex t n)

theorem imageAt_eq_stableImage (n m : ℕ) (hm : stableIndex t n ≤ m) :
    imageAt t n m = stableImage t n :=
  Classical.choose_spec (exists_imageAt_stable t n) m hm

theorem stableImage_le_imageAt (n m : ℕ) : stableImage t n ≤ imageAt t n m := by
  rcases le_total m (stableIndex t n) with hm | hm
  · exact imageAt_antitone t n hm
  · exact (imageAt_eq_stableImage t n m hm).ge

/-- The transitions map stable images onto stable images. -/
theorem map_stableImage (n : ℕ) : (stableImage t (n + 1)).map (t n) = stableImage t n := by
  have h1 : stableIndex t (n + 1) ≤ stableIndex t (n + 1) + stableIndex t n := Nat.le_add_right _ _
  have h2 : stableIndex t n ≤ stableIndex t (n + 1) + stableIndex t n + 1 := by omega
  rw [← imageAt_eq_stableImage t (n + 1) _ h1, map_imageAt_succ, imageAt_eq_stableImage t n _ h2]

theorem exists_lift_stable {n : ℕ} (a : A n) (ha : a ∈ stableImage t n) :
    ∃ b ∈ stableImage t (n + 1), t n b = a := by
  rw [← map_stableImage t n] at ha
  exact AddSubgroup.mem_map.mp ha

/-- A chosen sequence of successive lifts through the stable images, starting at `a`. -/
noncomputable def pzLiftSeq {n : ℕ} (a : A n) (ha : a ∈ stableImage t n) :
    ∀ i, {b : A (n + i) // b ∈ stableImage t (n + i)}
  | 0 => ⟨a, ha⟩
  | i + 1 =>
    ⟨Classical.choose (exists_lift_stable t (pzLiftSeq a ha i).1 (pzLiftSeq a ha i).2),
      (Classical.choose_spec (exists_lift_stable t (pzLiftSeq a ha i).1 (pzLiftSeq a ha i).2)).1⟩

theorem pzLiftSeq_spec {n : ℕ} (a : A n) (ha : a ∈ stableImage t n) (i : ℕ) :
    t (n + i) (pzLiftSeq t a ha (i + 1)).1 = (pzLiftSeq t a ha i).1 :=
  (Classical.choose_spec (exists_lift_stable t (pzLiftSeq t a ha i).1 (pzLiftSeq t a ha i).2)).2

theorem iterDesc_pzLiftSeq {n : ℕ} (a : A n) (ha : a ∈ stableImage t n) (i : ℕ) :
    iterDesc t n (n + i) (Nat.le_add_right n i) (pzLiftSeq t a ha i).1 = a := by
  induction i with
  | zero => exact iterDesc_self t n _ a
  | succ i ih =>
    refine (iterDesc_succ_of_le t (k := n) (L := n + i) _ (Nat.le_add_right n i) _).trans ?_
    rw [pzLiftSeq_spec t a ha i, ih]

/-- Every element of a stable image lifts to a compatible family through it. -/
theorem exists_compatible_lift {n : ℕ} (a : A n) (ha : a ∈ stableImage t n) :
    ∃ x : ∀ k, A k, (∀ k, t k (x (k + 1)) = x k) ∧ x n = a := by
  refine ⟨fun k => iterDesc t k (n + k) (Nat.le_add_left k n) (pzLiftSeq t a ha k).1,
    fun k => ?_, iterDesc_pzLiftSeq t a ha n⟩
  show _ = iterDesc t k (n + k) (Nat.le_add_left k n) (pzLiftSeq t a ha k).1
  rw [apply_iterDesc_succ t k (n + (k + 1)) _ _]
  refine (iterDesc_succ_of_le t (k := k) (L := n + k) _ (Nat.le_add_left k n) _).trans ?_
  rw [pzLiftSeq_spec t a ha k]

/-- If the inverse limit is zero, every stable image is zero. -/
theorem stableImage_eq_bot_of_limit_zero
    (hlim : ∀ x : ∀ k, A k, (∀ k, t k (x (k + 1)) = x k) → ∀ k, x k = 0) (n : ℕ) :
    stableImage t n = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  obtain ⟨x, hx, hxn⟩ := exists_compatible_lift t a ha
  rw [AddSubgroup.mem_bot, ← hxn]
  exact hlim x hx n

/-- An inverse system of finite groups with zero inverse limit is pro-zero: for each level `n`
some iterated transition into `A n` is zero. -/
theorem proZero_of_limit_zero
    (hlim : ∀ x : ∀ k, A k, (∀ k, t k (x (k + 1)) = x k) → ∀ k, x k = 0) :
    ∀ n, ∃ m, ∀ y : A (n + m), iterT' t m n y = 0 := by
  intro n
  refine ⟨stableIndex t n, fun y => ?_⟩
  have hy : iterT' t (stableIndex t n) n y ∈ stableImage t n :=
    AddMonoidHom.mem_range.mpr ⟨y, rfl⟩
  rw [stableImage_eq_bot_of_limit_zero t hlim n] at hy
  exact (AddSubgroup.mem_bot).mp hy

/-- For finite systems, zero limit is equivalent to pro-zero. -/
theorem limit_zero_iff_proZero :
    (∀ x : ∀ k, A k, (∀ k, t k (x (k + 1)) = x k) → ∀ k, x k = 0) ↔
      ∀ n, ∃ m, ∀ y : A (n + m), iterT' t m n y = 0 :=
  ⟨proZero_of_limit_zero t, limit_zero_of_proZero t⟩

end Finite

end ZInQ.Contrib.MjTorsionFree
