module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Data.Set.Card

/-! # Torsion in inverse limits of first cohomology, and torsion `ℤ₂`-modules

**Part A (inverse limits).** For `ℕ`-indexed inverse systems of abelian groups
`X, I, K, C` with level maps `p : X → I`, `j : I → X`, `kk : K → X`, `δ : C → I`,
`μ : X → X` such that `j ∘ p = μ`, `ker p = im kk`, `ker j = im δ`, all maps compatible
with the transitions, `K` pro-zero and every `C n` finite, the following holds
(`torsion_of_coeff_sequence`): if `N` kills every compatible sequence of `C`, then `N`
kills every compatible sequence `x` of `X` with `μ x = 0`.

The model case: `X n = H¹(X_n)`, `μ` = multiplication by `a`, factored through
`I n = H¹(aX_n)`, `C n = H⁰(coker)`, `K n` the kernel term. The lifting of a compatible
sequence through the finite fibres of `δ` is a König-type argument, proved here
directly (`exists_compatible_of_finite`) via eventual images.

**Part B (`ℤ₂`-modules).** A finitely generated `ℤ₂`-module all of whose elements are
torsion is killed by a power of `2` (`exists_two_pow_smul_eq_zero`), and the
`G`-fixed submodule of `N` is killed by a power of `2` as soon as it is finitely
generated and an equivariant map with torsion kernel sends it into a target without
nonzero fixed vectors (`exists_two_pow_smul_eq_zero_of_fixed`).
-/

@[expose] public noncomputable section

universe u₁ u₂ u₃ u₄

namespace ZInQ.Contrib.MjTorsionFree

/-! ## A König-type lemma for `ℕ`-indexed systems of finite nonempty types -/

section Koenig

variable {S : ℕ → Type u₁} (f : ∀ n, S (n + 1) → S n)

/-- `imgSet f m n` is the image of level `n + m` in level `n`. -/
def imgSet : ℕ → ∀ n, Set (S n)
  | 0, _ => Set.univ
  | m + 1, n => f n '' imgSet m (n + 1)

theorem imgSet_succ_subset (m : ℕ) : ∀ n, imgSet f (m + 1) n ⊆ imgSet f m n := by
  induction m with
  | zero => intro n; exact Set.subset_univ _
  | succ m ih =>
    intro n
    show f n '' imgSet f (m + 1) (n + 1) ⊆ f n '' imgSet f m (n + 1)
    exact Set.image_mono (ih (n + 1))

theorem imgSet_nonempty (hne : ∀ n, Nonempty (S n)) (m : ℕ) :
    ∀ n, (imgSet f m n).Nonempty := by
  induction m with
  | zero => intro n; exact @Set.univ_nonempty _ (hne n)
  | succ m ih =>
    intro n
    show (f n '' imgSet f m (n + 1)).Nonempty
    exact (ih (n + 1)).image (f n)

theorem imgSet_antitone (n : ℕ) : Antitone fun m => imgSet f m n :=
  antitone_nat_of_succ_le fun m => imgSet_succ_subset f m n

/-- An antitone sequence of subsets of a finite type is eventually constant. -/
theorem exists_stable_of_antitone {α : Type u₂} [Finite α] (A : ℕ → Set α)
    (hA : Antitone A) : ∃ M, ∀ m, M ≤ m → A m = A M := by
  classical
  have hex : ∃ k, ∃ m, (A m).ncard = k := ⟨_, 0, rfl⟩
  obtain ⟨M, hM⟩ := Nat.find_spec hex
  refine ⟨M, fun m hm => Set.eq_of_subset_of_ncard_le (hA hm) ?_⟩
  rw [hM]
  exact Nat.find_min' hex ⟨m, rfl⟩

theorem mem_imgSet_of_stable {n M : ℕ}
    (hM : ∀ m, M ≤ m → imgSet f m n = imgSet f M n)
    {s : S n} (hs : s ∈ imgSet f M n) (m : ℕ) : s ∈ imgSet f m n := by
  rcases le_total m M with h | h
  · exact imgSet_antitone f n h hs
  · rw [hM m h]
    exact hs

theorem exists_mem_all_imgSet (hfin : ∀ n, Finite (S n)) (hne : ∀ n, Nonempty (S n))
    (n : ℕ) : ∃ s : S n, ∀ m, s ∈ imgSet f m n := by
  have := hfin n
  obtain ⟨M, hM⟩ := exists_stable_of_antitone _ (imgSet_antitone f n)
  obtain ⟨s, hs⟩ := imgSet_nonempty f hne M n
  exact ⟨s, mem_imgSet_of_stable f hM hs⟩

theorem exists_lift_mem_all_imgSet (hfin : ∀ n, Finite (S n)) {n : ℕ} {s : S n}
    (hs : ∀ m, s ∈ imgSet f m n) :
    ∃ t : S (n + 1), f n t = s ∧ ∀ m, t ∈ imgSet f m (n + 1) := by
  have := hfin (n + 1)
  obtain ⟨M, hM⟩ := exists_stable_of_antitone _ (imgSet_antitone f (n + 1))
  have h1 : s ∈ f n '' imgSet f M (n + 1) := hs (M + 1)
  obtain ⟨t, ht, hts⟩ := h1
  exact ⟨t, hts, mem_imgSet_of_stable f hM ht⟩

/-- A sequence of points lying in all eventual images, built by repeated lifting. -/
def liftSeq (hfin : ∀ n, Finite (S n)) (hne : ∀ n, Nonempty (S n)) :
    ∀ n, {s : S n // ∀ m, s ∈ imgSet f m n}
  | 0 => ⟨(exists_mem_all_imgSet f hfin hne 0).choose,
      (exists_mem_all_imgSet f hfin hne 0).choose_spec⟩
  | n + 1 => ⟨(exists_lift_mem_all_imgSet f hfin (liftSeq hfin hne n).2).choose,
      (exists_lift_mem_all_imgSet f hfin (liftSeq hfin hne n).2).choose_spec.2⟩

/-- König's lemma for `ℕ`-indexed inverse systems of finite nonempty types: there is a
compatible sequence. -/
theorem exists_compatible_of_finite (hfin : ∀ n, Finite (S n))
    (hne : ∀ n, Nonempty (S n)) : ∃ s : ∀ n, S n, ∀ n, f n (s (n + 1)) = s n :=
  ⟨fun n => (liftSeq f hfin hne n).1, fun n =>
    (exists_lift_mem_all_imgSet f hfin (liftSeq f hfin hne n).2).choose_spec.1⟩

end Koenig

/-! ## Iterated transition maps -/

section Iter

/-- The `m`-fold composite of the transition maps, from level `n + m` down to level `n`. -/
def iterT {A : ℕ → Type u₁} [∀ n, AddCommGroup (A n)] (t : ∀ n, A (n + 1) →+ A n) :
    ∀ m n, A (n + m) →+ A n
  | 0, n => AddMonoidHom.id (A n)
  | m + 1, n => (iterT t m n).comp (t (n + m))

theorem iterT_zero_apply {A : ℕ → Type u₁} [∀ n, AddCommGroup (A n)]
    (t : ∀ n, A (n + 1) →+ A n) (n : ℕ) (a : A n) : iterT t 0 n a = a :=
  rfl

theorem iterT_succ_apply {A : ℕ → Type u₁} [∀ n, AddCommGroup (A n)]
    (t : ∀ n, A (n + 1) →+ A n) (m n : ℕ) (a : A (n + m + 1)) :
    iterT t (m + 1) n a = iterT t m n (t (n + m) a) :=
  rfl

theorem iterT_one_apply {A : ℕ → Type u₁} [∀ n, AddCommGroup (A n)]
    (t : ∀ n, A (n + 1) →+ A n) (n : ℕ) (a : A (n + 1)) : iterT t 1 n a = t n a :=
  rfl

/-- Iterated transitions commute with a compatible family of level maps. -/
theorem iterT_natural {A : ℕ → Type u₁} {B : ℕ → Type u₂} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] (tA : ∀ n, A (n + 1) →+ A n) (tB : ∀ n, B (n + 1) →+ B n)
    (φ : ∀ n, A n →+ B n) (hφ : ∀ n a, tB n (φ (n + 1) a) = φ n (tA n a)) :
    ∀ m n (a : A (n + m)), iterT tB m n (φ (n + m) a) = φ n (iterT tA m n a)
  | 0, _, _ => rfl
  | m + 1, n, a => by
    show iterT tB m n (tB (n + m) (φ (n + m + 1) a)) = φ n (iterT tA m n (tA (n + m) a))
    rw [hφ (n + m) a]
    exact iterT_natural tA tB φ hφ m n (tA (n + m) a)

/-- Iterated transitions fix a compatible sequence. -/
theorem iterT_compat {A : ℕ → Type u₁} [∀ n, AddCommGroup (A n)]
    (t : ∀ n, A (n + 1) →+ A n) (x : ∀ n, A n) (hx : ∀ n, t n (x (n + 1)) = x n) :
    ∀ m n, iterT t m n (x (n + m)) = x n
  | 0, _ => rfl
  | m + 1, n => by
    show iterT t m n (t (n + m) (x (n + m + 1))) = x n
    rw [hx (n + m)]
    exact iterT_compat t x hx m n

/-- A system whose transitions all vanish is pro-zero. -/
theorem iterT_eq_zero_of_transition_zero {A : ℕ → Type u₁} [∀ n, AddCommGroup (A n)]
    (t : ∀ n, A (n + 1) →+ A n) (ht : ∀ n a, t n a = 0) :
    ∀ n, ∃ m, ∀ a : A (n + m), iterT t m n a = 0 :=
  fun n => ⟨1, fun a => (iterT_one_apply t n a).trans (ht n a)⟩

/-- A system whose `m`-fold transitions all vanish, for one fixed `m`, is pro-zero. -/
theorem iterT_eq_zero_of_iter_zero {A : ℕ → Type u₁} [∀ n, AddCommGroup (A n)]
    (t : ∀ n, A (n + 1) →+ A n) (m : ℕ) (h : ∀ n (a : A (n + m)), iterT t m n a = 0) :
    ∀ n, ∃ m', ∀ a : A (n + m'), iterT t m' n a = 0 :=
  fun n => ⟨m, h n⟩

end Iter

/-! ## Part A: the torsion bound for the inverse limit -/

section CoeffSequence

variable {X : ℕ → Type u₁} {I : ℕ → Type u₂} {K : ℕ → Type u₃} {C : ℕ → Type u₄}
  [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (I n)] [∀ n, AddCommGroup (K n)]
  [∀ n, AddCommGroup (C n)]

/-- **Torsion of an inverse limit.** If `N` kills every compatible sequence of the finite
groups `C n`, then `N` kills every compatible sequence of `X` annihilated by `μ`. -/
theorem torsion_of_coeff_sequence [∀ n, Finite (C n)]
    (tX : ∀ n, X (n + 1) →+ X n) (tI : ∀ n, I (n + 1) →+ I n)
    (tK : ∀ n, K (n + 1) →+ K n) (tC : ∀ n, C (n + 1) →+ C n)
    (p : ∀ n, X n →+ I n) (j : ∀ n, I n →+ X n) (kk : ∀ n, K n →+ X n)
    (δ : ∀ n, C n →+ I n) (μ : ∀ n, X n →+ X n)
    (hμ : ∀ n x, j n (p n x) = μ n x)
    (hpk : ∀ n x, p n x = 0 → ∃ y, kk n y = x)
    (hjδ : ∀ n i, j n i = 0 → ∃ c, δ n c = i)
    (hp : ∀ n x, tI n (p (n + 1) x) = p n (tX n x))
    (hk : ∀ n y, tX n (kk (n + 1) y) = kk n (tK n y))
    (hδ : ∀ n c, tI n (δ (n + 1) c) = δ n (tC n c))
    (hpro : ∀ n, ∃ m, ∀ y : K (n + m), iterT tK m n y = 0)
    (N : ℕ) (hC : ∀ c : ∀ n, C n, (∀ n, tC n (c (n + 1)) = c n) → ∀ n, N • c n = 0)
    (x : ∀ n, X n) (hx : ∀ n, tX n (x (n + 1)) = x n) (ha : ∀ n, μ n (x n) = 0) :
    ∀ n, N • x n = 0 := by
  have hy : ∀ n, tI n (p (n + 1) (x (n + 1))) = p n (x n) := fun n => by rw [hp, hx]
  have hjy : ∀ n, j n (p n (x n)) = 0 := fun n => by rw [hμ, ha]
  obtain ⟨s, hs⟩ := exists_compatible_of_finite
    (S := fun n => {c : C n // δ n c = p n (x n)})
    (fun n c => ⟨tC n c.1, (hδ n c.1).symm.trans ((congrArg (tI n) c.2).trans (hy n))⟩)
    (fun n => Subtype.finite)
    (fun n => by
      obtain ⟨c, hc⟩ := hjδ n (p n (x n)) (hjy n)
      exact ⟨⟨c, hc⟩⟩)
  have hcomp : ∀ n, tC n (s (n + 1)).1 = (s n).1 := fun n => congrArg Subtype.val (hs n)
  have hNc : ∀ n, N • (s n).1 = 0 := hC (fun n => (s n).1) hcomp
  have hpN : ∀ n, p n (N • x n) = 0 := fun n => by
    have h2 : δ n (s n).1 = p n (x n) := (s n).2
    rw [map_nsmul, ← h2, ← map_nsmul, hNc n, map_zero]
  intro n
  obtain ⟨m, hm⟩ := hpro n
  obtain ⟨z, hz⟩ := hpk (n + m) _ (hpN (n + m))
  rw [← iterT_compat tX x hx m n, ← map_nsmul, ← hz, iterT_natural tK tX kk hk m n z, hm z,
    map_zero]

/-- `torsion_of_coeff_sequence` when every transition of `K` vanishes. -/
theorem torsion_of_coeff_sequence_of_transition_zero [∀ n, Finite (C n)]
    (tX : ∀ n, X (n + 1) →+ X n) (tI : ∀ n, I (n + 1) →+ I n)
    (tK : ∀ n, K (n + 1) →+ K n) (tC : ∀ n, C (n + 1) →+ C n)
    (p : ∀ n, X n →+ I n) (j : ∀ n, I n →+ X n) (kk : ∀ n, K n →+ X n)
    (δ : ∀ n, C n →+ I n) (μ : ∀ n, X n →+ X n)
    (hμ : ∀ n x, j n (p n x) = μ n x)
    (hpk : ∀ n x, p n x = 0 → ∃ y, kk n y = x)
    (hjδ : ∀ n i, j n i = 0 → ∃ c, δ n c = i)
    (hp : ∀ n x, tI n (p (n + 1) x) = p n (tX n x))
    (hk : ∀ n y, tX n (kk (n + 1) y) = kk n (tK n y))
    (hδ : ∀ n c, tI n (δ (n + 1) c) = δ n (tC n c))
    (htK : ∀ n y, tK n y = 0)
    (N : ℕ) (hC : ∀ c : ∀ n, C n, (∀ n, tC n (c (n + 1)) = c n) → ∀ n, N • c n = 0)
    (x : ∀ n, X n) (hx : ∀ n, tX n (x (n + 1)) = x n) (ha : ∀ n, μ n (x n) = 0) :
    ∀ n, N • x n = 0 :=
  torsion_of_coeff_sequence tX tI tK tC p j kk δ μ hμ hpk hjδ hp hk hδ
    (iterT_eq_zero_of_transition_zero tK htK) N hC x hx ha

/-- `torsion_of_coeff_sequence` when every `m`-fold transition of `K` vanishes. -/
theorem torsion_of_coeff_sequence_of_iter_zero [∀ n, Finite (C n)]
    (tX : ∀ n, X (n + 1) →+ X n) (tI : ∀ n, I (n + 1) →+ I n)
    (tK : ∀ n, K (n + 1) →+ K n) (tC : ∀ n, C (n + 1) →+ C n)
    (p : ∀ n, X n →+ I n) (j : ∀ n, I n →+ X n) (kk : ∀ n, K n →+ X n)
    (δ : ∀ n, C n →+ I n) (μ : ∀ n, X n →+ X n)
    (hμ : ∀ n x, j n (p n x) = μ n x)
    (hpk : ∀ n x, p n x = 0 → ∃ y, kk n y = x)
    (hjδ : ∀ n i, j n i = 0 → ∃ c, δ n c = i)
    (hp : ∀ n x, tI n (p (n + 1) x) = p n (tX n x))
    (hk : ∀ n y, tX n (kk (n + 1) y) = kk n (tK n y))
    (hδ : ∀ n c, tI n (δ (n + 1) c) = δ n (tC n c))
    (m : ℕ) (hm : ∀ n (y : K (n + m)), iterT tK m n y = 0)
    (N : ℕ) (hC : ∀ c : ∀ n, C n, (∀ n, tC n (c (n + 1)) = c n) → ∀ n, N • c n = 0)
    (x : ∀ n, X n) (hx : ∀ n, tX n (x (n + 1)) = x n) (ha : ∀ n, μ n (x n) = 0) :
    ∀ n, N • x n = 0 :=
  torsion_of_coeff_sequence tX tI tK tC p j kk δ μ hμ hpk hjδ hp hk hδ
    (iterT_eq_zero_of_iter_zero tK m hm) N hC x hx ha

end CoeffSequence

/-! ## Part B: torsion `ℤ₂`-modules -/

section TwoAdic

/-- Every nonzero `2`-adic integer is a unit times a power of `2`. -/
theorem exists_unit_mul_two_pow {r : ℤ_[2]} (hr : r ≠ 0) :
    ∃ (u : ℤ_[2]ˣ) (v : ℕ), r = (u : ℤ_[2]) * 2 ^ v := by
  refine ⟨PadicInt.unitCoeff hr, r.valuation, ?_⟩
  have h := PadicInt.unitCoeff_spec hr
  rw [Nat.cast_ofNat] at h
  exact h

theorem two_pow_smul_eq_zero_of_smul_eq_zero {M : Type u₁} [AddCommGroup M]
    [Module ℤ_[2] M] {m : M} {r : ℤ_[2]} (hr : r ≠ 0) (hm : r • m = 0) :
    ∃ v : ℕ, (2 : ℤ_[2]) ^ v • m = 0 := by
  obtain ⟨u, v, rfl⟩ := exists_unit_mul_two_pow hr
  refine ⟨v, ?_⟩
  have h : ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • (((u : ℤ_[2]) * 2 ^ v) • m) = 0 := by
    rw [hm, smul_zero]
  rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h

/-- A finitely generated `ℤ₂`-module all of whose elements are torsion is killed by a
power of `2`. -/
theorem exists_two_pow_smul_eq_zero {M : Type u₁} [AddCommGroup M] [Module ℤ_[2] M]
    [Module.Finite ℤ_[2] M] (h : ∀ m : M, ∃ r : ℤ_[2], r ≠ 0 ∧ r • m = 0) :
    ∃ k : ℕ, ∀ m : M, (2 : ℤ_[2]) ^ k • m = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[2]) (M := M)
  have hv : ∀ g : M, ∃ v : ℕ, (2 : ℤ_[2]) ^ v • g = 0 := fun g => by
    obtain ⟨r, hr, hg⟩ := h g
    exact two_pow_smul_eq_zero_of_smul_eq_zero hr hg
  choose v hv using hv
  refine ⟨s.sup v, fun m => ?_⟩
  have hle : Submodule.span ℤ_[2] (s : Set M) ≤
      LinearMap.ker ((2 : ℤ_[2]) ^ s.sup v • LinearMap.id) := by
    rw [Submodule.span_le]
    intro g hg
    have h1 : v g ≤ s.sup v := Finset.le_sup (f := v) hg
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply,
      ← Nat.sub_add_cancel h1, pow_add, mul_smul, hv g, smul_zero]
  have hm : m ∈ Submodule.span ℤ_[2] (s : Set M) := by
    rw [hs]
    exact Submodule.mem_top
  have h2 := hle hm
  rwa [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at h2

/-- `exists_two_pow_smul_eq_zero` with the natural-number scalar action. -/
theorem exists_two_pow_nsmul_eq_zero {M : Type u₁} [AddCommGroup M] [Module ℤ_[2] M]
    [Module.Finite ℤ_[2] M] (h : ∀ m : M, ∃ r : ℤ_[2], r ≠ 0 ∧ r • m = 0) :
    ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0 := by
  obtain ⟨k, hk⟩ := exists_two_pow_smul_eq_zero h
  refine ⟨k, fun m => ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat]
  exact hk m

/-- The submodule of elements fixed by every `σ g`. -/
def fixedSubmodule {R : Type u₁} {G : Type u₂} {N : Type u₃} [Semiring R]
    [AddCommMonoid N] [Module R N] (σ : G → N →ₗ[R] N) : Submodule R N where
  carrier := {m | ∀ g, σ g m = m}
  add_mem' := by
    intro a b ha hb g
    rw [map_add, ha g, hb g]
  zero_mem' := fun g => map_zero (σ g)
  smul_mem' := by
    intro c m hm g
    rw [map_smul, hm g]

theorem mem_fixedSubmodule {R : Type u₁} {G : Type u₂} {N : Type u₃} [Semiring R]
    [AddCommMonoid N] [Module R N] (σ : G → N →ₗ[R] N) {m : N} :
    m ∈ fixedSubmodule σ ↔ ∀ g, σ g m = m :=
  Iff.rfl

variable {G : Type u₁} {N : Type u₂} {N' : Type u₃} [AddCommGroup N] [Module ℤ_[2] N]
  [AddCommGroup N']

/-- A fixed element is torsion when an equivariant map with torsion kernel sends it into a
target without nonzero fixed vectors. -/
theorem isTorsion_of_fixed (σ : G → N →ₗ[ℤ_[2]] N) (σ' : G → N' →+ N') (ι : N →+ N')
    (hι : ∀ g m, ι (σ g m) = σ' g (ι m))
    (hker : ∀ m, ι m = 0 → ∃ r : ℤ_[2], r ≠ 0 ∧ r • m = 0)
    (hN' : ∀ v, (∀ g, σ' g v = v) → v = 0) {m : N} (hm : ∀ g, σ g m = m) :
    ∃ r : ℤ_[2], r ≠ 0 ∧ r • m = 0 :=
  hker m (hN' (ι m) fun g => by rw [← hι, hm])

/-- If the fixed submodule is finitely generated, it is killed by a power of `2`. -/
theorem exists_two_pow_smul_eq_zero_of_fixed (σ : G → N →ₗ[ℤ_[2]] N)
    (σ' : G → N' →+ N') (ι : N →+ N') [Module.Finite ℤ_[2] (fixedSubmodule σ)]
    (hι : ∀ g m, ι (σ g m) = σ' g (ι m))
    (hker : ∀ m, ι m = 0 → ∃ r : ℤ_[2], r ≠ 0 ∧ r • m = 0)
    (hN' : ∀ v, (∀ g, σ' g v = v) → v = 0) :
    ∃ k : ℕ, ∀ m ∈ fixedSubmodule σ, (2 : ℤ_[2]) ^ k • m = 0 := by
  obtain ⟨k, hk⟩ := exists_two_pow_smul_eq_zero (M := fixedSubmodule σ) fun m => by
    obtain ⟨r, hr, hrm⟩ :=
      isTorsion_of_fixed σ σ' ι hι hker hN' ((mem_fixedSubmodule σ).1 m.2)
    refine ⟨r, hr, Subtype.ext ?_⟩
    rw [Submodule.coe_smul, Submodule.coe_zero]
    exact hrm
  refine ⟨k, fun m hm => ?_⟩
  have h := congrArg Subtype.val (hk ⟨m, hm⟩)
  rwa [Submodule.coe_smul, Submodule.coe_zero] at h

/-- If `N` is finitely generated, its fixed submodule is killed by a power of `2`. -/
theorem exists_two_pow_smul_eq_zero_of_fixed_of_finite [Module.Finite ℤ_[2] N]
    (σ : G → N →ₗ[ℤ_[2]] N) (σ' : G → N' →+ N') (ι : N →+ N')
    (hι : ∀ g m, ι (σ g m) = σ' g (ι m))
    (hker : ∀ m, ι m = 0 → ∃ r : ℤ_[2], r ≠ 0 ∧ r • m = 0)
    (hN' : ∀ v, (∀ g, σ' g v = v) → v = 0) :
    ∃ k : ℕ, ∀ m ∈ fixedSubmodule σ, (2 : ℤ_[2]) ^ k • m = 0 := by
  have : IsNoetherian ℤ_[2] N := isNoetherian_of_isNoetherianRing_of_finite ℤ_[2] N
  exact exists_two_pow_smul_eq_zero_of_fixed σ σ' ι hι hker hN'

/-- Version of `exists_two_pow_smul_eq_zero_of_fixed_of_finite` for a `ℚ₂`-linear action
on the target. -/
theorem exists_two_pow_smul_eq_zero_of_fixed_of_finite_linear [Module ℚ_[2] N']
    [Module.Finite ℤ_[2] N] (σ : G → N →ₗ[ℤ_[2]] N) (σ' : G → N' →ₗ[ℚ_[2]] N')
    (ι : N →+ N') (hι : ∀ g m, ι (σ g m) = σ' g (ι m))
    (hker : ∀ m, ι m = 0 → ∃ r : ℤ_[2], r ≠ 0 ∧ r • m = 0)
    (hN' : ∀ v, (∀ g, σ' g v = v) → v = 0) :
    ∃ k : ℕ, ∀ m ∈ fixedSubmodule σ, (2 : ℤ_[2]) ^ k • m = 0 :=
  exists_two_pow_smul_eq_zero_of_fixed_of_finite σ (fun g => (σ' g).toAddMonoidHom) ι hι
    hker hN'

end TwoAdic

end ZInQ.Contrib.MjTorsionFree
