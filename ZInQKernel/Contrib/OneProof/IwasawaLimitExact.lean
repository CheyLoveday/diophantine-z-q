module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.Artinian.Module

/-!
# Lane L3a: exactness of inverse limits of Mittag-Leffler systems of exact sequences

An `ℕ`-indexed inverse system of `R`-modules is a family `A n` with transition maps
`p n : A (n + 1) →ₗ A n`. Its inverse limit `seqLim p` is the submodule of compatible sequences
of `∏ₙ A n`, i.e. the kernel of `1 − s` (`seqOneSubShift`).

Main results.

* `seqOneSubShift_surjective_of_ML`: `lim¹` of a Mittag-Leffler subsystem vanishes: for a
  subsystem `S n ≤ A n` whose images stabilize (`SeqSubML`), every `c ∈ ∏ S n` is `(1 − s) z`
  with `z ∈ ∏ S n`.
* `seqLim_exact`: if `A n → B n → C n` is exact for every `n` and the system of kernels of
  `A n → B n` is Mittag-Leffler, then `lim A → lim B → lim C` is exact.
* `seqLim_exact_of_artinian`, `seqLim_exact_of_finite`: the kernel condition holds when every
  `A n` is Artinian, in particular when every `A n` is finite.
* `seqLim_exact_window`: the long exact form. For `Z n → A n → B n → C n` exact at `A n` and
  `B n` with the `Z`-system Mittag-Leffler, the limit is exact at `lim B`. Applied at each spot of
  a finite exact complex of systems with Mittag-Leffler terms, this gives exactness of the limit
  complex at every spot having two terms to its left; `seqLimMap_injective` covers the first spot.

Caveat on hypotheses: Mittag-Leffler for the `A`-system alone does not suffice for exactness at
`lim B` in a three-term sequence `A → B → C`. With `A n = ℤ` (identity transitions),
`B n = ℤ / 2ⁿ`, `C n = 0`, every level is exact, but `ℤ → lim B = ℤ₂` is not onto. What is needed
is the Mittag-Leffler condition on the kernels of `A n → B n`, which is implied by the
Mittag-Leffler condition on a system `Z` mapping onto those kernels (`seqLim_exact_window`).

Credit: the map `1 − s` and the successive lifting construction are restated from the
repository's `invlimOneSubShift` and `invlimOneSubShift_surjective` (lane RC11-even,
`FreeModels.lean`), here for arbitrary module systems and subsystems.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u v w

variable {R : Type u} [Ring R]

section System

variable {A : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  (p : ∀ n, A (n + 1) →ₗ[R] A n)

/-- The system as a functor `ℕᵒᵖ ⥤ ModuleCat R`. -/
def seqFunctor : ℕᵒᵖ ⥤ ModuleCat.{v} R :=
  Functor.ofOpSequence (X := fun n => ModuleCat.of R (A n)) (fun n => ModuleCat.ofHom (p n))

/-- The composite transition map `A m → A n` for `n ≤ m`. -/
def seqTr {n m : ℕ} (h : n ≤ m) : A m →ₗ[R] A n :=
  ((seqFunctor p).map (homOfLE h).op).hom

theorem seqTr_self {n : ℕ} (h : n ≤ n) (x : A n) : seqTr p h x = x := by
  have e : (homOfLE h).op = 𝟙 (Opposite.op n) := Subsingleton.elim _ _
  simp only [seqTr, e, CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  rfl

theorem seqTr_comp {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) (x : A k) :
    seqTr p h₁ (seqTr p h₂ x) = seqTr p (h₁.trans h₂) x := by
  have e : (homOfLE (h₁.trans h₂)).op = (homOfLE h₂).op ≫ (homOfLE h₁).op :=
    Subsingleton.elim _ _
  simp only [seqTr, e, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
  rfl

theorem seqTr_succ {n : ℕ} (h : n ≤ n + 1) (x : A (n + 1)) : seqTr p h x = p n x := by
  have := Functor.ofOpSequence_map_homOfLE_succ
    (X := fun n => ModuleCat.of R (A n)) (fun n => ModuleCat.ofHom (p n)) n
  simp only [seqTr, seqFunctor, this]
  rfl

/-- One step down from the bottom: `tr_{n ← m} = p n ∘ tr_{n+1 ← m}`. -/
theorem seqTr_eq_p_seqTr {n m : ℕ} (h : n ≤ m) (h' : n + 1 ≤ m) (x : A m) :
    seqTr p h x = p n (seqTr p h' x) := by
  rw [← seqTr_succ p (Nat.le_succ n), seqTr_comp]

/-- A subsystem: a family of submodules preserved by the transition maps. -/
def IsSeqSub (S : ∀ n, Submodule R (A n)) : Prop :=
  ∀ n x, x ∈ S (n + 1) → p n x ∈ S n

theorem seqTr_mem {S : ∀ n, Submodule R (A n)} (hS : IsSeqSub p S) {n m : ℕ} (h : n ≤ m) :
    ∀ x ∈ S m, seqTr p h x ∈ S n := by
  induction m, h using Nat.le_induction with
  | base => intro x hx; rw [seqTr_self]; exact hx
  | succ m hnm ih =>
      intro x hx
      rw [← seqTr_comp p hnm (Nat.le_succ m), seqTr_succ]
      exact ih _ (hS m x hx)

/-- The images of a subsystem at level `n` decrease with the source level. -/
theorem seqTr_map_antitone {S : ∀ n, Submodule R (A n)} (hS : IsSeqSub p S) {n k k' : ℕ}
    (h : n ≤ k) (h' : k ≤ k') :
    (S k').map (seqTr p (h.trans h')) ≤ (S k).map (seqTr p h) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨seqTr p h' x, seqTr_mem p hS h' x hx, seqTr_comp p h h' x⟩

/-- The Mittag-Leffler condition for a subsystem: for every `n` the images
`tr_{n ← k} (S k)` stabilize from some `m ≥ n` on. -/
def SeqSubML (S : ∀ n, Submodule R (A n)) : Prop :=
  ∀ n, ∃ m, ∃ hnm : n ≤ m, ∀ k (hmk : m ≤ k),
    (S m).map (seqTr p hnm) ≤ (S k).map (seqTr p (hnm.trans hmk))

/-- `1 − s` on `∏ₙ A n`: `(bₙ) ↦ (bₙ − p n bₙ₊₁)`. -/
def seqOneSubShift : (∀ n, A n) →ₗ[R] (∀ n, A n) :=
  LinearMap.id - LinearMap.pi fun n => p n ∘ₗ LinearMap.proj (n + 1)

@[simp]
theorem seqOneSubShift_apply (b : ∀ n, A n) (n : ℕ) :
    seqOneSubShift p b n = b n - p n (b (n + 1)) :=
  rfl

/-- The inverse limit: compatible sequences, the kernel of `1 − s`. -/
def seqLim : Submodule R (∀ n, A n) :=
  LinearMap.ker (seqOneSubShift p)

theorem mem_seqLim {x : ∀ n, A n} : x ∈ seqLim p ↔ ∀ n, p n (x (n + 1)) = x n := by
  simp only [seqLim, LinearMap.mem_ker, funext_iff, seqOneSubShift_apply, Pi.zero_apply]
  exact forall_congr' fun n => sub_eq_zero.trans eq_comm

/-- An index bound used in the proof of `seqOneSubShift_surjective_of_ML`. -/
def seqMLBound (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => m 0 + 1
  | n + 1 => max (seqMLBound m n) (m (n + 1) + (n + 2))

theorem seqMLBound_spec (m : ℕ → ℕ) (n : ℕ) :
    n < seqMLBound m n ∧ m n ≤ seqMLBound m n ∧ seqMLBound m n ≤ seqMLBound m (n + 1) := by
  cases n with
  | zero => simp only [seqMLBound]; omega
  | succ n =>
      simp only [seqMLBound]
      refine ⟨?_, ?_, le_max_left _ _⟩ <;> omega

/-- The transition map `A i → A n`, extended by zero when `i < n`. -/
def seqTrz (n i : ℕ) : A i →ₗ[R] A n :=
  if h : n ≤ i then seqTr p h else 0

theorem seqTrz_of_le {n i : ℕ} (h : n ≤ i) : seqTrz p n i = seqTr p h := by
  simp only [seqTrz, h, ↓reduceDIte]

/-- **`lim¹` of a Mittag-Leffler subsystem vanishes.** -/
theorem seqOneSubShift_surjective_of_ML {S : ∀ n, Submodule R (A n)} (hS : IsSeqSub p S)
    (hML : SeqSubML p S) (c : ∀ n, A n) (hc : ∀ n, c n ∈ S n) :
    ∃ z : ∀ n, A n, (∀ n, z n ∈ S n) ∧ seqOneSubShift p z = c := by
  classical
  choose m hm hML' using hML
  -- the stable images
  let V : ∀ n, Submodule R (A n) := fun n => (S (m n)).map (seqTr p (hm n))
  have hstab : ∀ n k (h : n ≤ k), m n ≤ k → (S k).map (seqTr p h) = V n := by
    intro n k h hk
    exact le_antisymm (seqTr_map_antitone p hS (hm n) hk) (hML' n k hk)
  have hVS : ∀ n, V n ≤ S n := by
    rintro n _ ⟨x, hx, rfl⟩
    exact seqTr_mem p hS (hm n) x hx
  -- the bound `M`
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, ∀ n, n < M n ∧ m n ≤ M n ∧ M n ≤ M (n + 1) :=
    ⟨seqMLBound m, seqMLBound_spec m⟩
  -- the correction `w`
  let w : ∀ n, A n := fun n => ∑ i ∈ Finset.Ico n (M n), seqTrz p n i (c i)
  let r : ∀ n, A n := fun n => ∑ i ∈ Finset.Ico (M n) (M (n + 1)), seqTrz p n i (c i)
  have hwS : ∀ n, w n ∈ S n := by
    intro n
    refine Submodule.sum_mem _ fun i hi => ?_
    have hni : n ≤ i := (Finset.mem_Ico.mp hi).1
    rw [seqTrz_of_le p hni]
    exact seqTr_mem p hS hni _ (hc i)
  have hrV : ∀ n, r n ∈ V n := by
    intro n
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' := Finset.mem_Ico.mp hi
    have hni : n ≤ i := by have := (hM n).1; omega
    rw [seqTrz_of_le p hni, ← hstab n i hni (by have := (hM n).2.1; omega)]
    exact Submodule.mem_map_of_mem (hc i)
  have hpw : ∀ n, p n (w (n + 1)) =
      ∑ i ∈ Finset.Ico (n + 1) (M (n + 1)), seqTrz p n i (c i) := by
    intro n
    simp only [w, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hni : n + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [seqTrz_of_le p hni, seqTrz_of_le p (Nat.le_of_succ_le hni),
      seqTr_eq_p_seqTr p (Nat.le_of_succ_le hni) hni]
  have hw : ∀ n, w n - p n (w (n + 1)) = c n - r n := by
    intro n
    have h1 : n < M n := (hM n).1
    have h3 : M n ≤ M (n + 1) := (hM n).2.2
    have hwn : w n = c n + ∑ i ∈ Finset.Ico (n + 1) (M n), seqTrz p n i (c i) := by
      simp only [w]
      rw [Finset.sum_eq_sum_Ico_succ_bot h1, seqTrz_of_le p le_rfl, seqTr_self]
    rw [hpw, hwn, ← Finset.sum_Ico_consecutive _ (Nat.succ_le_of_lt h1) h3]
    abel
  -- the stable images form a system with surjective transitions
  have hlift : ∀ n (v : A n), v ∈ V n → ∃ u : A (n + 1), u ∈ V (n + 1) ∧ p n u = v := by
    intro n v hv
    have hK1 : n + 1 ≤ max (m n) (m (n + 1)) := (hm (n + 1)).trans (le_max_right _ _)
    have hK0 : n ≤ max (m n) (m (n + 1)) := Nat.le_of_succ_le hK1
    rw [← hstab n _ hK0 (le_max_left _ _)] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    refine ⟨seqTr p hK1 x, ?_, (seqTr_eq_p_seqTr p hK0 hK1 x).symm⟩
    rw [← hstab (n + 1) _ hK1 (le_max_right _ _)]
    exact Submodule.mem_map_of_mem hx
  choose g hgV hgp using hlift
  -- successive lifting inside the stable images
  let zz : ∀ n, {x : A n // x ∈ V n} := fun n =>
    Nat.rec (motive := fun n => {x : A n // x ∈ V n}) ⟨0, (V 0).zero_mem⟩
      (fun n zn => ⟨g n (zn.1 - r n) (sub_mem zn.2 (hrV n)), hgV _ _ _⟩) n
  have hzz : ∀ n, p n (zz (n + 1)).1 = (zz n).1 - r n := fun n => hgp _ _ _
  refine ⟨fun n => w n + (zz n).1, fun n => add_mem (hwS n) (hVS n (zz n).2), ?_⟩
  funext n
  rw [seqOneSubShift_apply, map_add, hzz]
  have := hw n
  rw [sub_eq_iff_eq_add] at this ⊢
  rw [this]
  abel

end System

section Maps

variable {A : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  {B : ℕ → Type w} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
  (pA : ∀ n, A (n + 1) →ₗ[R] A n) (pB : ∀ n, B (n + 1) →ₗ[R] B n)

/-- A map of systems commutes with the transition maps. -/
def IsSeqHom (f : ∀ n, A n →ₗ[R] B n) : Prop :=
  ∀ n x, f n (pA n x) = pB n (f (n + 1) x)

/-- The componentwise map `∏ₙ A n → ∏ₙ B n`. -/
def seqProdMap (f : ∀ n, A n →ₗ[R] B n) : (∀ n, A n) →ₗ[R] (∀ n, B n) :=
  LinearMap.pi fun n => f n ∘ₗ LinearMap.proj n

@[simp]
theorem seqProdMap_apply (f : ∀ n, A n →ₗ[R] B n) (x : ∀ n, A n) (n : ℕ) :
    seqProdMap f x n = f n (x n) :=
  rfl

/-- The induced map of inverse limits. -/
def seqLimMap (f : ∀ n, A n →ₗ[R] B n) (hf : IsSeqHom pA pB f) :
    seqLim pA →ₗ[R] seqLim pB :=
  (seqProdMap f).restrict fun x hx => by
    rw [mem_seqLim] at hx ⊢
    intro n
    rw [seqProdMap_apply, seqProdMap_apply, ← hf, hx]

@[simp]
theorem seqLimMap_apply_coe (f : ∀ n, A n →ₗ[R] B n) (hf : IsSeqHom pA pB f)
    (x : seqLim pA) (n : ℕ) : (seqLimMap pA pB f hf x : ∀ n, B n) n = f n ((x : ∀ n, A n) n) :=
  rfl

/-- Limits preserve injectivity. -/
theorem seqLimMap_injective (f : ∀ n, A n →ₗ[R] B n) (hf : IsSeqHom pA pB f)
    (hinj : ∀ n, Function.Injective (f n)) : Function.Injective (seqLimMap pA pB f hf) := by
  intro x y hxy
  apply Subtype.ext
  funext n
  exact hinj n (congrFun (congrArg Subtype.val hxy) n)

/-- Maps of systems commute with the composite transitions. -/
theorem seqTr_natural (f : ∀ n, A n →ₗ[R] B n) (hf : IsSeqHom pA pB f) {n m : ℕ}
    (h : n ≤ m) (x : A m) : f n (seqTr pA h x) = seqTr pB h (f m x) := by
  induction m, h using Nat.le_induction with
  | base => rw [seqTr_self, seqTr_self]
  | succ m hnm ih =>
      rw [← seqTr_comp pA hnm (Nat.le_succ m), ← seqTr_comp pB hnm (Nat.le_succ m),
        seqTr_succ, seqTr_succ, ih, hf]

/-- The kernels of a map of systems form a subsystem. -/
theorem isSeqSub_ker (f : ∀ n, A n →ₗ[R] B n) (hf : IsSeqHom pA pB f) :
    IsSeqSub pA fun n => LinearMap.ker (f n) := by
  intro n x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hf, hx, map_zero]

/-- The images of a subsystem under a map of systems form a subsystem. -/
theorem isSeqSub_map (f : ∀ n, A n →ₗ[R] B n) (hf : IsSeqHom pA pB f)
    {S : ∀ n, Submodule R (A n)} (hS : IsSeqSub pA S) :
    IsSeqSub pB fun n => (S n).map (f n) := by
  rintro n _ ⟨x, hx, rfl⟩
  exact ⟨pA n x, hS n x hx, hf n x⟩

/-- The image of a Mittag-Leffler subsystem under a map of systems is Mittag-Leffler. -/
theorem seqSubML_map (f : ∀ n, A n →ₗ[R] B n) (hf : IsSeqHom pA pB f)
    {S : ∀ n, Submodule R (A n)} (hML : SeqSubML pA S) :
    SeqSubML pB fun n => (S n).map (f n) := by
  intro n
  obtain ⟨m, hnm, hm⟩ := hML n
  refine ⟨m, hnm, fun k hmk => ?_⟩
  have key : ∀ j (h : n ≤ j), ((S j).map (f j)).map (seqTr pB h) =
      ((S j).map (seqTr pA h)).map (f n) := by
    intro j h
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext x
    exact (seqTr_natural pA pB f hf h x).symm
  rw [key, key]
  exact Submodule.map_mono (hm k hmk)

end Maps

section Artinian

variable {A : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  (p : ∀ n, A (n + 1) →ₗ[R] A n)

/-- Every subsystem of a system of Artinian modules is Mittag-Leffler. -/
theorem seqSubML_of_artinian [∀ n, IsArtinian R (A n)] {S : ∀ n, Submodule R (A n)}
    (hS : IsSeqSub p S) : SeqSubML p S := by
  intro n
  let F : ℕ →o (Submodule R (A n))ᵒᵈ :=
    ⟨fun j => OrderDual.toDual ((S (n + j)).map (seqTr p (Nat.le_add_right n j))),
      fun j j' hjj' => seqTr_map_antitone p hS (Nat.le_add_right n j) (by omega)⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes F
  refine ⟨n + N, Nat.le_add_right n N, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right n N) hk)
  have := hN j (by omega)
  exact le_of_eq (congrArg OrderDual.ofDual this)

/-- Every subsystem of a system of finite modules is Mittag-Leffler. -/
theorem seqSubML_of_finite (hfin : ∀ n, Finite (A n)) {S : ∀ n, Submodule R (A n)}
    (hS : IsSeqSub p S) : SeqSubML p S :=
  @seqSubML_of_artinian R _ A _ _ p (fun n => @isArtinian_of_finite R (A n) _ _ _ (hfin n)) S hS

/-- The whole system is a subsystem. -/
theorem isSeqSub_top : IsSeqSub p fun n => (⊤ : Submodule R (A n)) :=
  fun _ _ _ => Submodule.mem_top

end Artinian

section Exact

variable {A : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  {B : ℕ → Type w} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
  {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
  (pA : ∀ n, A (n + 1) →ₗ[R] A n) (pB : ∀ n, B (n + 1) →ₗ[R] B n)
  (pC : ∀ n, C (n + 1) →ₗ[R] C n)
  (f : ∀ n, A n →ₗ[R] B n) (g : ∀ n, B n →ₗ[R] C n)
  (hf : IsSeqHom pA pB f) (hg : IsSeqHom pB pC g)

/-- **Exactness of the limit of exact sequences with Mittag-Leffler kernels.** -/
theorem seqLim_exact (hex : ∀ n, Function.Exact (f n) (g n))
    (hK : SeqSubML pA fun n => LinearMap.ker (f n)) :
    Function.Exact (seqLimMap pA pB f hf) (seqLimMap pB pC g hg) := by
  intro x
  constructor
  · intro hx
    have hx0 : ∀ n, g n ((x : ∀ n, B n) n) = 0 := fun n =>
      congrFun (congrArg Subtype.val hx) n
    -- lift levelwise
    have hpre : ∀ n, ∃ y : A n, f n y = (x : ∀ n, B n) n := fun n => (hex n _).mp (hx0 n)
    choose y hy using hpre
    have hxl : ∀ n, pB n ((x : ∀ n, B n) (n + 1)) = (x : ∀ n, B n) n :=
      (mem_seqLim pB).mp x.2
    -- the defect `(1 − s) y` lies in the kernels
    have hc : ∀ n, seqOneSubShift pA y n ∈ LinearMap.ker (f n) := by
      intro n
      rw [LinearMap.mem_ker, seqOneSubShift_apply, map_sub, hf, hy, hy, hxl, sub_self]
    obtain ⟨z, hzK, hz⟩ := seqOneSubShift_surjective_of_ML pA (isSeqSub_ker pA pB f hf) hK
      (seqOneSubShift pA y) hc
    have hyz : y - z ∈ seqLim pA := by
      rw [seqLim, LinearMap.mem_ker, map_sub, hz, sub_self]
    refine ⟨⟨y - z, hyz⟩, Subtype.ext (funext fun n => ?_)⟩
    show f n ((y - z) n) = (x : ∀ n, B n) n
    rw [Pi.sub_apply, map_sub, hy, LinearMap.mem_ker.mp (hzK n), sub_zero]
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    funext n
    rw [seqLimMap_apply_coe, seqLimMap_apply_coe]
    exact (hex n _).mpr ⟨_, rfl⟩

/-- Exactness of the limit when every `A n` is Artinian. -/
theorem seqLim_exact_of_artinian [∀ n, IsArtinian R (A n)]
    (hex : ∀ n, Function.Exact (f n) (g n)) :
    Function.Exact (seqLimMap pA pB f hf) (seqLimMap pB pC g hg) :=
  seqLim_exact pA pB pC f g hf hg hex (seqSubML_of_artinian pA (isSeqSub_ker pA pB f hf))

/-- Exactness of the limit when every `A n` is finite. -/
theorem seqLim_exact_of_finite (hfin : ∀ n, Finite (A n))
    (hex : ∀ n, Function.Exact (f n) (g n)) :
    Function.Exact (seqLimMap pA pB f hf) (seqLimMap pB pC g hg) :=
  seqLim_exact pA pB pC f g hf hg hex (seqSubML_of_finite pA hfin (isSeqSub_ker pA pB f hf))

/-- **Long exact form.** For `Z n → A n → B n → C n` exact at `A n` and `B n`, with the
`Z`-system Mittag-Leffler, the limit is exact at `lim B`. -/
theorem seqLim_exact_window {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module R (Z n)]
    (pZ : ∀ n, Z (n + 1) →ₗ[R] Z n) (d : ∀ n, Z n →ₗ[R] A n) (hd : IsSeqHom pZ pA d)
    (hZ : SeqSubML pZ fun n => (⊤ : Submodule R (Z n)))
    (hexA : ∀ n, Function.Exact (d n) (f n)) (hexB : ∀ n, Function.Exact (f n) (g n)) :
    Function.Exact (seqLimMap pA pB f hf) (seqLimMap pB pC g hg) := by
  refine seqLim_exact pA pB pC f g hf hg hexB ?_
  have hker : (fun n => LinearMap.ker (f n)) = fun n => (⊤ : Submodule R (Z n)).map (d n) := by
    funext n
    rw [Submodule.map_top]
    exact ((hexA n).linearMap_ker_eq).trans rfl
  rw [hker]
  exact seqSubML_map pZ pA d hd hZ

end Exact

end ZInQ.Manuscript.RC.IwasawaLimit
