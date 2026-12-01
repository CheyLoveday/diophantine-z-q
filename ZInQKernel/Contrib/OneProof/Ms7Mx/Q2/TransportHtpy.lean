import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Cochains

/-!
# Conjugation acts trivially on continuous cochains, up to an explicit homotopy

For a topological group `G`, a commutative ring `k`, a topological `k`-module `M` with a
continuous `G`-action and `s ∈ G`, conjugation by `s` on continuous inhomogeneous cochains,
`(c_s f)(x₁, …, xₙ) = s • f(s⁻¹x₁s, …, s⁻¹xₙs)`, is the cochain map of the compatible pair
`(x ↦ s⁻¹xs, m ↦ s • m)`. It is chain homotopic to the identity: with `H₀ = 0` and
```
(H_{n+1} F)(x₁, …, xₙ) = ∑_{i=0}^{n} (-1)^i F(x₁, …, x_i, s, s⁻¹x_{i+1}s, …, s⁻¹xₙs),
```
one has `c_s - id = d ∘ H + H ∘ d` in every degree. In particular conjugation induces the
identity on continuous cohomology (Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
Ch. I §5, the action of `G` on its own cohomology is trivial).

The combinatorics is done on sequences `ℕ → G` (insertion `trInsS`, contraction `trCtrS`) and an
abstract double-sum identity (`trDoubleSumRange`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open CategoryTheory Finset ZInQ.Manuscript.RC.SelmerComplex

universe u

section Seq

variable {G : Type u} [Group G]

/-- Insert `s` at position `i` of a sequence, conjugating the later entries by `s`. -/
def trInsS (s : G) (i : ℕ) (X : ℕ → G) (m : ℕ) : G :=
  if m < i then X m else if m = i then s else s⁻¹ * X (m - 1) * s

/-- Multiply the entries `j` and `j + 1` of a sequence. -/
def trCtrS (j : ℕ) (X : ℕ → G) (m : ℕ) : G :=
  if m < j then X m else if m = j then X m * X (m + 1) else X (m + 1)

/-- A tuple read as a sequence, padded by `1`. -/
def trSeq {n : ℕ} (x : Fin n → G) (m : ℕ) : G := if h : m < n then x ⟨m, h⟩ else 1

/-- The first `n` entries of a sequence. -/
def trTup (n : ℕ) (X : ℕ → G) : Fin n → G := fun l => X l

/-- The tuple `(x₁, …, x_i, s, s⁻¹x_{i+1}s, …, s⁻¹xₙs)` (positions counted from `0`). -/
def trIns (s : G) {n : ℕ} (i : ℕ) (x : Fin n → G) : Fin (n + 1) → G :=
  trTup (n + 1) (trInsS s i (trSeq x))

/-- `Fin.contractNth j (· * ·)` with a natural-number index. -/
def trCtr {n : ℕ} (j : ℕ) (g : Fin (n + 1) → G) : Fin n → G := fun l =>
  if (l : ℕ) < j then g l.castSucc else if (l : ℕ) = j then g l.castSucc * g l.succ else g l.succ

theorem trCtr_eq_contractNth {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → G) :
    Fin.contractNth j (· * ·) g = trCtr (j : ℕ) g :=
  rfl

theorem trSeq_trTup {n m : ℕ} (X : ℕ → G) (h : m < n) : trSeq (trTup n X) m = X m := by
  simp [trSeq, trTup, h]

theorem trTup_trSeq {n : ℕ} (x : Fin n → G) : trTup n (trSeq x) = x := by
  funext l
  simp [trSeq, trTup, l.isLt]

theorem trSeq_succ {n : ℕ} (x : Fin (n + 1) → G) :
    trSeq (fun l : Fin n => x l.succ) = fun m => trSeq x (m + 1) := by
  funext m
  simp only [trSeq]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem trCtr_eq {n : ℕ} (j : ℕ) (g : Fin (n + 1) → G) :
    trCtr j g = trTup n (trCtrS j (trSeq g)) := by
  funext l
  have h1 : (l : ℕ) < n + 1 := by omega
  have h2 : (l : ℕ) + 1 < n + 1 := by omega
  simp only [trCtr, trTup, trCtrS, trSeq, h1, h2, ↓reduceDIte]
  rfl

theorem trCtrS_local {n : ℕ} (j : ℕ) (Y : ℕ → G) :
    trTup n (trCtrS j (trSeq (trTup (n + 1) Y))) = trTup n (trCtrS j Y) := by
  funext l
  have h1 : (l : ℕ) < n + 1 := by omega
  have h2 : (l : ℕ) + 1 < n + 1 := by omega
  simp only [trTup, trCtrS, trSeq_trTup _ h1, trSeq_trTup _ h2]

theorem trInsS_local (s : G) {n i : ℕ} (hi : i ≤ n) (Y : ℕ → G) :
    trTup (n + 1) (trInsS s i (trSeq (trTup n Y))) = trTup (n + 1) (trInsS s i Y) := by
  funext l
  simp only [trTup, trInsS]
  split_ifs with h1 h2
  · exact trSeq_trTup _ (by omega)
  · rfl
  · rw [trSeq_trTup _ (by omega)]

/-! Identities between insertions and contractions (all positions). -/

theorem trCtrS_insS_lo (s : G) (X : ℕ → G) {i j : ℕ} (h : j + 1 ≤ i) :
    trCtrS j (trInsS s (i + 1) X) = trInsS s i (trCtrS j X) := by
  funext m
  simp only [trCtrS, trInsS]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 3; omega)

theorem trCtrS_insS_hi (s : G) (X : ℕ → G) {i j : ℕ} (h : i ≤ j) :
    trCtrS (j + 1) (trInsS s i X) = trInsS s i (trCtrS j X) := by
  funext m
  simp only [trCtrS, trInsS]
  split_ifs <;> first
    | rfl
    | (exfalso; omega)
    | (congr 3; omega)
    | (obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
       simp only [Nat.add_sub_cancel]
       group)

theorem trCtrS_insS_diag (s : G) (X : ℕ → G) (i : ℕ) :
    trCtrS i (trInsS s i X) = trCtrS i (trInsS s (i + 1) X) := by
  funext m
  simp only [trCtrS, trInsS]
  split_ifs <;> first
    | rfl
    | (exfalso; omega)
    | (congr 3; omega)
    | ((try simp only [Nat.add_sub_cancel]); group)

theorem trInsS_succ (s : G) (X : ℕ → G) (i m : ℕ) :
    trInsS s (i + 1) X (m + 1) = trInsS s i (fun t => X (t + 1)) m := by
  simp only [trInsS]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 3; omega)

end Seq

/-! ### An abstract double-sum identity -/

/-- The cancellation behind the homotopy identity: if `a i j` (contraction at `j` after
insertion at `i`) and `b i j` (insertion after contraction) satisfy the face relations, the two
signed double sums add up to `-a N N`. -/
theorem trDoubleSumRange {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (a b : ℕ → ℕ → A) : ∀ N : ℕ,
    (∀ i j, j + 1 ≤ i → i + 1 ≤ N → a (i + 1) j = b i j) →
    (∀ i, i < N → a i i = a (i + 1) i) →
    (∀ i j, i ≤ j → j + 1 ≤ N → a i (j + 1) = b i j) →
    (∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), (-1 : k) ^ i • (-1 : k) ^ (j + 1) • a i j) +
      (∑ j ∈ range N, ∑ i ∈ range N, (-1 : k) ^ (j + 1) • (-1 : k) ^ i • b i j) = -a N N
  | 0, _, _, _ => by simp
  | N + 1, h1, h2, h3 => by
    have ih := trDoubleSumRange (k := k) a b N (fun i j hj hi => h1 i j hj (by omega))
      (fun i hi => h2 i (by omega)) (fun i j hij hj => h3 i j hij (by omega))
    have e3 : ∑ i ∈ range N, (-1 : k) ^ i • (-1 : k) ^ (N + 1 + 1) • a i (N + 1) =
        -∑ i ∈ range N, (-1 : k) ^ (N + 1) • (-1 : k) ^ i • b i N := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [h3 i N (by simp at hi; omega) le_rfl]
      module
    have e7 : ∑ j ∈ range N, (-1 : k) ^ (N + 1) • (-1 : k) ^ (j + 1) • a (N + 1) j =
        -∑ j ∈ range N, (-1 : k) ^ (j + 1) • (-1 : k) ^ N • b N j := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [h1 N j (by simp at hj; omega) le_rfl]
      module
    have e6 := h3 N N le_rfl le_rfl
    have e8 := h2 N (by omega)
    have hsq : (-1 : k) ^ N * (-1 : k) ^ N = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp only [sum_range_succ, sum_add_distrib] at ih ⊢
    rw [e3, e7, e6, ← e8]
    linear_combination (norm := module) ih + hsq • a N N - hsq • a (N + 1) (N + 1)

/-- `trDoubleSumRange` with sums over `Fin`. -/
theorem trDoubleSum {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (a b : ℕ → ℕ → A) (N : ℕ) (h1 : ∀ i j, j + 1 ≤ i → i + 1 ≤ N → a (i + 1) j = b i j)
    (h2 : ∀ i, i < N → a i i = a (i + 1) i)
    (h3 : ∀ i j, i ≤ j → j + 1 ≤ N → a i (j + 1) = b i j) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (-1 : k) ^ (i : ℕ) • (-1 : k) ^ ((j : ℕ) + 1) • a i j) +
      (∑ j : Fin N, ∑ i : Fin N, (-1 : k) ^ ((j : ℕ) + 1) • (-1 : k) ^ (i : ℕ) • b i j) =
        -a N N := by
  simpa only [Finset.sum_range] using trDoubleSumRange (k := k) a b N h1 h2 h3

/-! ### The homotopy identity on raw cochains -/

section Raw

variable {G : Type u} [Group G]

theorem trCtr_trIns (s : G) {n : ℕ} (i j : ℕ) (x : Fin (n + 1) → G) :
    trCtr j (trIns s i x) = trTup (n + 1) (trCtrS j (trInsS s i (trSeq x))) := by
  rw [trCtr_eq, trIns, trCtrS_local]

theorem trIns_trCtr (s : G) {n i : ℕ} (hi : i ≤ n) (j : ℕ) (x : Fin (n + 1) → G) :
    trIns s i (trCtr j x) = trTup (n + 1) (trInsS s i (trCtrS j (trSeq x))) := by
  rw [trIns, trCtr_eq, trInsS_local s hi]

theorem trCtr_trIns_last (s : G) {n : ℕ} (x : Fin (n + 1) → G) :
    trCtr (n + 1) (trIns s (n + 1) x) = x := by
  rw [trCtr_trIns]
  funext l
  simp [trTup, trCtrS, trInsS, trSeq, l.isLt]

theorem trIns_zero_zero (s : G) {n : ℕ} (x : Fin n → G) : trIns s 0 x 0 = s := by
  simp [trIns, trTup, trInsS]

theorem trIns_zero_succ (s : G) {n : ℕ} (x : Fin n → G) (l : Fin n) :
    trIns s 0 x l.succ = s⁻¹ * x l * s := by
  simp [trIns, trTup, trInsS, trSeq, l.isLt]

theorem trIns_succ_zero (s : G) {n : ℕ} (i : ℕ) (x : Fin (n + 1) → G) :
    trIns s (i + 1) x 0 = x 0 := by
  simp [trIns, trTup, trInsS, trSeq]

theorem trIns_succ_succ (s : G) {n : ℕ} (i : ℕ) (x : Fin (n + 1) → G) (l : Fin (n + 1)) :
    trIns s (i + 1) x l.succ = trIns s i (fun t => x t.succ) l := by
  simp only [trIns, trTup, Fin.val_succ, trInsS_succ, trSeq_succ]

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M] [Module k M]
  [DistribMulAction G M] [SMulCommClass G k M]

variable (k) in
/-- The homotopy on raw cochains:
`(H F)(x) = ∑_{i=0}^{n} (-1)^i F(x₁, …, x_i, s, s⁻¹x_{i+1}s, …, s⁻¹xₙs)`. -/
def trHtpyFun (s : G) {n : ℕ} (F : (Fin (n + 1) → G) → M) (x : Fin n → G) : M :=
  ∑ i : Fin (n + 1), (-1 : k) ^ (i : ℕ) • F (trIns s i x)

variable (k) in
/-- The inhomogeneous differential on raw cochains (Mathlib's formula). -/
def trDFun {n : ℕ} (F : (Fin n → G) → M) (g : Fin (n + 1) → G) : M :=
  g 0 • F (fun i => g i.succ) + ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • F (trCtr j g)

/-- **The homotopy identity in degree `n + 1`** on raw cochains:
`d (H F) + H (d F) = c_s F - F`. -/
theorem trHtpyFun_comm (s : G) {n : ℕ} (F : (Fin (n + 1) → G) → M) (x : Fin (n + 1) → G) :
    trDFun k (trHtpyFun k s F) x + trHtpyFun k s (trDFun k F) x =
      s • F (fun l => s⁻¹ * x l * s) - F x := by
  have hA : ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • (trIns s i x 0 •
      F (fun l => trIns s i x l.succ)) =
      s • F (fun l => s⁻¹ * x l * s) - x 0 • trHtpyFun k s F (fun l => x l.succ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, trIns_zero_zero, trIns_zero_succ,
      trIns_succ_zero, trIns_succ_succ, trHtpyFun, smul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_neg_one, neg_smul, smul_comm (x 0) ((-1 : k) ^ (i : ℕ))]
  have hB := trDoubleSum (k := k) (fun i j => F (trCtr j (trIns s i x)))
    (fun i j => F (trIns s i (trCtr j x))) (n + 1)
    (fun i j hj hi => by
      rw [trCtr_trIns, trIns_trCtr s (by omega), trCtrS_insS_lo s _ hj])
    (fun i _ => by rw [trCtr_trIns, trCtr_trIns, trCtrS_insS_diag])
    (fun i j hij hj => by
      rw [trCtr_trIns, trIns_trCtr s (by omega), trCtrS_insS_hi s _ hij])
  simp only [trCtr_trIns_last] at hB
  have eL : trDFun k (trHtpyFun k s F) x = x 0 • trHtpyFun k s F (fun l => x l.succ) +
      ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
        (-1 : k) ^ ((j : ℕ) + 1) • (-1 : k) ^ (i : ℕ) • F (trIns s i (trCtr j x)) := by
    simp only [trDFun, trHtpyFun, smul_sum]
  have eR : trHtpyFun k s (trDFun k F) x = ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) •
      (trIns s i x 0 • F (fun l => trIns s i x l.succ)) +
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        (-1 : k) ^ (i : ℕ) • (-1 : k) ^ ((j : ℕ) + 1) • F (trCtr j (trIns s i x)) := by
    simp only [trHtpyFun, trDFun, smul_add, sum_add_distrib, smul_sum]
  rw [eL, eR, hA, sub_eq_add_neg _ (F x), ← hB]
  abel

omit [SMulCommClass G k M] in
/-- **The homotopy identity in degree `0`**: `H₁ (d F) = c_s F - F`. -/
theorem trHtpyFun_comm_zero (s : G) (F : (Fin 0 → G) → M) (x : Fin 0 → G) :
    trHtpyFun k s (trDFun k F) x = s • F (fun l => s⁻¹ * x l * s) - F x := by
  have e : ∀ y z : Fin 0 → G, F y = F z := fun y z => by rw [Subsingleton.elim y z]
  simp only [trHtpyFun, trDFun, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero,
    pow_zero, one_smul, zero_add, pow_one, neg_smul, trIns_zero_zero, ← sub_eq_add_neg]
  exact congrArg₂ (· - ·) (congrArg (s • ·) (e _ _)) (e _ _)

end Raw

/-! ### Conjugation and the homotopy on continuous cochains -/

section Cont

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type u} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]

/-- Conjugation `x ↦ s⁻¹ x s`, a continuous endomorphism of `G`. -/
def trConj (s : G) : G →ₜ* G where
  toFun x := s⁻¹ * x * s
  map_one' := by group
  map_mul' x y := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

variable (k M) in
/-- The coefficient map `m ↦ s • m`, `k`-linear. -/
def trSmulLin (s : G) : M →ₗ[k] M where
  toFun m := s • m
  map_add' := smul_add s
  map_smul' c m := smul_comm s c m

variable (k M) in
/-- **Conjugation by `s`** on `C^•_cont(G, M)`: the cochain map of the compatible pair
`(x ↦ s⁻¹xs, m ↦ s • m)`, `(c_s f)(x₁, …, xₙ) = s • f(s⁻¹x₁s, …, s⁻¹xₙs)`. -/
def trConjMap (s : G) : contCochains k G M ⟶ contCochains k G M :=
  contCochainsMap (trConj s) (trSmulLin k M s) (continuous_const_smul s)
    (fun h m => by
      change s • ((s⁻¹ * h * s) • m) = h • s • m
      rw [smul_smul, smul_smul]
      congr 1
      group)

theorem trConjMap_apply (s : G) (n : ℕ) (c : (contCochains k G M).X n) (x : Fin n → G) :
    asFun k G M ((contSubCx k G M).el (((trConjMap k M s).f n).hom c) : contCochain k G M n) x =
      s • asFun k G M ((contSubCx k G M).el c : contCochain k G M n) (fun l => s⁻¹ * x l * s) :=
  rfl

omit [ContinuousSMul G M] in
theorem trIns_continuous (s : G) {n : ℕ} (i : ℕ) :
    Continuous (fun x : Fin n → G => trIns s i x) := by
  refine continuous_pi fun l => ?_
  simp only [trIns, trTup, trInsS, trSeq]
  split_ifs <;> first
    | exact continuous_apply _
    | exact continuous_const
    | exact (continuous_const.mul (continuous_apply _)).mul continuous_const

variable (k M) in
/-- The homotopy on raw cochains, as a `k`-linear map. -/
def trHtpyLin (s : G) (n : ℕ) : ((Fin (n + 1) → G) → M) →ₗ[k] ((Fin n → G) → M) where
  toFun F := trHtpyFun k s F
  map_add' F F' := by
    funext x
    simp only [trHtpyFun, Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' c F := by
    funext x
    simp only [trHtpyFun, Pi.smul_apply, smul_sum, RingHom.id_apply]
    exact sum_congr rfl fun i _ => smul_comm _ _ _

variable (k M) in
/-- **The homotopy** `H_{n+1} : C^{n+1}_cont(G, M) → Cⁿ_cont(G, M)`,
`(H F)(x) = ∑_{i=0}^{n} (-1)^i F(x₁, …, x_i, s, s⁻¹x_{i+1}s, …, s⁻¹xₙs)`. -/
def trConjHtpy (s : G) (n : ℕ) :
    (contCochains k G M).X (n + 1) →ₗ[k] (contCochains k G M).X n :=
  (trHtpyLin k M s n).restrict (p := contCochain k G M (n + 1)) (q := contCochain k G M n)
    fun F hF => by
      change Continuous (fun x => ∑ i : Fin (n + 1), (-1 : k) ^ (i : ℕ) • F (trIns s i x))
      exact continuous_finsetSum _ fun i _ =>
        ((show Continuous F from hF).comp (trIns_continuous s i)).const_smul _

theorem trConjHtpy_apply (s : G) (n : ℕ) (F : (contCochains k G M).X (n + 1)) (x : Fin n → G) :
    asFun k G M ((contSubCx k G M).el (trConjHtpy k M s n F) : contCochain k G M n) x =
      ∑ i : Fin (n + 1), (-1 : k) ^ (i : ℕ) •
        asFun k G M ((contSubCx k G M).el F : contCochain k G M (n + 1)) (trIns s i x) :=
  rfl

/-- A continuous cochain read as a function `Gⁿ → M`. -/
abbrev trFn {n : ℕ} (F : (contCochains k G M).X n) : (Fin n → G) → M :=
  asFun k G M ((contSubCx k G M).el F : contCochain k G M n)

theorem trD_eq (n : ℕ) (F : (contCochains k G M).X n) :
    trFn (((contCochains k G M).d n (n + 1)).hom F) = trDFun k (trFn F) :=
  funext fun g => contCochains_d_apply n F g

/-- **The homotopy identity in degree `n + 1`**: `c_s = H ∘ d + d ∘ H + id`. -/
theorem trConjHtpy_comm (s : G) (n : ℕ) (F : (contCochains k G M).X (n + 1)) :
    ((trConjMap k M s).f (n + 1)).hom F =
      trConjHtpy k M s (n + 1) (((contCochains k G M).d (n + 1) (n + 1 + 1)).hom F) +
        ((contCochains k G M).d n (n + 1)).hom (trConjHtpy k M s n F) + F := by
  refine Subtype.ext ?_
  change (fun x => s • trFn F (fun l => s⁻¹ * x l * s)) =
    trHtpyFun k s (trFn (((contCochains k G M).d (n + 1) (n + 1 + 1)).hom F)) +
      trFn (((contCochains k G M).d n (n + 1)).hom (trConjHtpy k M s n F)) + trFn F
  rw [trD_eq, trD_eq]
  funext x
  change _ = trHtpyFun k s (trDFun k (trFn F)) x + trDFun k (trHtpyFun k s (trFn F)) x + trFn F x
  rw [add_comm (trHtpyFun k s _ x), trHtpyFun_comm, sub_add_cancel]

/-- **The homotopy identity in degree `0`**: `c_s = H₁ ∘ d + id`. -/
theorem trConjHtpy_comm_zero (s : G) (F : (contCochains k G M).X 0) :
    ((trConjMap k M s).f 0).hom F =
      trConjHtpy k M s 0 (((contCochains k G M).d 0 1).hom F) + F := by
  refine Subtype.ext ?_
  change (fun x => s • trFn F (fun l => s⁻¹ * x l * s)) =
    trHtpyFun k s (trFn (((contCochains k G M).d 0 1).hom F)) + trFn F
  rw [trD_eq]
  funext x
  change _ = trHtpyFun k s (trDFun k (trFn F)) x + trFn F x
  rw [trHtpyFun_comm_zero, sub_add_cancel]

variable (k M) in
/-- The components of the homotopy: `H_{j+1}` from degree `j + 1` to `j`, zero otherwise. -/
def trHtpyHom (s : G) (i j : ℕ) : (contCochains k G M).X i ⟶ (contCochains k G M).X j :=
  if h : i = j + 1 then by subst h; exact ModuleCat.ofHom (trConjHtpy k M s j) else 0

theorem trHtpyHom_succ (s : G) (j : ℕ) :
    trHtpyHom k M s (j + 1) j = ModuleCat.ofHom (trConjHtpy k M s j) :=
  dite_eq_left rfl

variable (k M) in
/-- **Conjugation is chain homotopic to the identity** on `C^•_cont(G, M)`:
`c_s - id = d ∘ H + H ∘ d` in every degree (Neukirch–Schmidt–Wingberg I §5). -/
def trConjHomotopy (s : G) : Homotopy (trConjMap k M s) (𝟙 (contCochains k G M)) where
  hom := trHtpyHom k M s
  zero i j hij := dite_eq_right (fun h => hij (by rw [ComplexShape.up_Rel]; omega))
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq _ (by rw [ComplexShape.up_Rel] : (ComplexShape.up ℕ).Rel 0 (0 + 1)),
        Homotopy.prevD_zero_cochainComplex, trHtpyHom_succ]
      ext F
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        LinearMap.add_apply, LinearMap.comp_apply, add_zero,
        HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      exact trConjHtpy_comm_zero s F
    | succ n =>
      rw [dNext_eq _ (by rw [ComplexShape.up_Rel] : (ComplexShape.up ℕ).Rel (n + 1) (n + 1 + 1)),
        prevD_eq _ (by rw [ComplexShape.up_Rel] : (ComplexShape.up ℕ).Rel n (n + 1)),
        trHtpyHom_succ, trHtpyHom_succ]
      ext F
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.add_apply,
        LinearMap.comp_apply, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      exact trConjHtpy_comm s n F

/-- **Conjugation acts trivially on continuous cohomology**: `Hⁿ_cont(c_s) = 𝟙`
(Neukirch–Schmidt–Wingberg I §5). -/
theorem trConjMap_homologyMap (s : G) (n : ℕ) :
    HomologicalComplex.homologyMap (trConjMap k M s) n = 𝟙 (contCohomology k G M n) := by
  rw [(trConjHomotopy k M s).homologyMap_eq, HomologicalComplex.homologyMap_id]

end Cont

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
