import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Module

/-!
# Q2′, part 2: `μ`-contractions of five-term matrix complexes and `λ`-homotopy inverses

Pure algebra over a commutative ring `R`, for the stage inverse of Lemma 8.8 (M: tex 5315–5353).
At a retained stage the genuine composite `fₛ : M ⊗ ℤ/2^s → T_s` is an isomorphism on homology
only up to a bounded factor (the singular disks at the moving prime and the bounded local
quotients, tex 5318–5334). This file turns "the homology of the cone of `fₛ` is killed by `μ`"
into a `μ⁵`-homotopy inverse `g`, `h`, `k` with the identities of a comparison, exactly over `R`.

* `exists_mul_eq_smul_of_cols`, `exists_mul_eq_smul_of_cycles`, `smul_eq_zero_of_cycles`
  (PROVED): matrix lifts from column lifts, on free modules `ι → R`;
* `step_cycle`, `contract_step`, `contract_bottom` (PROVED): one step of the downward
  construction of a contraction;
* **`exists_contraction5`** (PROVED): a complex `C⁰ → C¹ → C² → C³ → C⁴` of finite free
  `R`-modules (given by matrices) whose homology is killed by `μ` (the cycles of each degree,
  multiplied by `μ`, are boundaries; in degree `0`, `μ` kills the cycles) has a contraction of
  `μ⁵`: `s d + d s = μ⁵` in every degree. The construction runs from the top degree down; each
  step multiplies the earlier homotopies by `μ`;
* `coneD0`–`coneD3`, `coneD1_mul_coneD0`, `coneD2_mul_coneD1`, `coneD3_mul_coneD2` (definitions
  and PROVED): the mapping cone of a map `f` of four-term complexes, `d(a, t) = (−A a, F a + T t)`,
  and `d² = 0`;
* `LamInverse` (definition): a `λ`-homotopy inverse of `f`, exactly over `R`, with the identities
  in the form of `Ms2CentralFibre.CmpMats.Holds`;
* **`lamInverse_of_contraction`** (PROVED): a `λ`-contraction of the cone gives a `λ`-homotopy
  inverse (`g` = the `Q → P` block, `h` = the `P → P` block, `k` = minus the `Q → Q` block);
* **`lamInverse_of_coneHomology`** (PROVED): the homology of the cone killed by `μ` gives a
  `μ⁵`-homotopy inverse.

Kinds: definitions and PROVED; no hypotheses are posited.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open Matrix

variable {R : Type*} [CommRing R]

/-! ### Lifting along a matrix -/

section Lift

/-- **Matrix lifts from column lifts**: if `μ` times every column of `φ` is in the image of `D`,
then `μ φ = D t` for a matrix `t`. PROVED. -/
theorem exists_mul_eq_smul_of_cols {m n l : Type*} [Fintype n] (D : Matrix m n R)
    (φ : Matrix m l R) (μ : R) (h : ∀ j : l, ∃ y : n → R, D *ᵥ y = μ • fun i => φ i j) :
    ∃ t : Matrix n l R, D * t = μ • φ := by
  choose y hy using h
  refine ⟨Matrix.of fun i j => y j i, ?_⟩
  ext i j
  have hij := congrFun (hy j) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hij
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact hij

/-- The columns of `φ` are cycles when `Dₙ φ = 0`. PROVED. -/
theorem mulVec_col_eq_zero {m p l : Type*} [Fintype m] (Dn : Matrix p m R) (φ : Matrix m l R)
    (hφ : Dn * φ = 0) (j : l) : Dn *ᵥ (fun i => φ i j) = 0 := by
  ext i
  have h := congrFun (congrFun hφ i) j
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact h

/-- **Lifting cycles**: if `μ` times every cycle is a boundary and the columns of `φ` are cycles,
then `μ φ = D t`. PROVED. -/
theorem exists_mul_eq_smul_of_cycles {m n p l : Type*} [Fintype n] [Fintype m]
    (Dp : Matrix m n R) (Dn : Matrix p m R) (φ : Matrix m l R) (μ : R)
    (H : ∀ x : m → R, Dn *ᵥ x = 0 → ∃ y : n → R, Dp *ᵥ y = μ • x) (hφ : Dn * φ = 0) :
    ∃ t : Matrix n l R, Dp * t = μ • φ :=
  exists_mul_eq_smul_of_cols Dp φ μ fun j => H _ (mulVec_col_eq_zero Dn φ hφ j)

/-- If `μ` kills the cycles and the columns of `φ` are cycles, then `μ φ = 0`. PROVED. -/
theorem smul_eq_zero_of_cycles {m p l : Type*} [Fintype m] (Dn : Matrix p m R)
    (φ : Matrix m l R) (μ : R) (H : ∀ x : m → R, Dn *ᵥ x = 0 → μ • x = 0) (hφ : Dn * φ = 0) :
    μ • φ = 0 := by
  ext i j
  have h := congrFun (H _ (mulVec_col_eq_zero Dn φ hφ j)) i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  exact h

end Lift

/-! ### The downward construction of a contraction -/

section Contraction

/-- The defect `ν − t d` of the homotopy built so far consists of cycles. PROVED. -/
theorem step_cycle {B C E : Type*} [Fintype B] [Fintype C] [Fintype E] [DecidableEq B]
    [DecidableEq C] (Dk : Matrix C B R) (Dn : Matrix E C R) (hk : Dn * Dk = 0)
    (t : Matrix B C R) (t' : Matrix C E R) (μ ν : R) (ht : Dk * t = ν • 1 - μ • (t' * Dn)) :
    Dk * (ν • (1 : Matrix B B R) - t * Dk) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, ht, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hk, Matrix.mul_zero,
    smul_zero, sub_zero, sub_self]

/-- **One step down**: from `d t = ν − μ t' d` in degree `k + 1`, the homology hypothesis in
degree `k` gives `u` with `d u = μν − μ t d` in degree `k`. PROVED. -/
theorem contract_step {A B C E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq B] [DecidableEq C] (Dp : Matrix B A R) (Dk : Matrix C B R) (Dn : Matrix E C R)
    (hk : Dn * Dk = 0) (t : Matrix B C R) (t' : Matrix C E R) (μ ν : R)
    (ht : Dk * t = ν • 1 - μ • (t' * Dn))
    (H : ∀ x : B → R, Dk *ᵥ x = 0 → ∃ y : A → R, Dp *ᵥ y = μ • x) :
    ∃ u : Matrix A B R, Dp * u = (μ * ν) • 1 - μ • (t * Dk) := by
  obtain ⟨u, hu⟩ :=
    exists_mul_eq_smul_of_cycles Dp Dk _ μ H (step_cycle Dk Dn hk t t' μ ν ht)
  exact ⟨u, by rw [hu, smul_sub, smul_smul]⟩

/-- **The bottom degree**: if `μ` kills the cycles of degree `0`, then `μ t d = μν`. PROVED. -/
theorem contract_bottom {B C E : Type*} [Fintype B] [Fintype C] [Fintype E] [DecidableEq B]
    [DecidableEq C] (Dk : Matrix C B R) (Dn : Matrix E C R) (hk : Dn * Dk = 0)
    (t : Matrix B C R) (t' : Matrix C E R) (μ ν : R) (ht : Dk * t = ν • 1 - μ • (t' * Dn))
    (H : ∀ x : B → R, Dk *ᵥ x = 0 → μ • x = 0) :
    μ • (t * Dk) = (μ * ν) • 1 := by
  have h0 := smul_eq_zero_of_cycles Dk _ μ H (step_cycle Dk Dn hk t t' μ ν ht)
  rw [smul_sub, smul_smul, sub_eq_zero] at h0
  exact h0.symm

/-- **A five-term complex with homology killed by `μ` is `μ⁵`-contractible.** For matrices
`D₀ : C⁰ → C¹`, `D₁`, `D₂`, `D₃ : C³ → C⁴` with `D² = 0`, if `μ` kills the cycles of degree `0`
and `μ` times every cycle of degree `k ≥ 1` is a boundary, there are `s₁, …, s₄` with
`s₁ D₀ = μ⁵`, `D₀ s₁ + s₂ D₁ = μ⁵`, `D₁ s₂ + s₃ D₂ = μ⁵`, `D₂ s₃ + s₄ D₃ = μ⁵`, `D₃ s₄ = μ⁵`.
PROVED. -/
theorem exists_contraction5 {C0 C1 C2 C3 C4 : Type*} [Fintype C0] [Fintype C1] [Fintype C2]
    [Fintype C3] [Fintype C4] [DecidableEq C0] [DecidableEq C1] [DecidableEq C2]
    [DecidableEq C3] [DecidableEq C4] (D0 : Matrix C1 C0 R) (D1 : Matrix C2 C1 R)
    (D2 : Matrix C3 C2 R) (D3 : Matrix C4 C3 R) (h10 : D1 * D0 = 0) (h21 : D2 * D1 = 0)
    (h32 : D3 * D2 = 0) (μ : R)
    (H0 : ∀ x : C0 → R, D0 *ᵥ x = 0 → μ • x = 0)
    (H1 : ∀ x : C1 → R, D1 *ᵥ x = 0 → ∃ y : C0 → R, D0 *ᵥ y = μ • x)
    (H2 : ∀ x : C2 → R, D2 *ᵥ x = 0 → ∃ y : C1 → R, D1 *ᵥ y = μ • x)
    (H3 : ∀ x : C3 → R, D3 *ᵥ x = 0 → ∃ y : C2 → R, D2 *ᵥ y = μ • x)
    (H4 : ∀ x : C4 → R, ∃ y : C3 → R, D3 *ᵥ y = μ • x) :
    ∃ (s1 : Matrix C0 C1 R) (s2 : Matrix C1 C2 R) (s3 : Matrix C2 C3 R) (s4 : Matrix C3 C4 R),
      s1 * D0 = μ ^ 5 • 1 ∧ D0 * s1 + s2 * D1 = μ ^ 5 • 1 ∧ D1 * s2 + s3 * D2 = μ ^ 5 • 1 ∧
        D2 * s3 + s4 * D3 = μ ^ 5 • 1 ∧ D3 * s4 = μ ^ 5 • 1 := by
  obtain ⟨t4, ht4⟩ := exists_mul_eq_smul_of_cols D3 (1 : Matrix C4 C4 R) μ fun _ => H4 _
  have ht4' : D3 * t4 = μ • 1 - μ • ((0 : Matrix C4 C4 R) * 0) := by
    rw [ht4, Matrix.zero_mul, smul_zero, sub_zero]
  obtain ⟨t3, ht3⟩ :=
    contract_step D2 D3 (0 : Matrix C4 C4 R) (Matrix.zero_mul _) t4 0 μ μ ht4' H3
  obtain ⟨t2, ht2⟩ := contract_step D1 D2 D3 h32 t3 t4 μ (μ * μ) ht3 H2
  obtain ⟨t1, ht1⟩ := contract_step D0 D1 D2 h21 t2 t3 μ (μ * (μ * μ)) ht2 H1
  have h0 := contract_bottom D0 D1 h10 t1 t2 μ (μ * (μ * (μ * μ))) ht1 H0
  refine ⟨μ • t1, (μ ^ 2) • t2, (μ ^ 3) • t3, (μ ^ 4) • t4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, h0]
    congr 1
    ring
  · rw [Matrix.mul_smul, ht1, Matrix.smul_mul]
    module
  · rw [Matrix.mul_smul, ht2, Matrix.smul_mul]
    module
  · rw [Matrix.mul_smul, ht3, Matrix.smul_mul]
    module
  · rw [Matrix.mul_smul, ht4]
    module

end Contraction

/-! ### The cone of a map of four-term complexes -/

section Cone

variable {α0 α1 α2 α3 β0 β1 β2 β3 : Type*}

/-- The cone differential `C⁻¹ = P⁰ → C⁰ = P¹ ⊕ Q⁰`, `a ↦ (−A₀ a, F₀ a)`. Definition. -/
def coneD0 (A0 : Matrix α1 α0 R) (F0 : Matrix β0 α0 R) : Matrix (α1 ⊕ β0) α0 R :=
  fromRows (-A0) F0

/-- The cone differential `P¹ ⊕ Q⁰ → P² ⊕ Q¹`, `(a, t) ↦ (−A₁ a, F₁ a + T₀ t)`. Definition. -/
def coneD1 (A1 : Matrix α2 α1 R) (F1 : Matrix β1 α1 R) (T0 : Matrix β1 β0 R) :
    Matrix (α2 ⊕ β1) (α1 ⊕ β0) R :=
  fromBlocks (-A1) 0 F1 T0

/-- The cone differential `P² ⊕ Q¹ → P³ ⊕ Q²`, `(a, t) ↦ (−A₂ a, F₂ a + T₁ t)`. Definition. -/
def coneD2 (A2 : Matrix α3 α2 R) (F2 : Matrix β2 α2 R) (T1 : Matrix β2 β1 R) :
    Matrix (α3 ⊕ β2) (α2 ⊕ β1) R :=
  fromBlocks (-A2) 0 F2 T1

/-- The cone differential `P³ ⊕ Q² → Q³`, `(a, t) ↦ F₃ a + T₂ t`. Definition. -/
def coneD3 (F3 : Matrix β3 α3 R) (T2 : Matrix β3 β2 R) : Matrix β3 (α3 ⊕ β2) R :=
  fromCols F3 T2

variable [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3] [Fintype β0] [Fintype β1]
  [Fintype β2] [Fintype β3]

omit [Fintype α0] [Fintype α2] [Fintype β1] in
/-- `d² = 0` on the cone, degrees `−1 → 1`. PROVED. -/
theorem coneD1_mul_coneD0 {A0 : Matrix α1 α0 R} {A1 : Matrix α2 α1 R} {F0 : Matrix β0 α0 R}
    {F1 : Matrix β1 α1 R} {T0 : Matrix β1 β0 R} (hA : A1 * A0 = 0) (hc : F1 * A0 = T0 * F0) :
    coneD1 A1 F1 T0 * coneD0 A0 F0 = 0 := by
  rw [coneD1, coneD0, ← fromRows_fromCols_eq_fromBlocks, fromRows_mul, fromCols_mul_fromRows,
    fromCols_mul_fromRows, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hA, Matrix.zero_mul,
    add_zero, Matrix.mul_neg, hc, neg_add_cancel, fromRows_zero]

omit [Fintype α1] [Fintype α3] [Fintype β0] [Fintype β2] in
/-- `d² = 0` on the cone, degrees `0 → 2`. PROVED. -/
theorem coneD2_mul_coneD1 {A1 : Matrix α2 α1 R} {A2 : Matrix α3 α2 R} {F1 : Matrix β1 α1 R}
    {F2 : Matrix β2 α2 R} {T0 : Matrix β1 β0 R} {T1 : Matrix β2 β1 R} (hA : A2 * A1 = 0)
    (hT : T1 * T0 = 0) (hc : F2 * A1 = T1 * F1) :
    coneD2 A2 F2 T1 * coneD1 A1 F1 T0 = 0 := by
  rw [coneD2, coneD1, fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hA,
    Matrix.zero_mul, add_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_neg, hc,
    neg_add_cancel, Matrix.mul_zero, zero_add, hT, fromBlocks_zero]

omit [Fintype α2] [Fintype β1] [Fintype β3] in
/-- `d² = 0` on the cone, degrees `1 → 3`. PROVED. -/
theorem coneD3_mul_coneD2 {A2 : Matrix α3 α2 R} {F2 : Matrix β2 α2 R} {F3 : Matrix β3 α3 R}
    {T1 : Matrix β2 β1 R} {T2 : Matrix β3 β2 R} (hT : T2 * T1 = 0) (hc : F3 * A2 = T2 * F2) :
    coneD3 F3 T2 * coneD2 A2 F2 T1 = 0 := by
  ext i j
  rcases j with j | j
  · have h := congrFun (congrFun hc i) j
    simp only [Matrix.mul_apply] at h
    simp only [coneD3, coneD2, Matrix.mul_apply, Fintype.sum_sum_type, fromCols_apply_inl,
      fromCols_apply_inr, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.neg_apply, mul_neg,
      Finset.sum_neg_distrib, Matrix.zero_apply]
    rw [h, neg_add_cancel]
  · have h := congrFun (congrFun hT i) j
    simp only [Matrix.mul_apply, Matrix.zero_apply] at h
    simp only [coneD3, coneD2, Matrix.mul_apply, Fintype.sum_sum_type, fromCols_apply_inl,
      fromCols_apply_inr, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
    exact h

variable [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3] [DecidableEq β0]
  [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]

/-- **A `λ`-homotopy inverse** of a map `f = (F₀, …, F₃)` from the four-term complex
`(A₀, A₁, A₂)` to the four-term complex `(T₀, T₁, T₂)`, exactly over `R`: a chain map `g`, and
homotopies `h` (on the source) and `k` (on the target) with `g f = λ + d h + h d` and
`f g = λ + d k + k d`, in the form of the identities of `Ms2CentralFibre.CmpMats.Holds`.
Definition. -/
structure LamInverse (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
    (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R) (F0 : Matrix β0 α0 R)
    (F1 : Matrix β1 α1 R) (F2 : Matrix β2 α2 R) (F3 : Matrix β3 α3 R) (lam : R) where
  /-- the inverse, degree `0` -/
  g0 : Matrix α0 β0 R
  /-- the inverse, degree `1` -/
  g1 : Matrix α1 β1 R
  /-- the inverse, degree `2` -/
  g2 : Matrix α2 β2 R
  /-- the inverse, degree `3` -/
  g3 : Matrix α3 β3 R
  /-- the source homotopy, degree `1 → 0` -/
  h1 : Matrix α0 α1 R
  /-- the source homotopy, degree `2 → 1` -/
  h2 : Matrix α1 α2 R
  /-- the source homotopy, degree `3 → 2` -/
  h3 : Matrix α2 α3 R
  /-- the target homotopy, degree `1 → 0` -/
  k1 : Matrix β0 β1 R
  /-- the target homotopy, degree `2 → 1` -/
  k2 : Matrix β1 β2 R
  /-- the target homotopy, degree `3 → 2` -/
  k3 : Matrix β2 β3 R
  d0 : g1 * T0 = A0 * g0
  d1 : g2 * T1 = A1 * g1
  d2 : g3 * T2 = A2 * g2
  e0 : g0 * F0 = lam • 1 + h1 * A0
  e1 : g1 * F1 = lam • 1 + A0 * h1 + h2 * A1
  e2 : g2 * F2 = lam • 1 + A1 * h2 + h3 * A2
  e3 : g3 * F3 = lam • 1 + A2 * h3
  e0' : F0 * g0 = lam • 1 + k1 * T0
  e1' : F1 * g1 = lam • 1 + T0 * k1 + k2 * T1
  e2' : F2 * g2 = lam • 1 + T1 * k2 + k3 * T2
  e3' : F3 * g3 = lam • 1 + T2 * k3

/-- **A `λ`-contraction of the cone gives a `λ`-homotopy inverse.** Writing the contraction in
blocks, `g` is the `Q → P` block, `h` the `P → P` block and `k` minus the `Q → Q` block; the
identities of the contraction, block by block, are the identities of `LamInverse`. PROVED. -/
theorem lamInverse_of_contraction {A0 : Matrix α1 α0 R} {A1 : Matrix α2 α1 R}
    {A2 : Matrix α3 α2 R} {T0 : Matrix β1 β0 R} {T1 : Matrix β2 β1 R} {T2 : Matrix β3 β2 R}
    {F0 : Matrix β0 α0 R} {F1 : Matrix β1 α1 R} {F2 : Matrix β2 α2 R} {F3 : Matrix β3 α3 R}
    {lam : R} (s1 : Matrix α0 (α1 ⊕ β0) R) (s2 : Matrix (α1 ⊕ β0) (α2 ⊕ β1) R)
    (s3 : Matrix (α2 ⊕ β1) (α3 ⊕ β2) R) (s4 : Matrix (α3 ⊕ β2) β3 R)
    (c0 : s1 * coneD0 A0 F0 = lam • 1)
    (c1 : coneD0 A0 F0 * s1 + s2 * coneD1 A1 F1 T0 = lam • 1)
    (c2 : coneD1 A1 F1 T0 * s2 + s3 * coneD2 A2 F2 T1 = lam • 1)
    (c3 : coneD2 A2 F2 T1 * s3 + s4 * coneD3 F3 T2 = lam • 1)
    (c4 : coneD3 F3 T2 * s4 = lam • 1) :
    Nonempty (LamInverse A0 A1 A2 T0 T1 T2 F0 F1 F2 F3 lam) := by
  rw [← fromCols_toCols s1] at c0 c1
  rw [← fromBlocks_toBlocks s2] at c1 c2
  rw [← fromBlocks_toBlocks s3] at c2 c3
  rw [← fromRows_toRows s4] at c3 c4
  rw [coneD0, fromCols_mul_fromRows] at c0
  rw [coneD0, coneD1, fromRows_mul_fromCols, fromBlocks_multiply, fromBlocks_add,
    ← fromBlocks_one, fromBlocks_smul, smul_zero, fromBlocks_inj] at c1
  rw [coneD1, coneD2, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
    ← fromBlocks_one, fromBlocks_smul, smul_zero, fromBlocks_inj] at c2
  rw [coneD2, coneD3, fromBlocks_multiply, fromRows_mul_fromCols, fromBlocks_add,
    ← fromBlocks_one, fromBlocks_smul, smul_zero, fromBlocks_inj] at c3
  rw [coneD3, fromCols_mul_fromRows] at c4
  obtain ⟨c11, c12, -, c14⟩ := c1
  obtain ⟨c21, c22, -, c24⟩ := c2
  obtain ⟨c31, c32, -, c34⟩ := c3
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at c0 c11 c12 c14 c21 c22 c24 c31 c32 c34 c4
  refine ⟨⟨s1.toCols₂, s2.toBlocks₁₂, s3.toBlocks₁₂, s4.toRows₁, s1.toCols₁, s2.toBlocks₁₁,
    s3.toBlocks₁₁, -s2.toBlocks₂₂, -s3.toBlocks₂₂, -s4.toRows₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩⟩
  · rw [← sub_eq_zero, ← c12]
    abel
  · rw [← sub_eq_zero, ← c22]
    abel
  · rw [← sub_eq_zero, ← c32]
    abel
  · rw [← c0]
    abel
  · rw [← c11]
    abel
  · rw [← c21]
    abel
  · rw [← c31]
    abel
  · rw [Matrix.neg_mul, ← c14]
    abel
  · rw [Matrix.mul_neg, Matrix.neg_mul, ← c24]
    abel
  · rw [Matrix.mul_neg, Matrix.neg_mul, ← c34]
    abel
  · rw [Matrix.mul_neg, ← c4]
    abel

/-- **The homology of the cone killed by `μ` gives a `μ⁵`-homotopy inverse.** For a map `f` of
four-term complexes of finite free `R`-modules, if `μ` kills the cycles of the cone in its lowest
degree and `μ` times every cycle of the cone in each higher degree is a boundary, then `f` has a
`μ⁵`-homotopy inverse. PROVED. -/
theorem lamInverse_of_coneHomology {A0 : Matrix α1 α0 R} {A1 : Matrix α2 α1 R}
    {A2 : Matrix α3 α2 R} {T0 : Matrix β1 β0 R} {T1 : Matrix β2 β1 R} {T2 : Matrix β3 β2 R}
    {F0 : Matrix β0 α0 R} {F1 : Matrix β1 α1 R} {F2 : Matrix β2 α2 R} {F3 : Matrix β3 α3 R}
    (hA10 : A1 * A0 = 0) (hA21 : A2 * A1 = 0) (hT10 : T1 * T0 = 0) (hT21 : T2 * T1 = 0)
    (hc0 : F1 * A0 = T0 * F0) (hc1 : F2 * A1 = T1 * F1) (hc2 : F3 * A2 = T2 * F2) (μ : R)
    (H0 : ∀ x : α0 → R, coneD0 A0 F0 *ᵥ x = 0 → μ • x = 0)
    (H1 : ∀ x : α1 ⊕ β0 → R, coneD1 A1 F1 T0 *ᵥ x = 0 →
      ∃ y : α0 → R, coneD0 A0 F0 *ᵥ y = μ • x)
    (H2 : ∀ x : α2 ⊕ β1 → R, coneD2 A2 F2 T1 *ᵥ x = 0 →
      ∃ y : α1 ⊕ β0 → R, coneD1 A1 F1 T0 *ᵥ y = μ • x)
    (H3 : ∀ x : α3 ⊕ β2 → R, coneD3 F3 T2 *ᵥ x = 0 →
      ∃ y : α2 ⊕ β1 → R, coneD2 A2 F2 T1 *ᵥ y = μ • x)
    (H4 : ∀ x : β3 → R, ∃ y : α3 ⊕ β2 → R, coneD3 F3 T2 *ᵥ y = μ • x) :
    Nonempty (LamInverse A0 A1 A2 T0 T1 T2 F0 F1 F2 F3 (μ ^ 5)) := by
  obtain ⟨s1, s2, s3, s4, c0, c1, c2, c3, c4⟩ :=
    exists_contraction5 (coneD0 A0 F0) (coneD1 A1 F1 T0) (coneD2 A2 F2 T1) (coneD3 F3 T2)
      (coneD1_mul_coneD0 hA10 hc0) (coneD2_mul_coneD1 hA21 hT10 hc1)
      (coneD3_mul_coneD2 hT21 hc2) μ H0 H1 H2 H3 H4
  exact lamInverse_of_contraction s1 s2 s3 s4 c0 c1 c2 c3 c4

end Cone

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
