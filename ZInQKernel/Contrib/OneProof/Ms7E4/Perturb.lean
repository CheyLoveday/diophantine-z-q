import ZInQKernel.Contrib.OneProof.Ms3StageMaps.DiskSplit

/-!
# `λ`-comparisons: homotopic perturbation, isomorphisms, and the disk model

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5353) and Lemma 8.8 (tex 3925–3938).

At `t = 0` the stage complex is, modulo `2^s`, the finite free model `M_K` of `C_K` extended by the
two singular disks `Q_{r,w} = [ℤ₂² --(Φ_r − r)--> ℤ₂²]` at the places over the moving prime
(tex 5315–5334), written in the retained coordinates of the stage model. This file proves, over any
commutative ring:

* **`CmpR.Exact.perturb`** (PROVED): a `λ`-comparison stays a `λ`-comparison when its forward map is
  changed by a homotopy `f ↦ f + d s + s d` (with `h ↦ h + g s`, `k ↦ k + s g`);
* **`isoCmp_exact`** (PROVED): a change of coordinates `P` (with inverse `Q`) conjugating `A` to `T`
  is a comparison with `λ = 1`;
* `splitT_dd`, `conj_dd` (PROVED): the extended complex and its conjugates are complexes;
* **`diskModelCmp_exact`** (PROVED): if `T = P (A ⊕ disk B) P⁻¹` and the forward map is
  `P ∘ inclusion` up to a homotopy, the comparison from `A` to `T` with that forward map is exact
  with `λ = det B`.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E4

open Matrix ZInQ.Contrib.OneProof.Ms3StageMaps

variable {R : Type} [CommRing R]
variable {α0 α1 α2 α3 β0 β1 β2 β3 : Type} [Fintype α0] [Fintype α1] [Fintype α2]
  [Fintype α3] [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]
  [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]

/-! ### Homotopic perturbation of the forward map -/

/-- **The comparison with forward map changed by a homotopy** `s`: `f₀ + s₁A₀`, `f₁ + T₀s₁ + s₂A₁`,
`f₂ + T₁s₂ + s₃A₂`, `f₃ + T₂s₃`; `h ↦ h + g s`, `k ↦ k + s g`; `g` and `λ` unchanged. Definition. -/
def perturbCmp (X : CmpR R α0 α1 α2 α3 β0 β1 β2 β3) (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R)
    (A2 : Matrix α3 α2 R) (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R)
    (s1 : Matrix β0 α1 R) (s2 : Matrix β1 α2 R) (s3 : Matrix β2 α3 R) :
    CmpR R α0 α1 α2 α3 β0 β1 β2 β3 where
  f0 := X.f0 + s1 * A0
  f1 := X.f1 + T0 * s1 + s2 * A1
  f2 := X.f2 + T1 * s2 + s3 * A2
  f3 := X.f3 + T2 * s3
  g0 := X.g0
  g1 := X.g1
  g2 := X.g2
  g3 := X.g3
  h1 := X.h1 + X.g0 * s1
  h2 := X.h2 + X.g1 * s2
  h3 := X.h3 + X.g2 * s3
  k1 := X.k1 + s1 * X.g1
  k2 := X.k2 + s2 * X.g2
  k3 := X.k3 + s3 * X.g3
  lam := X.lam

/-- **A homotopic perturbation of the forward map keeps a `λ`-comparison exact** (both complexes
are complexes: `A₁A₀ = A₂A₁ = 0`, `T₁T₀ = T₂T₁ = 0`). PROVED. -/
theorem Exact.perturb {X : CmpR R α0 α1 α2 α3 β0 β1 β2 β3} {A0 : Matrix α1 α0 R}
    {A1 : Matrix α2 α1 R} {A2 : Matrix α3 α2 R} {T0 : Matrix β1 β0 R} {T1 : Matrix β2 β1 R}
    {T2 : Matrix β3 β2 R} (hX : X.Exact A0 A1 A2 T0 T1 T2) (hA10 : A1 * A0 = 0)
    (hA21 : A2 * A1 = 0) (hT10 : T1 * T0 = 0) (hT21 : T2 * T1 = 0) (s1 : Matrix β0 α1 R)
    (s2 : Matrix β1 α2 R) (s3 : Matrix β2 α3 R) :
    (perturbCmp X A0 A1 A2 T0 T1 T2 s1 s2 s3).Exact A0 A1 A2 T0 T1 T2 := by
  have d0 : X.g1 * T0 = A0 * X.g0 := hX.d0
  have d1 : X.g2 * T1 = A1 * X.g1 := hX.d1
  have d2 : X.g3 * T2 = A2 * X.g2 := hX.d2
  constructor
  · simp only [perturbCmp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hA10, Matrix.mul_zero,
      add_zero, hX.c0]
  · simp only [perturbCmp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hA21, Matrix.mul_zero,
      add_zero, hX.c1, ← Matrix.mul_assoc T1 T0, hT10, Matrix.zero_mul]
  · simp only [perturbCmp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hX.c2,
      ← Matrix.mul_assoc T2 T1, hT21, Matrix.zero_mul, add_zero]
  · exact hX.d0
  · exact hX.d1
  · exact hX.d2
  · simp only [perturbCmp, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hX.e0]
    abel
  · simp only [perturbCmp, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hX.e1, d0]
    abel
  · simp only [perturbCmp, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hX.e2, d1]
    abel
  · simp only [perturbCmp, Matrix.mul_add, ← Matrix.mul_assoc, hX.e3, d2]
    abel
  · simp only [perturbCmp, Matrix.add_mul, Matrix.mul_assoc, hX.e0', ← d0]
    abel
  · simp only [perturbCmp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hX.e1', ← d1]
    abel
  · simp only [perturbCmp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hX.e2', ← d2]
    abel
  · simp only [perturbCmp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hX.e3']
    abel

/-! ### Changes of coordinates -/

/-- **A change of coordinates as a comparison**: `f = P`, `g = Q`, `h = k = 0`, `λ = 1`.
Definition. -/
def isoCmp (P0 : Matrix β0 α0 R) (P1 : Matrix β1 α1 R) (P2 : Matrix β2 α2 R)
    (P3 : Matrix β3 α3 R) (Q0 : Matrix α0 β0 R) (Q1 : Matrix α1 β1 R) (Q2 : Matrix α2 β2 R)
    (Q3 : Matrix α3 β3 R) : CmpR R α0 α1 α2 α3 β0 β1 β2 β3 :=
  ⟨P0, P1, P2, P3, Q0, Q1, Q2, Q3, 0, 0, 0, 0, 0, 0, 1⟩

omit [Fintype α3] [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] [Fintype α0] [Fintype α1]
  [Fintype α2] [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3] in
/-- From `T P = P' A`, `P Q = 1`, `Q' P' = 1`: `Q' T = A Q`. PROVED. -/
theorem conj_left {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq n]
    [DecidableEq p] {T : Matrix m n R} {P : Matrix n q R} {P' : Matrix m p R} {A : Matrix p q R}
    {Q : Matrix q n R} {Q' : Matrix p m R} (hT : T * P = P' * A) (hPQ : P * Q = 1)
    (hQP' : Q' * P' = 1) : Q' * T = A * Q := by
  calc Q' * T = Q' * (T * (P * Q)) := by rw [hPQ, Matrix.mul_one]
    _ = Q' * P' * A * Q := by rw [← Matrix.mul_assoc T, hT]; simp only [Matrix.mul_assoc]
    _ = A * Q := by rw [hQP', Matrix.one_mul]

/-- **A change of coordinates conjugating `A` to `T` is an exact comparison with `λ = 1`.**
PROVED. -/
theorem isoCmp_exact {P0 : Matrix β0 α0 R} {P1 : Matrix β1 α1 R} {P2 : Matrix β2 α2 R}
    {P3 : Matrix β3 α3 R} {Q0 : Matrix α0 β0 R} {Q1 : Matrix α1 β1 R} {Q2 : Matrix α2 β2 R}
    {Q3 : Matrix α3 β3 R} {A0 : Matrix α1 α0 R} {A1 : Matrix α2 α1 R} {A2 : Matrix α3 α2 R}
    {T0 : Matrix β1 β0 R} {T1 : Matrix β2 β1 R} {T2 : Matrix β3 β2 R}
    (hPQ0 : P0 * Q0 = 1) (hPQ1 : P1 * Q1 = 1) (hPQ2 : P2 * Q2 = 1) (hPQ3 : P3 * Q3 = 1)
    (hQP0 : Q0 * P0 = 1) (hQP1 : Q1 * P1 = 1) (hQP2 : Q2 * P2 = 1) (hQP3 : Q3 * P3 = 1)
    (hT0 : T0 * P0 = P1 * A0) (hT1 : T1 * P1 = P2 * A1) (hT2 : T2 * P2 = P3 * A2) :
    (isoCmp P0 P1 P2 P3 Q0 Q1 Q2 Q3).Exact A0 A1 A2 T0 T1 T2 := by
  constructor
  · exact hT0.symm
  · exact hT1.symm
  · exact hT2.symm
  · exact conj_left hT0 hPQ0 hQP1
  · exact conj_left hT1 hPQ1 hQP2
  · exact conj_left hT2 hPQ2 hQP3
  all_goals simp [isoCmp, hPQ0, hPQ1, hPQ2, hPQ3, hQP0, hQP1, hQP2, hQP3]

/-! ### The extended complex is a complex -/

section Split

variable {δ : Type} [Fintype δ] [DecidableEq δ]

omit [Fintype α3] [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] [Fintype α0]
  [DecidableEq δ] [Fintype α2] in
/-- `d¹d⁰ = 0` on `M ⊕ disk`. PROVED. -/
theorem splitT10 (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (X1 : Matrix α2 δ R)
    (B : Matrix δ δ R) (h : A1 * A0 = 0) : splitT1 A1 X1 B * splitT0 (δ := δ) A0 = 0 := by
  simp [splitT1, splitT0, Matrix.fromBlocks_mul_fromRows, h]

omit [Fintype α3] [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] [Fintype α0]
  [DecidableEq δ] [Fintype α1] in
/-- `d²d¹ = 0` on `M ⊕ disk`, from `A₂A₁ = 0` and `A₂X₁ + X₂B = 0`. PROVED. -/
theorem splitT21 (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R) (X1 : Matrix α2 δ R)
    (X2 : Matrix α3 δ R) (B : Matrix δ δ R) (h : A2 * A1 = 0) (hX : A2 * X1 + X2 * B = 0) :
    splitT2 A2 X2 * splitT1 A1 X1 B = 0 := by
  rw [splitT2, splitT1, Matrix.fromCols_mul_fromBlocks]
  simp [h, hX]

omit [Fintype α3] [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] [Fintype α0] [Fintype α1]
  [Fintype α2] [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3] in
/-- **Conjugates of complexes are complexes**: from `T₀P₀ = P₁A₀`, `T₁P₁ = P₂A₁`, `A₁A₀ = 0`
and `P₀Q₀ = 1`, `T₁T₀ = 0`. PROVED. -/
theorem conj_dd {m0 m1 m2 n0 n1 n2 : Type} [Fintype m0] [Fintype m1] [Fintype m2] [Fintype n0]
    [Fintype n1] [DecidableEq n0] {T0 : Matrix n1 n0 R} {T1 : Matrix n2 n1 R} {A0 : Matrix m1 m0 R}
    {A1 : Matrix m2 m1 R} {P0 : Matrix n0 m0 R} {P1 : Matrix n1 m1 R} {P2 : Matrix n2 m2 R}
    {Q0 : Matrix m0 n0 R} (hT0 : T0 * P0 = P1 * A0) (hT1 : T1 * P1 = P2 * A1)
    (hA : A1 * A0 = 0) (hPQ0 : P0 * Q0 = 1) : T1 * T0 = 0 := by
  calc T1 * T0 = T1 * T0 * (P0 * Q0) := by rw [hPQ0, Matrix.mul_one]
    _ = P2 * (A1 * A0) * Q0 := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc T1, hT0, ← Matrix.mul_assoc, hT1]
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]

end Split

/-! ### The disk model -/

section DiskModel

variable {δ : Type} [Fintype δ] [DecidableEq δ]

/-- **The comparison of the disk model**: the `λ`-splitting `M ⇄ M ⊕ disk` (`f` the inclusion, `g`
the projection corrected by `X₁ adj B`, `λ = det B`) followed by the change of coordinates
`P : M ⊕ disk ≅ T`, with forward map changed by the homotopy `s`. Definition. -/
def diskModelCmp (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
    (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R)
    (X1 : Matrix α2 δ R) (B : Matrix δ δ R)
    (P0 : Matrix β0 α0 R) (P1 : Matrix β1 (α1 ⊕ δ) R) (P2 : Matrix β2 (α2 ⊕ δ) R)
    (P3 : Matrix β3 α3 R) (Q0 : Matrix α0 β0 R) (Q1 : Matrix (α1 ⊕ δ) β1 R)
    (Q2 : Matrix (α2 ⊕ δ) β2 R) (Q3 : Matrix α3 β3 R)
    (s1 : Matrix β0 α1 R) (s2 : Matrix β1 α2 R) (s3 : Matrix β2 α3 R) :
    CmpR R α0 α1 α2 α3 β0 β1 β2 β3 :=
  perturbCmp ((splitCmp (α0 := α0) (α3 := α3) X1 B).comp (isoCmp P0 P1 P2 P3 Q0 Q1 Q2 Q3))
    A0 A1 A2 T0 T1 T2 s1 s2 s3

/-- **The disk model gives an exact `λ`-comparison with `λ = det B`** (tex 5315–5353): if
`T = P (A ⊕ disk B) P⁻¹` (the stage complex at `t = 0` is `M_K` extended by the disks, in the
retained coordinates) then the comparison from `A` to `T` whose forward map is `P ∘ inclusion`
changed by any homotopy is exact, with `λ = det B`. PROVED. -/
theorem diskModelCmp_exact (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
    (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R)
    (X1 : Matrix α2 δ R) (X2 : Matrix α3 δ R) (B : Matrix δ δ R)
    (P0 : Matrix β0 α0 R) (P1 : Matrix β1 (α1 ⊕ δ) R) (P2 : Matrix β2 (α2 ⊕ δ) R)
    (P3 : Matrix β3 α3 R) (Q0 : Matrix α0 β0 R) (Q1 : Matrix (α1 ⊕ δ) β1 R)
    (Q2 : Matrix (α2 ⊕ δ) β2 R) (Q3 : Matrix α3 β3 R)
    (s1 : Matrix β0 α1 R) (s2 : Matrix β1 α2 R) (s3 : Matrix β2 α3 R)
    (hA10 : A1 * A0 = 0) (hA21 : A2 * A1 = 0) (hX : A2 * X1 + X2 * B = 0)
    (hPQ0 : P0 * Q0 = 1) (hPQ1 : P1 * Q1 = 1) (hPQ2 : P2 * Q2 = 1) (hPQ3 : P3 * Q3 = 1)
    (hQP0 : Q0 * P0 = 1) (hQP1 : Q1 * P1 = 1) (hQP2 : Q2 * P2 = 1) (hQP3 : Q3 * P3 = 1)
    (hT0 : T0 * P0 = P1 * splitT0 A0) (hT1 : T1 * P1 = P2 * splitT1 A1 X1 B)
    (hT2 : T2 * P2 = P3 * splitT2 A2 X2) :
    (diskModelCmp A0 A1 A2 T0 T1 T2 X1 B P0 P1 P2 P3 Q0 Q1 Q2 Q3 s1 s2 s3).Exact A0 A1 A2
        T0 T1 T2 ∧
      (diskModelCmp A0 A1 A2 T0 T1 T2 X1 B P0 P1 P2 P3 Q0 Q1 Q2 Q3 s1 s2 s3).lam = B.det := by
  have hS := splitCmp_exact (α0 := α0) (α3 := α3) A0 A1 A2 X1 X2 B hX
  have hI := isoCmp_exact (A0 := splitT0 A0) (A1 := splitT1 A1 X1 B) (A2 := splitT2 A2 X2)
    hPQ0 hPQ1 hPQ2 hPQ3 hQP0 hQP1 hQP2 hQP3 hT0 hT1 hT2
  have hT10 : T1 * T0 = 0 := conj_dd hT0 hT1 (splitT10 A0 A1 X1 B hA10) hPQ0
  have hT21 : T2 * T1 = 0 := conj_dd hT1 hT2 (splitT21 A1 A2 X1 X2 B hA21 hX) hPQ1
  refine ⟨Exact.perturb (hS.comp hI) hA10 hA21 hT10 hT21 s1 s2 s3, ?_⟩
  change B.det * 1 = B.det
  rw [mul_one]

omit [Fintype β3] [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] in
/-- The forward map of the disk model in degree `0`: `P₀ + s₁A₀`. PROVED. -/
theorem diskModelCmp_f0 (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
    (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R)
    (X1 : Matrix α2 δ R) (B : Matrix δ δ R)
    (P0 : Matrix β0 α0 R) (P1 : Matrix β1 (α1 ⊕ δ) R) (P2 : Matrix β2 (α2 ⊕ δ) R)
    (P3 : Matrix β3 α3 R) (Q0 : Matrix α0 β0 R) (Q1 : Matrix (α1 ⊕ δ) β1 R)
    (Q2 : Matrix (α2 ⊕ δ) β2 R) (Q3 : Matrix α3 β3 R)
    (s1 : Matrix β0 α1 R) (s2 : Matrix β1 α2 R) (s3 : Matrix β2 α3 R) :
    (diskModelCmp A0 A1 A2 T0 T1 T2 X1 B P0 P1 P2 P3 Q0 Q1 Q2 Q3 s1 s2 s3).f0 = P0 + s1 * A0 := by
  simp [diskModelCmp, perturbCmp, CmpR.comp, splitCmp, isoCmp]

omit [Fintype β3] [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] in
/-- Degree `1`: `P₁ [1; 0] + T₀s₁ + s₂A₁`. PROVED. -/
theorem diskModelCmp_f1 (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
    (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R)
    (X1 : Matrix α2 δ R) (B : Matrix δ δ R)
    (P0 : Matrix β0 α0 R) (P1 : Matrix β1 (α1 ⊕ δ) R) (P2 : Matrix β2 (α2 ⊕ δ) R)
    (P3 : Matrix β3 α3 R) (Q0 : Matrix α0 β0 R) (Q1 : Matrix (α1 ⊕ δ) β1 R)
    (Q2 : Matrix (α2 ⊕ δ) β2 R) (Q3 : Matrix α3 β3 R)
    (s1 : Matrix β0 α1 R) (s2 : Matrix β1 α2 R) (s3 : Matrix β2 α3 R) :
    (diskModelCmp A0 A1 A2 T0 T1 T2 X1 B P0 P1 P2 P3 Q0 Q1 Q2 Q3 s1 s2 s3).f1 =
      P1 * Matrix.fromRows 1 0 + T0 * s1 + s2 * A1 := rfl

omit [Fintype β3] [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] in
/-- Degree `2`: `P₂ [1; 0] + T₁s₂ + s₃A₂`. PROVED. -/
theorem diskModelCmp_f2 (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
    (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R)
    (X1 : Matrix α2 δ R) (B : Matrix δ δ R)
    (P0 : Matrix β0 α0 R) (P1 : Matrix β1 (α1 ⊕ δ) R) (P2 : Matrix β2 (α2 ⊕ δ) R)
    (P3 : Matrix β3 α3 R) (Q0 : Matrix α0 β0 R) (Q1 : Matrix (α1 ⊕ δ) β1 R)
    (Q2 : Matrix (α2 ⊕ δ) β2 R) (Q3 : Matrix α3 β3 R)
    (s1 : Matrix β0 α1 R) (s2 : Matrix β1 α2 R) (s3 : Matrix β2 α3 R) :
    (diskModelCmp A0 A1 A2 T0 T1 T2 X1 B P0 P1 P2 P3 Q0 Q1 Q2 Q3 s1 s2 s3).f2 =
      P2 * Matrix.fromRows 1 0 + T1 * s2 + s3 * A2 := rfl

omit [Fintype β3] [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] in
/-- Degree `3`: `P₃ + T₂s₃`. PROVED. -/
theorem diskModelCmp_f3 (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
    (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R)
    (X1 : Matrix α2 δ R) (B : Matrix δ δ R)
    (P0 : Matrix β0 α0 R) (P1 : Matrix β1 (α1 ⊕ δ) R) (P2 : Matrix β2 (α2 ⊕ δ) R)
    (P3 : Matrix β3 α3 R) (Q0 : Matrix α0 β0 R) (Q1 : Matrix (α1 ⊕ δ) β1 R)
    (Q2 : Matrix (α2 ⊕ δ) β2 R) (Q3 : Matrix α3 β3 R)
    (s1 : Matrix β0 α1 R) (s2 : Matrix β1 α2 R) (s3 : Matrix β2 α3 R) :
    (diskModelCmp A0 A1 A2 T0 T1 T2 X1 B P0 P1 P2 P3 Q0 Q1 Q2 Q3 s1 s2 s3).f3 =
      P3 + T2 * s3 := by
  simp [diskModelCmp, perturbCmp, CmpR.comp, splitCmp, isoCmp]

end DiskModel

end ZInQ.Contrib.OneProof.Ms7E4
