import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Limit
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.DiskAlgebra

/-!
# The `λ`-splitting off the singular disks (lane T5-B)

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5353) and tex 3925–3938. At `t = 0` the stage
complex `D` differs from `C_K` by the singular disks `Q_{r,w}` at the two places over the moving
prime: `C_K → D → Q_r → C_K[1]`, `Q_r` a sum of two rank-two disks in degrees one and two whose
determinants are nonzero with valuation at most `c_E`; "their adjugate inverses therefore belong
to `A`", and "their adjugate identities multiplied by a fixed power of two survive the limit".

Here, for a four-term complex `D` with graded pieces `D = C ⊕ Q` and upper-triangular differential
`[[d_C, x], [0, d_Q]]` (`C` a subcomplex, `Q = [R^δ --B--> R^δ]` in degrees one and two the
quotient), the inclusion `f : C → D` and the projection corrected by `x ∘ adj(B)` give a
`λ`-homotopy equivalence with `λ = det B`:

  `g f = λ`, `f g = λ + d k + k d` with `k = −adj(B)` on the disk.

* `CmpR`, `CmpR.Exact`, `CmpR.comp` (definitions): comparison data over any commutative ring;
* **`CmpR.Exact.comp`** (PROVED): comparisons compose, `λ` multiplies;
* `splitT0`, `splitT1`, `splitT2`, `splitCmp` (definitions); **`splitCmp_exact`** (PROVED);
* in the repository's format `CmpMats` over `ℤ₂`: `diskSplit` (definition),
  **`diskSplit_exact`**, **`diskSplit_holds`** (every ideal), **`diskSplit_two_disks`**
  (`λ = det B₁ det B₂`, `v₂(λ) = v₂(det B₁) + v₂(det B₂) ≤ 2c`), **`cmpMats_exact_holds`**,
  **`cmpMats_exact_comp`**, **`cmpMats_holds_comp`** (PROVED).

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageMaps

open Matrix

/-- **Comparison data of four-term matrix complexes over a commutative ring `R`**: the fields of
the repository's `CmpMats`, over `R`. Definition (data). -/
structure CmpR (R : Type) [CommRing R] (α0 α1 α2 α3 β0 β1 β2 β3 : Type) where
  f0 : Matrix β0 α0 R
  f1 : Matrix β1 α1 R
  f2 : Matrix β2 α2 R
  f3 : Matrix β3 α3 R
  g0 : Matrix α0 β0 R
  g1 : Matrix α1 β1 R
  g2 : Matrix α2 β2 R
  g3 : Matrix α3 β3 R
  h1 : Matrix α0 α1 R
  h2 : Matrix α1 α2 R
  h3 : Matrix α2 α3 R
  k1 : Matrix β0 β1 R
  k2 : Matrix β1 β2 R
  k3 : Matrix β2 β3 R
  lam : R

namespace CmpR

variable {R : Type} [CommRing R]
variable {α0 α1 α2 α3 β0 β1 β2 β3 γ0 γ1 γ2 γ3 : Type} [Fintype α0] [Fintype α1] [Fintype α2]
  [Fintype α3] [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3] [Fintype γ0] [Fintype γ1]
  [Fintype γ2] [Fintype γ3]
  [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]
  [DecidableEq γ0] [DecidableEq γ1] [DecidableEq γ2] [DecidableEq γ3]

/-- **The identities of a comparison over `R`, exactly** (as `CmpMats.Exact`). Definition. -/
structure Exact (X : CmpR R α0 α1 α2 α3 β0 β1 β2 β3) (A0 : Matrix α1 α0 R)
    (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R) (T0 : Matrix β1 β0 R)
    (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R) : Prop where
  c0 : X.f1 * A0 = T0 * X.f0
  c1 : X.f2 * A1 = T1 * X.f1
  c2 : X.f3 * A2 = T2 * X.f2
  d0 : X.g1 * T0 = A0 * X.g0
  d1 : X.g2 * T1 = A1 * X.g1
  d2 : X.g3 * T2 = A2 * X.g2
  e0 : X.g0 * X.f0 = X.lam • 1 + X.h1 * A0
  e1 : X.g1 * X.f1 = X.lam • 1 + A0 * X.h1 + X.h2 * A1
  e2 : X.g2 * X.f2 = X.lam • 1 + A1 * X.h2 + X.h3 * A2
  e3 : X.g3 * X.f3 = X.lam • 1 + A2 * X.h3
  e0' : X.f0 * X.g0 = X.lam • 1 + X.k1 * T0
  e1' : X.f1 * X.g1 = X.lam • 1 + T0 * X.k1 + X.k2 * T1
  e2' : X.f2 * X.g2 = X.lam • 1 + T1 * X.k2 + X.k3 * T2
  e3' : X.f3 * X.g3 = X.lam • 1 + T2 * X.k3

/-- **Composition of comparisons** `A ⇄ T ⇄ U`: `f = f_Y f_X`, `g = g_X g_Y`, `λ = λ_X λ_Y`,
`h = λ_Y h_X + g_X h_Y f_X`, `k = λ_X k_Y + f_Y k_X g_Y`. Definition. -/
def comp (X : CmpR R α0 α1 α2 α3 β0 β1 β2 β3) (Y : CmpR R β0 β1 β2 β3 γ0 γ1 γ2 γ3) :
    CmpR R α0 α1 α2 α3 γ0 γ1 γ2 γ3 where
  f0 := Y.f0 * X.f0
  f1 := Y.f1 * X.f1
  f2 := Y.f2 * X.f2
  f3 := Y.f3 * X.f3
  g0 := X.g0 * Y.g0
  g1 := X.g1 * Y.g1
  g2 := X.g2 * Y.g2
  g3 := X.g3 * Y.g3
  h1 := Y.lam • X.h1 + X.g0 * Y.h1 * X.f1
  h2 := Y.lam • X.h2 + X.g1 * Y.h2 * X.f2
  h3 := Y.lam • X.h3 + X.g2 * Y.h3 * X.f3
  k1 := X.lam • Y.k1 + Y.f0 * X.k1 * Y.g1
  k2 := X.lam • Y.k2 + Y.f1 * X.k2 * Y.g2
  k3 := X.lam • Y.k3 + Y.f2 * X.k3 * Y.g3
  lam := X.lam * Y.lam

/-- **`λ`-comparisons compose** (`λ` multiplies). PROVED. -/
theorem Exact.comp {X : CmpR R α0 α1 α2 α3 β0 β1 β2 β3} {Y : CmpR R β0 β1 β2 β3 γ0 γ1 γ2 γ3}
    {A0 : Matrix α1 α0 R} {A1 : Matrix α2 α1 R} {A2 : Matrix α3 α2 R} {T0 : Matrix β1 β0 R}
    {T1 : Matrix β2 β1 R} {T2 : Matrix β3 β2 R} {U0 : Matrix γ1 γ0 R} {U1 : Matrix γ2 γ1 R}
    {U2 : Matrix γ3 γ2 R} (hX : X.Exact A0 A1 A2 T0 T1 T2) (hY : Y.Exact T0 T1 T2 U0 U1 U2) :
    (X.comp Y).Exact A0 A1 A2 U0 U1 U2 := by
  constructor
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, hX.c0, ← Matrix.mul_assoc, hY.c0, Matrix.mul_assoc]
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, hX.c1, ← Matrix.mul_assoc, hY.c1, Matrix.mul_assoc]
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, hX.c2, ← Matrix.mul_assoc, hY.c2, Matrix.mul_assoc]
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, hY.d0, ← Matrix.mul_assoc, hX.d0, Matrix.mul_assoc]
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, hY.d1, ← Matrix.mul_assoc, hX.d1, Matrix.mul_assoc]
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, hY.d2, ← Matrix.mul_assoc, hX.d2, Matrix.mul_assoc]
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y.g0, hY.e0]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc]
    rw [hX.e0, Matrix.mul_assoc (X.g0 * Y.h1) T0 X.f0, ← hX.c0]
    simp only [smul_add, smul_smul, ← Matrix.mul_assoc, mul_comm Y.lam X.lam]
    abel
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y.g1, hY.e1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc]
    rw [hX.e1, hX.d0, Matrix.mul_assoc (X.g1 * Y.h2) T1 X.f1, ← hX.c1]
    simp only [smul_add, smul_smul, ← Matrix.mul_assoc, mul_comm Y.lam X.lam]
    abel
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y.g2, hY.e2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc]
    rw [hX.e2, hX.d1, Matrix.mul_assoc (X.g2 * Y.h3) T2 X.f2, ← hX.c2]
    simp only [smul_add, smul_smul, ← Matrix.mul_assoc, mul_comm Y.lam X.lam]
    abel
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y.g3, hY.e3]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc]
    rw [hX.e3, hX.d2]
    simp only [smul_add, smul_smul, mul_comm Y.lam X.lam]
    abel
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.f0, hX.e0']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc]
    rw [hY.e0', Matrix.mul_assoc (Y.f0 * X.k1) T0 Y.g0, ← hY.d0]
    simp only [smul_add, smul_smul, ← Matrix.mul_assoc]
    abel
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.f1, hX.e1']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc]
    rw [hY.e1', hY.c0, Matrix.mul_assoc (Y.f1 * X.k2) T1 Y.g1, ← hY.d1]
    simp only [smul_add, smul_smul, ← Matrix.mul_assoc]
    abel
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.f2, hX.e2']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc]
    rw [hY.e2', hY.c1, Matrix.mul_assoc (Y.f2 * X.k3) T2 Y.g2, ← hY.d2]
    simp only [smul_add, smul_smul, ← Matrix.mul_assoc]
    abel
  · simp only [CmpR.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.f3, hX.e3']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc]
    rw [hY.e3', hY.c2]
    simp only [smul_add, smul_smul]
    abel

end CmpR

section Split

variable {R : Type} [CommRing R] {α0 α1 α2 α3 δ : Type} [Fintype α0] [Fintype α1] [Fintype α2]
  [Fintype α3] [Fintype δ] [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq δ]

/-- `d⁰` of `D = C ⊕ Q`: `[A₀; 0]`. Definition. -/
def splitT0 (A0 : Matrix α1 α0 R) : Matrix (α1 ⊕ δ) α0 R := Matrix.fromRows A0 0

/-- `d¹` of `D = C ⊕ Q`: `[[A₁, X₁], [0, B]]`. Definition. -/
def splitT1 (A1 : Matrix α2 α1 R) (X1 : Matrix α2 δ R) (B : Matrix δ δ R) :
    Matrix (α2 ⊕ δ) (α1 ⊕ δ) R := Matrix.fromBlocks A1 X1 0 B

/-- `d²` of `D = C ⊕ Q`: `[A₂, X₂]`. Definition. -/
def splitT2 (A2 : Matrix α3 α2 R) (X2 : Matrix α3 δ R) : Matrix α3 (α2 ⊕ δ) R :=
  Matrix.fromCols A2 X2

/-- **The `λ`-splitting comparison over `R`**: `f` the inclusion of `C`; `g` the projection
times `det B`, corrected in degree two by `−X₁ adj(B)`; `h = 0`; `k = −adj(B)` on the disk in
degree two; `λ = det B`. Definition. -/
def splitCmp (X1 : Matrix α2 δ R) (B : Matrix δ δ R) :
    CmpR R α0 α1 α2 α3 α0 (α1 ⊕ δ) (α2 ⊕ δ) α3 where
  f0 := 1
  f1 := Matrix.fromRows 1 0
  f2 := Matrix.fromRows 1 0
  f3 := 1
  g0 := B.det • 1
  g1 := Matrix.fromCols (B.det • 1) 0
  g2 := Matrix.fromCols (B.det • 1) (-(X1 * B.adjugate))
  g3 := B.det • 1
  h1 := 0
  h2 := 0
  h3 := 0
  k1 := 0
  k2 := Matrix.fromBlocks 0 0 0 (-B.adjugate)
  k3 := 0
  lam := B.det

omit [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3] [Fintype δ] [DecidableEq α0]
  [DecidableEq α2] [DecidableEq α3] in
theorem smul_one_sum (c : R) :
    c • (1 : Matrix (α1 ⊕ δ) (α1 ⊕ δ) R) = Matrix.fromBlocks (c • 1) 0 0 (c • 1) := by
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]

omit [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3] [Fintype δ] [DecidableEq α0]
  [DecidableEq α1] [DecidableEq α2] [DecidableEq α3] [DecidableEq δ] in
theorem smul_fromCols {m n₁ n₂ : Type} (c : R) (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    c • Matrix.fromCols A B = Matrix.fromCols (c • A) (c • B) := by
  ext i j
  cases j <;> rfl

/-- **The `λ`-splitting is exact over any commutative ring**, given only `A₂ X₁ + X₂ B = 0`
(`d² = 0` on `D` across the extension). PROVED. -/
theorem splitCmp_exact (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
    (X1 : Matrix α2 δ R) (X2 : Matrix α3 δ R) (B : Matrix δ δ R) (hX : A2 * X1 + X2 * B = 0) :
    (splitCmp (α0 := α0) (α3 := α3) X1 B).Exact A0 A1 A2 (splitT0 A0) (splitT1 A1 X1 B)
      (splitT2 A2 X2) := by
  have hX' : A2 * X1 = -(X2 * B) := eq_neg_of_add_eq_zero_left hX
  constructor
  · simp [splitCmp, splitT0, Matrix.fromRows_mul]
  · simp [splitCmp, splitT1, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
  · simp [splitCmp, splitT2, Matrix.fromCols_mul_fromRows]
  · simp [splitCmp, splitT0, Matrix.fromCols_mul_fromRows]
  · simp [splitCmp, splitT1, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, Matrix.mul_assoc,
      Matrix.adjugate_mul]
  · simp only [splitCmp, splitT2]
    rw [Matrix.mul_fromCols, Matrix.mul_fromCols, Matrix.mul_neg, ← Matrix.mul_assoc, hX',
      Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_adjugate]
    simp
  · simp [splitCmp]
  · simp [splitCmp, Matrix.fromCols_mul_fromRows]
  · simp [splitCmp, Matrix.fromCols_mul_fromRows]
  · simp [splitCmp]
  · simp [splitCmp]
  · simp only [splitCmp, splitT1]
    rw [Matrix.fromRows_mul_fromCols, smul_one_sum, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_add, Matrix.adjugate_mul]
  · simp only [splitCmp, splitT1]
    rw [Matrix.fromRows_mul_fromCols, smul_one_sum, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_add, Matrix.mul_adjugate]
  · simp [splitCmp]

end Split


/-! ### The repository's comparison format over `ℤ₂` -/

section Mats

open ZInQ.Contrib.OneProof.Ms2CentralFibre

variable {α0 α1 α2 α3 β0 β1 β2 β3 γ0 γ1 γ2 γ3 : Type} [Fintype α0] [Fintype α1] [Fintype α2]
  [Fintype α3] [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3] [Fintype γ0] [Fintype γ1]
  [Fintype γ2] [Fintype γ3]
  [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]
  [DecidableEq γ0] [DecidableEq γ1] [DecidableEq γ2] [DecidableEq γ3]

/-- A repository comparison as comparison data over `ℤ₂`. Definition. -/
def matsToR (X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3) : CmpR ℤ_[2] α0 α1 α2 α3 β0 β1 β2 β3 :=
  ⟨X.f0, X.f1, X.f2, X.f3, X.g0, X.g1, X.g2, X.g3, X.h1, X.h2, X.h3, X.k1, X.k2, X.k3, X.lam⟩

/-- Comparison data over `ℤ₂` as a repository comparison. Definition. -/
def rToMats (X : CmpR ℤ_[2] α0 α1 α2 α3 β0 β1 β2 β3) : CmpMats α0 α1 α2 α3 β0 β1 β2 β3 :=
  ⟨X.f0, X.f1, X.f2, X.f3, X.g0, X.g1, X.g2, X.g3, X.h1, X.h2, X.h3, X.k1, X.k2, X.k3, X.lam⟩

/-- `CmpMats.Exact` is `CmpR.Exact` over `ℤ₂`. PROVED. -/
theorem rToMats_exact_iff (X : CmpR ℤ_[2] α0 α1 α2 α3 β0 β1 β2 β3) (A0 : Matrix α1 α0 ℤ_[2])
    (A1 : Matrix α2 α1 ℤ_[2]) (A2 : Matrix α3 α2 ℤ_[2]) (T0 : Matrix β1 β0 ℤ_[2])
    (T1 : Matrix β2 β1 ℤ_[2]) (T2 : Matrix β3 β2 ℤ_[2]) :
    (rToMats X).Exact A0 A1 A2 T0 T1 T2 ↔ X.Exact A0 A1 A2 T0 T1 T2 :=
  ⟨fun h => ⟨h.c0, h.c1, h.c2, h.d0, h.d1, h.d2, h.e0, h.e1, h.e2, h.e3, h.e0', h.e1', h.e2', h.e3'⟩,
   fun h => ⟨h.c0, h.c1, h.c2, h.d0, h.d1, h.d2, h.e0, h.e1, h.e2, h.e3, h.e0', h.e1', h.e2', h.e3'⟩⟩

/-- **An exact comparison holds modulo every ideal.** PROVED. -/
theorem cmpMats_exact_holds {X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3} {A0 : Matrix α1 α0 ℤ_[2]}
    {A1 : Matrix α2 α1 ℤ_[2]} {A2 : Matrix α3 α2 ℤ_[2]} {T0 : Matrix β1 β0 ℤ_[2]}
    {T1 : Matrix β2 β1 ℤ_[2]} {T2 : Matrix β3 β2 ℤ_[2]} (h : X.Exact A0 A1 A2 T0 T1 T2)
    (I : Ideal ℤ_[2]) : X.Holds A0 A1 A2 T0 T1 T2 I := by
  have z : ∀ {m n : Type} (M N : Matrix m n ℤ_[2]), M = N → MatIn I (M - N) := by
    intro m n M N e a b
    rw [e, sub_self]
    exact I.zero_mem
  exact ⟨z _ _ h.c0, z _ _ h.c1, z _ _ h.c2, z _ _ h.d0, z _ _ h.d1, z _ _ h.d2, z _ _ h.e0,
    z _ _ h.e1, z _ _ h.e2, z _ _ h.e3, z _ _ h.e0', z _ _ h.e1', z _ _ h.e2', z _ _ h.e3'⟩

/-- Entries in `I` iff the reductions modulo `I` agree. PROVED. -/
theorem matIn_sub_iff {m n : Type} (I : Ideal ℤ_[2]) (M N : Matrix m n ℤ_[2]) :
    MatIn I (M - N) ↔ M.map (Ideal.Quotient.mk I) = N.map (Ideal.Quotient.mk I) := by
  constructor
  · intro h
    ext a b
    simp only [Matrix.map_apply]
    rw [Ideal.Quotient.eq]
    exact h a b
  · intro h a b
    have e := congrFun (congrFun h a) b
    simp only [Matrix.map_apply] at e
    exact Ideal.Quotient.eq.mp e

theorem map_add_mat {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) {m n : Type}
    (M N : Matrix m n S) : (M + N).map φ = M.map φ + N.map φ :=
  Matrix.map_add φ (map_add φ) M N

theorem map_smul_mat {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) {m n : Type} (c : S)
    (M : Matrix m n S) : (c • M).map φ = φ c • M.map φ := by
  ext a b
  simp

theorem map_smul_one_mat {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) {n : Type}
    [DecidableEq n] (c : S) : (c • (1 : Matrix n n S)).map φ = φ c • (1 : Matrix n n T) := by
  rw [map_smul_mat, Matrix.map_one φ (map_zero φ) (map_one φ)]

/-- Reduction of comparison data along a ring map. Definition. -/
def CmpR.map {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (X : CmpR S α0 α1 α2 α3 β0 β1 β2 β3) : CmpR T α0 α1 α2 α3 β0 β1 β2 β3 :=
  ⟨X.f0.map φ, X.f1.map φ, X.f2.map φ, X.f3.map φ, X.g0.map φ, X.g1.map φ, X.g2.map φ,
    X.g3.map φ, X.h1.map φ, X.h2.map φ, X.h3.map φ, X.k1.map φ, X.k2.map φ, X.k3.map φ, φ X.lam⟩

omit [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3] [Fintype γ0] [Fintype γ1] [Fintype γ2]
  [Fintype γ3] [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3] [DecidableEq β0]
  [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] [DecidableEq γ0] [DecidableEq γ1]
  [DecidableEq γ2] [DecidableEq γ3] in
/-- Reduction commutes with composition. PROVED. -/
theorem CmpR.map_comp {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (X : CmpR S α0 α1 α2 α3 β0 β1 β2 β3) (Y : CmpR S β0 β1 β2 β3 γ0 γ1 γ2 γ3) :
    (X.comp Y).map φ = (X.map φ).comp (Y.map φ) := by
  simp only [CmpR.comp, CmpR.map, Matrix.map_mul, map_add_mat, map_smul_mat, map_mul]

/-- **`Holds` modulo `I` is exactness of the reduction modulo `I`.** PROVED. -/
theorem holds_iff_map_exact (X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3) (A0 : Matrix α1 α0 ℤ_[2])
    (A1 : Matrix α2 α1 ℤ_[2]) (A2 : Matrix α3 α2 ℤ_[2]) (T0 : Matrix β1 β0 ℤ_[2])
    (T1 : Matrix β2 β1 ℤ_[2]) (T2 : Matrix β3 β2 ℤ_[2]) (I : Ideal ℤ_[2]) :
    X.Holds A0 A1 A2 T0 T1 T2 I ↔
      ((matsToR X).map (Ideal.Quotient.mk I)).Exact (A0.map (Ideal.Quotient.mk I))
        (A1.map (Ideal.Quotient.mk I)) (A2.map (Ideal.Quotient.mk I))
        (T0.map (Ideal.Quotient.mk I)) (T1.map (Ideal.Quotient.mk I))
        (T2.map (Ideal.Quotient.mk I)) := by
  constructor
  · intro h
    constructor <;>
    first
    | (have e := (matIn_sub_iff I _ _).mp h.c0; simpa [matsToR, CmpR.map, Matrix.map_mul] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.c1; simpa [matsToR, CmpR.map, Matrix.map_mul] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.c2; simpa [matsToR, CmpR.map, Matrix.map_mul] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.d0; simpa [matsToR, CmpR.map, Matrix.map_mul] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.d1; simpa [matsToR, CmpR.map, Matrix.map_mul] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.d2; simpa [matsToR, CmpR.map, Matrix.map_mul] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.e0
       simpa [matsToR, CmpR.map, Matrix.map_mul, map_add_mat, map_smul_one_mat] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.e1
       simpa [matsToR, CmpR.map, Matrix.map_mul, map_add_mat, map_smul_one_mat] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.e2
       simpa [matsToR, CmpR.map, Matrix.map_mul, map_add_mat, map_smul_one_mat] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.e3
       simpa [matsToR, CmpR.map, Matrix.map_mul, map_add_mat, map_smul_one_mat] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.e0'
       simpa [matsToR, CmpR.map, Matrix.map_mul, map_add_mat, map_smul_one_mat] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.e1'
       simpa [matsToR, CmpR.map, Matrix.map_mul, map_add_mat, map_smul_one_mat] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.e2'
       simpa [matsToR, CmpR.map, Matrix.map_mul, map_add_mat, map_smul_one_mat] using e)
    | (have e := (matIn_sub_iff I _ _).mp h.e3'
       simpa [matsToR, CmpR.map, Matrix.map_mul, map_add_mat, map_smul_one_mat] using e)
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [matIn_sub_iff] <;>
      simp only [Matrix.map_mul, map_add_mat, map_smul_one_mat]
    · exact h.c0
    · exact h.c1
    · exact h.c2
    · exact h.d0
    · exact h.d1
    · exact h.d2
    · exact h.e0
    · exact h.e1
    · exact h.e2
    · exact h.e3
    · exact h.e0'
    · exact h.e1'
    · exact h.e2'
    · exact h.e3'

/-- **Composition of repository comparisons**: `f = f_Y f_X`, `g = g_X g_Y`, `λ = λ_X λ_Y`,
`h = λ_Y h_X + g_X h_Y f_X`, `k = λ_X k_Y + f_Y k_X g_Y`. Definition. -/
def cmpMatsComp (X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3) (Y : CmpMats β0 β1 β2 β3 γ0 γ1 γ2 γ3) :
    CmpMats α0 α1 α2 α3 γ0 γ1 γ2 γ3 :=
  rToMats ((matsToR X).comp (matsToR Y))

omit [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3] [Fintype γ0] [Fintype γ1] [Fintype γ2]
  [Fintype γ3] [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3] [DecidableEq β0]
  [DecidableEq β1] [DecidableEq β2] [DecidableEq β3] [DecidableEq γ0] [DecidableEq γ1]
  [DecidableEq γ2] [DecidableEq γ3] in
theorem cmpMatsComp_lam (X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3)
    (Y : CmpMats β0 β1 β2 β3 γ0 γ1 γ2 γ3) : (cmpMatsComp X Y).lam = X.lam * Y.lam := rfl

/-- **`λ`-comparisons compose, exactly** (`λ` multiplies). PROVED. -/
theorem cmpMats_exact_comp {X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3}
    {Y : CmpMats β0 β1 β2 β3 γ0 γ1 γ2 γ3} {A0 : Matrix α1 α0 ℤ_[2]} {A1 : Matrix α2 α1 ℤ_[2]}
    {A2 : Matrix α3 α2 ℤ_[2]} {T0 : Matrix β1 β0 ℤ_[2]} {T1 : Matrix β2 β1 ℤ_[2]}
    {T2 : Matrix β3 β2 ℤ_[2]} {U0 : Matrix γ1 γ0 ℤ_[2]} {U1 : Matrix γ2 γ1 ℤ_[2]}
    {U2 : Matrix γ3 γ2 ℤ_[2]} (hX : X.Exact A0 A1 A2 T0 T1 T2) (hY : Y.Exact T0 T1 T2 U0 U1 U2) :
    (cmpMatsComp X Y).Exact A0 A1 A2 U0 U1 U2 := by
  rw [cmpMatsComp, rToMats_exact_iff]
  refine CmpR.Exact.comp (T0 := T0) (T1 := T1) (T2 := T2) ?_ ?_
  · exact ⟨hX.c0, hX.c1, hX.c2, hX.d0, hX.d1, hX.d2, hX.e0, hX.e1, hX.e2, hX.e3, hX.e0', hX.e1',
      hX.e2', hX.e3'⟩
  · exact ⟨hY.c0, hY.c1, hY.c2, hY.d0, hY.d1, hY.d2, hY.e0, hY.e1, hY.e2, hY.e3, hY.e0', hY.e1',
      hY.e2', hY.e3'⟩

/-- **`λ`-comparisons holding modulo `I` compose** (`λ` multiplies). PROVED. -/
theorem cmpMats_holds_comp {X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3}
    {Y : CmpMats β0 β1 β2 β3 γ0 γ1 γ2 γ3} {A0 : Matrix α1 α0 ℤ_[2]} {A1 : Matrix α2 α1 ℤ_[2]}
    {A2 : Matrix α3 α2 ℤ_[2]} {T0 : Matrix β1 β0 ℤ_[2]} {T1 : Matrix β2 β1 ℤ_[2]}
    {T2 : Matrix β3 β2 ℤ_[2]} {U0 : Matrix γ1 γ0 ℤ_[2]} {U1 : Matrix γ2 γ1 ℤ_[2]}
    {U2 : Matrix γ3 γ2 ℤ_[2]} {I : Ideal ℤ_[2]} (hX : X.Holds A0 A1 A2 T0 T1 T2 I)
    (hY : Y.Holds T0 T1 T2 U0 U1 U2 I) : (cmpMatsComp X Y).Holds A0 A1 A2 U0 U1 U2 I := by
  rw [holds_iff_map_exact] at hX hY ⊢
  have e : matsToR (cmpMatsComp X Y) = (matsToR X).comp (matsToR Y) := rfl
  rw [e, CmpR.map_comp]
  exact hX.comp hY

end Mats

/-! ### The `λ`-splitting in the repository's format -/

section MatsSplit

open ZInQ.Contrib.OneProof.Ms2CentralFibre

variable {α0 α1 α2 α3 δ : Type} [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3] [Fintype δ]
  [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3] [DecidableEq δ]

/-- **The `λ`-splitting comparison `C ⇄ D`** of a four-term complex `D` which is an extension of
`C` (subcomplex) by a disk `Q = [ℤ₂^δ --B--> ℤ₂^δ]` in degrees one and two (quotient): graded
`D = C ⊕ Q`, differential `[[d_C, x], [0, B]]`. Definition. -/
def diskSplit (X1 : Matrix α2 δ ℤ_[2]) (B : Matrix δ δ ℤ_[2]) :
    CmpMats α0 α1 α2 α3 α0 (α1 ⊕ δ) (α2 ⊕ δ) α3 :=
  rToMats (splitCmp (α0 := α0) (α3 := α3) X1 B)

/-- **The `λ`-splitting is an exact comparison with `λ = det B`** (tex 5315–5353, 3925–3929).
The only hypothesis is `d² = 0` on `D` across the extension: `A₂ X₁ + X₂ B = 0`. PROVED. -/
theorem diskSplit_exact (A0 : Matrix α1 α0 ℤ_[2]) (A1 : Matrix α2 α1 ℤ_[2])
    (A2 : Matrix α3 α2 ℤ_[2]) (X1 : Matrix α2 δ ℤ_[2]) (X2 : Matrix α3 δ ℤ_[2])
    (B : Matrix δ δ ℤ_[2]) (hX : A2 * X1 + X2 * B = 0) :
    (diskSplit (α0 := α0) (α1 := α1) (α3 := α3) X1 B).Exact A0 A1 A2 (splitT0 A0) (splitT1 A1 X1 B)
      (splitT2 A2 X2) ∧ (diskSplit (α0 := α0) (α1 := α1) (α3 := α3) X1 B).lam = B.det :=
  ⟨(rToMats_exact_iff _ _ _ _ _ _ _).mpr (splitCmp_exact A0 A1 A2 X1 X2 B hX), rfl⟩

/-- **The `λ`-splitting holds modulo every ideal.** PROVED. -/
theorem diskSplit_holds (A0 : Matrix α1 α0 ℤ_[2]) (A1 : Matrix α2 α1 ℤ_[2])
    (A2 : Matrix α3 α2 ℤ_[2]) (X1 : Matrix α2 δ ℤ_[2]) (X2 : Matrix α3 δ ℤ_[2])
    (B : Matrix δ δ ℤ_[2]) (hX : A2 * X1 + X2 * B = 0) (I : Ideal ℤ_[2]) :
    (diskSplit (α0 := α0) (α1 := α1) (α3 := α3) X1 B).Holds A0 A1 A2 (splitT0 A0) (splitT1 A1 X1 B)
      (splitT2 A2 X2) I :=
  cmpMats_exact_holds (diskSplit_exact A0 A1 A2 X1 X2 B hX).1 I

/-- **Two disks** (the two places over the moving prime): for `B = B₁ ⊕ B₂` block diagonal,
`λ = det B₁ · det B₂` and, when both determinants are nonzero,
`v₂(λ) = v₂(det B₁) + v₂(det B₂)`; with `v₂(det Bᵢ) ≤ c`, `v₂(λ) ≤ 2c` (tex 5331–5334). PROVED. -/
theorem diskSplit_two_disks {δ1 δ2 : Type} [Fintype δ1] [Fintype δ2] [DecidableEq δ1]
    [DecidableEq δ2] (A0 : Matrix α1 α0 ℤ_[2]) (A1 : Matrix α2 α1 ℤ_[2])
    (A2 : Matrix α3 α2 ℤ_[2]) (X1 : Matrix α2 (δ1 ⊕ δ2) ℤ_[2]) (X2 : Matrix α3 (δ1 ⊕ δ2) ℤ_[2])
    (B1 : Matrix δ1 δ1 ℤ_[2]) (B2 : Matrix δ2 δ2 ℤ_[2])
    (hX : A2 * X1 + X2 * Matrix.fromBlocks B1 0 0 B2 = 0) (hB1 : B1.det ≠ 0) (hB2 : B2.det ≠ 0)
    (c : ℕ) (hv1 : B1.det.valuation ≤ c) (hv2 : B2.det.valuation ≤ c) :
    (diskSplit (α0 := α0) (α1 := α1) (α3 := α3) X1 (Matrix.fromBlocks B1 0 0 B2)).Exact A0 A1 A2
        (splitT0 A0) (splitT1 A1 X1 (Matrix.fromBlocks B1 0 0 B2)) (splitT2 A2 X2) ∧
      (diskSplit (α0 := α0) (α1 := α1) (α3 := α3) X1 (Matrix.fromBlocks B1 0 0 B2)).lam =
        B1.det * B2.det ∧
      (B1.det * B2.det).valuation = B1.det.valuation + B2.det.valuation ∧
      (B1.det * B2.det).valuation ≤ 2 * c := by
  obtain ⟨hE, hl⟩ := diskSplit_exact A0 A1 A2 X1 X2 _ hX
  have hv : (B1.det * B2.det).valuation = B1.det.valuation + B2.det.valuation :=
    PadicInt.valuation_mul hB1 hB2
  refine ⟨hE, ?_, hv, ?_⟩
  · rw [hl, Matrix.det_fromBlocks_zero₂₁]
  · rw [hv]; omega

end MatsSplit

end ZInQ.Contrib.OneProof.Ms3StageMaps
