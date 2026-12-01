import ZInQKernel.Contrib.CloudB3RC53.Torsion.KnudsenMumford

/-!
# The determinant-one Schur operations of the start stage: the algebra

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound` (tex 4958–4963,
4983–4986).

For a square two-term complex `[K^n --D--> K^n]` (degrees one and two) with a cycle `z`
(`D z = 0`) and a closed functional `w` (`w D = 0`), suppose the augmented complex
`K --z--> K^n --D--> K^n --w--> K` admits a contraction, given by its three nonzero blocks
`r : K^n → K`, `H : K^n → K^n`, `c : K → K^n` with

  `z r + H D = 1`, `D H + c w = 1`, `w · c = 1`.

* `classFunctionalCoord_of_relations` (PROVED): then `z ⊗ w = u · adj D` with
  `u = −det [[0, w], [z, H]]`; i.e. the class-functional coordinate is minus the torsion
  determinant of the augmented complex. The proof is the Schur-complement computation of the
  text: `[[0, w], [z, H]] · [[0, r], [c, D]]` is unitriangular, the second factor is the bordered
  determinant `−r · adj(D) c`, and `adj D = (r · adj(D) c) · z ⊗ w` because the kernel of `D` is
  spanned by `z` and its left kernel by `w`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsProp96

open Matrix ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.Central (IsClassFunctionalCoord)

section TwoTerm

variable {K : Type*} [Field K] {n : ℕ}

/-- The torsion block `[[0, w], [z, H]]` of an augmented square two-term complex, rows
`Unit ⊕ Fin n` (the functional row and the degree-one rows), columns `Unit ⊕ Fin n` (the class
column and the degree-two columns). Kind: definition. -/
def tauBlock (z w : Fin n → K) (H : Matrix (Fin n) (Fin n) K) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) K :=
  fromBlocks (0 : Matrix Unit Unit K) (replicateRow Unit w) (replicateCol Unit z) H

theorem vecMulVec_mulVec' (z r x : Fin n → K) : vecMulVec z r *ᵥ x = (r ⬝ᵥ x) • z := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vecMul_vecMulVec' (y c w : Fin n → K) : y ᵥ* vecMulVec c w = (y ⬝ᵥ c) • w := by
  ext j
  simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The class-functional coordinate of a contractible augmented two-term complex**
(tex 4958–4963): from the three blocks of a contraction, `z ⊗ w = u · adj D` with
`u = −det [[0, w], [z, H]]`. Kind: PROVED. -/
theorem classFunctionalCoord_of_relations (D H : Matrix (Fin n) (Fin n) K) (z w r c : Fin n → K)
    (hz : D *ᵥ z = 0) (hw : w ᵥ* D = 0) (h1 : vecMulVec z r + H * D = 1)
    (h2 : D * H + vecMulVec c w = 1) (h3 : w ⬝ᵥ c = 1) :
    IsClassFunctionalCoord D z w (-(tauBlock z w H).det) := by
  set M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) K :=
    fromBlocks (0 : Matrix Unit Unit K) (replicateRow Unit r) (replicateCol Unit c) D with hMdef
  -- the product is unitriangular
  have hYM : tauBlock z w H * M =
      fromBlocks (1 : Matrix Unit Unit K) 0 (replicateCol Unit (H *ᵥ c)) 1 := by
    have e1 : replicateRow Unit w * replicateCol Unit c = (1 : Matrix Unit Unit K) := by
      ext; simp [mul_apply, dotProduct] at h3 ⊢; simpa [dotProduct] using h3
    have e2 : replicateRow Unit w * D = (0 : Matrix Unit (Fin n) K) := by
      ext _ j; have := congrFun hw j; simpa [mul_apply, vecMul, dotProduct] using this
    have e3 : H * replicateCol Unit c = replicateCol Unit (H *ᵥ c) := by
      ext i _; simp [mul_apply, mulVec, dotProduct]
    have e4 : replicateCol Unit z * replicateRow Unit r + H * D = (1 : Matrix (Fin n) (Fin n) K) := by
      rw [← h1]; congr 1; ext i j; simp [mul_apply, vecMulVec_apply]
    rw [tauBlock, hMdef, fromBlocks_multiply]
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, e1, e2, e3, e4]
  have hdet1 : (tauBlock z w H).det * M.det = 1 := by
    rw [← det_mul, hYM, det_fromBlocks_zero₁₂]; simp
  -- the second factor is the bordered determinant
  have hM : M.det = -(r ⬝ᵥ (D.adjugate *ᵥ c)) := by
    rw [← det_bordered D c r]
    have : fromBlocks D (replicateCol Unit c) (replicateRow Unit r) (0 : Matrix Unit Unit K) =
        M.submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) := by
      ext (i | i) (j | j) <;> simp [hMdef]
    rw [this, det_submatrix_equiv_self]
  -- the kernel of `D` is spanned by `z`, its left kernel by `w`
  have hker : ∀ x, D *ᵥ x = 0 → x = (r ⬝ᵥ x) • z := by
    intro x hx
    have := congrArg (· *ᵥ x) h1
    simp only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, one_mulVec,
      vecMulVec_mulVec'] at this
    exact this.symm
  have hcoker : ∀ y, y ᵥ* D = 0 → y = (y ⬝ᵥ c) • w := by
    intro y hy
    have := congrArg (y ᵥ* ·) h2
    simp only [vecMul_add, ← vecMul_vecMul, hy, zero_vecMul, zero_add, vecMul_one,
      vecMul_vecMulVec'] at this
    exact this.symm
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hHD : H * D = 1 := by simpa using h1
    have hDH : D * H = 1 := mul_eq_one_comm.mp hHD
    have : w = 0 := by
      calc w = w ᵥ* (D * H) := by rw [hDH, vecMul_one]
        _ = 0 := by rw [← vecMul_vecMul, hw, zero_vecMul]
    simp [this] at h3
  have hdetD : D.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]; exact ⟨z, hz0, hz⟩
  have hDA : D * D.adjugate = 0 := by rw [mul_adjugate, hdetD, zero_smul]
  have hAD : D.adjugate * D = 0 := by rw [adjugate_mul, hdetD, zero_smul]
  set κ := r ⬝ᵥ (D.adjugate *ᵥ c) with hκ
  have hadj : ∀ i k, D.adjugate i k = κ * (z i * w k) := by
    intro i k
    -- column `k` of `adj D` is a cycle
    have hcol : D *ᵥ (fun i => D.adjugate i k) = 0 := by
      ext j; have := congrFun (congrFun hDA j) k
      simpa [mul_apply, mulVec, dotProduct] using this
    have h1' := congrFun (hker _ hcol) i
    -- `ρ = r · adj D` is a closed functional
    set ρ := r ᵥ* D.adjugate with hρ
    have hρD : ρ ᵥ* D = 0 := by rw [hρ, vecMul_vecMul, hAD, vecMul_zero]
    have h2' := congrFun (hcoker ρ hρD) k
    have hρc : ρ ⬝ᵥ c = κ := by rw [hρ, hκ, dotProduct_mulVec]
    have hρk : ρ k = r ⬝ᵥ (fun i => D.adjugate i k) := by
      simp [hρ, vecMul, dotProduct]
    simp only [Pi.smul_apply, smul_eq_mul] at h1' h2'
    rw [h1', ← hρk, h2', hρc]; ring
  unfold IsClassFunctionalCoord
  ext i k
  simp only [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hadj]
  rw [hM] at hdet1
  linear_combination (-(z i * w k)) * hdet1

/-- **The generic kernel of a contractible square two-term complex is the line of the class**
(tex 4928–4934): from the three blocks of a contraction, `z ≠ 0`, every kernel vector of `D` is
a multiple of `z`, and `n > 0`. Kind: PROVED. -/
theorem kernel_of_relations (D H : Matrix (Fin n) (Fin n) K) (z w r c : Fin n → K)
    (hw : w ᵥ* D = 0) (h1 : vecMulVec z r + H * D = 1) (h2 : D * H + vecMulVec c w = 1)
    (h3 : w ⬝ᵥ c = 1) :
    z ≠ 0 ∧ (∀ x, D *ᵥ x = 0 → ∃ a : K, x = a • z) ∧ 0 < n := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hHD : H * D = 1 := by simpa using h1
    have hDH : D * H = 1 := mul_eq_one_comm.mp hHD
    have : w = 0 := by
      calc w = w ᵥ* (D * H) := by rw [hDH, vecMul_one]
        _ = 0 := by rw [← vecMul_vecMul, hw, zero_vecMul]
    simp [this] at h3
  · intro x hx
    refine ⟨r ⬝ᵥ x, ?_⟩
    have := congrArg (· *ᵥ x) h1
    simp only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, one_mulVec,
      vecMulVec_mulVec'] at this
    exact this.symm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dotProduct] at h3
    · exact hn

end TwoTerm

/-! ### The four-term complex in cancelled block form -/

section Block

variable {K : Type*} [Field K] {n : ℕ} {ι0 ι3 : Type*} [Fintype ι0] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι3]

/-- The index of the block decomposition of the torsion matrix (definition). -/
abbrev BlockIdx (ι0 ι3 : Type*) (n : ℕ) := ι0 ⊕ (ι3 ⊕ (Unit ⊕ Fin n))

/-- The even basis of the augmented block complex in block order: `C⁰`, the cancelled part of
`C²`, the class, the surviving part of `C²` (definition). -/
def blockE (ι0 ι3 : Type*) (n : ℕ) : BlockIdx ι0 ι3 n ≃ (ι0 ⊕ Unit) ⊕ (ι3 ⊕ Fin n) where
  toFun
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr (Sum.inl b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inr (Sum.inl u)) => Sum.inl (Sum.inr u)
    | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl a
    | Sum.inr (Sum.inl b) => Sum.inr (Sum.inl b)
    | Sum.inl (Sum.inr u) => Sum.inr (Sum.inr (Sum.inl u))
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr (Sum.inr k))
  left_inv := by rintro (a | b | u | k) <;> rfl
  right_inv := by rintro ((a | u) | (b | k)) <;> rfl

/-- The odd basis of the augmented block complex in block order: the cancelled part of `C¹`,
`C³`, the functional, the surviving part of `C¹` (definition). -/
def blockO (ι0 ι3 : Type*) (n : ℕ) : BlockIdx ι0 ι3 n ≃ (ι0 ⊕ Fin n) ⊕ (ι3 ⊕ Unit) where
  toFun
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr (Sum.inl b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inr (Sum.inl u)) => Sum.inr (Sum.inr u)
    | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inl (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl a
    | Sum.inr (Sum.inl b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr (Sum.inl u))
    | Sum.inl (Sum.inr k) => Sum.inr (Sum.inr (Sum.inr k))
  left_inv := by rintro (a | b | u | k) <;> rfl
  right_inv := by rintro ((a | k) | (b | u)) <;> rfl

/-- The sign of an orientation of the augmented block complex relative to the block order
(definition). -/
def orientSign (σ : (ι0 ⊕ Unit) ⊕ (ι3 ⊕ Fin n) ≃ (ι0 ⊕ Fin n) ⊕ (ι3 ⊕ Unit)) : ℤˣ :=
  Equiv.Perm.sign ((blockE ι0 ι3 n).trans (σ.trans (blockO ι0 ι3 n).symm))

theorem contraction_hOE_eq_zero {κe κo : Type*} [Fintype κe] [Fintype κo] [DecidableEq κe]
    [DecidableEq κo] {B : BasedCx K κe κo} (h : Contraction B) (i : κo) (j : κe)
    (hij : B.degO i ≠ B.degE j + -1) : h.hOE i j = 0 := by
  by_contra hne; exact hij (h.deg_hOE i j hne)

theorem contraction_hEO_eq_zero {κe κo : Type*} [Fintype κe] [Fintype κo] [DecidableEq κe]
    [DecidableEq κo] {B : BasedCx K κe κo} (h : Contraction B) (i : κe) (j : κo)
    (hij : B.degE i ≠ B.degO j + -1) : h.hEO i j = 0 := by
  by_contra hne; exact hij (h.deg_hEO i j hne)

/-- **The generic kernel of the block complex** (tex 4928–4934, 4987–4991): if the augmented
complex is contractible, the surviving class is nonzero, spans the kernel of `D`, and `n > 0`.
Kind: PROVED. -/
theorem block_kernel (C : FourCx K ι0 (ι0 ⊕ Fin n) (ι3 ⊕ Fin n) ι3) (z : ι0 ⊕ Fin n → K)
    (lam : ι3 ⊕ Fin n → K) (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0)
    (A0 : Matrix ι0 ι0 K) (A3 : Matrix ι3 ι3 K) (D : Matrix (Fin n) (Fin n) K)
    (hd0 : C.d0 = fromRows A0 0) (hd1 : C.d1 = fromBlocks 0 0 0 D) (hd2 : C.d2 = fromCols A3 0)
    (hA3 : A3.det ≠ 0) (h : Contraction (C.aug z lam hz hlam).toBased) :
    (fun k => z (Sum.inr k)) ≠ 0 ∧
      (∀ x, D *ᵥ x = 0 → ∃ a : K, x = a • fun k => z (Sum.inr k)) ∧ 0 < n := by
  set B := (C.aug z lam hz hlam).toBased with hB
  -- vanishing blocks of the contraction (degree)
  have hO11 : ∀ i j, h.hOE (Sum.inl i) (Sum.inl j) = 0 := fun i j =>
    contraction_hOE_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  have hO21 : ∀ i j, h.hOE (Sum.inr i) (Sum.inl j) = 0 := fun i j =>
    contraction_hOE_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  have hO22 : ∀ i j, h.hOE (Sum.inr i) (Sum.inr j) = 0 := fun i j =>
    contraction_hOE_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  have hE12 : ∀ i j, h.hEO (Sum.inl i) (Sum.inr j) = 0 := fun i j =>
    contraction_hEO_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  have hE21 : ∀ i j, h.hEO (Sum.inr i) (Sum.inl j) = 0 := fun i j =>
    contraction_hEO_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  -- the blocks of the contraction used below
  set z' : Fin n → K := fun k => z (Sum.inr k) with hz'
  set w' : Fin n → K := fun k => lam (Sum.inr k) with hw'
  set r : Fin n → K := fun k => h.hEO (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr k)) with hr
  set c : Fin n → K := fun k => h.hEO (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr ())) with hc
  set cW : ι3 → K := fun b => h.hEO (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr ())) with hcW
  set H : Matrix (Fin n) (Fin n) K := of fun k k' =>
    h.hOE (Sum.inl (Sum.inr k)) (Sum.inr (Sum.inr k')) with hH
  -- the cycle and the functional of the surviving block
  have hDz : D *ᵥ z' = 0 := by
    ext k; have := congrFun hz (Sum.inr k)
    simpa [hd1, mulVec, dotProduct, Fintype.sum_sum_type, hz'] using this
  have hwD : w' ᵥ* D = 0 := by
    ext k; have := congrFun hlam (Sum.inr k)
    simpa [hd1, vecMul, dotProduct, Fintype.sum_sum_type, hw'] using this
  -- the relations of the contraction
  have h1 : vecMulVec z' r + H * D = 1 := by
    ext k k'
    have e := congrFun (congrFun h.htpy_O (Sum.inl (Sum.inr k))) (Sum.inl (Sum.inr k'))
    simp [hB, FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply,
      Fintype.sum_sum_type, hd0, hd1, hO11, one_apply] at e
    simpa [vecMulVec_apply, mul_apply, hz', hr, hH, one_apply] using e
  have h2 : D * H + vecMulVec c w' = 1 := by
    ext k k'
    have e := congrFun (congrFun h.htpy_E (Sum.inr (Sum.inr k))) (Sum.inr (Sum.inr k'))
    simp [hB, FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply,
      Fintype.sum_sum_type, hd1, hd2, hE21, one_apply] at e
    simpa [vecMulVec_apply, mul_apply, hc, hw', hH, one_apply] using e
  have hcW0 : cW = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hA3
    ext b
    have e := congrFun (congrFun h.htpy_O (Sum.inr (Sum.inl b))) (Sum.inr (Sum.inr ()))
    simp [hB, FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply,
      Fintype.sum_sum_type, hd2, hO21, hO22] at e
    simpa [mulVec, dotProduct, hcW] using e
  have h3 : w' ⬝ᵥ c = 1 := by
    have e := congrFun (congrFun h.htpy_O (Sum.inr (Sum.inr ()))) (Sum.inr (Sum.inr ()))
    simp [hB, FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply,
      Fintype.sum_sum_type, hO21, hO22] at e
    have hcW' : ∀ b, h.hEO (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr ())) = 0 := fun b =>
      congrFun hcW0 b
    simpa [dotProduct, hw', hc, hcW'] using e
  exact kernel_of_relations D H z' w' r c hwD h1 h2 h3

/-- **The coordinate of a four-term complex in cancelled block form** (tex 4958–4963, 4983–4986):
if `d⁰ = [A₀; 0]`, `d¹ = [[0, 0], [0, D]]`, `d² = [A₃, 0]` with `det A₃ ≠ 0`, and the augmented
complex is contractible, then the Knudsen–Mumford coordinate of `[z] ⊗ [λ]` is the
class-functional coordinate of the surviving square block `D`, with class the surviving part of
`z` and functional the surviving part of `λ` times the torsion `± det A₀ det A₃` of the cancelled
disks. Kind: PROVED. -/
theorem kmCoord_block (C : FourCx K ι0 (ι0 ⊕ Fin n) (ι3 ⊕ Fin n) ι3) (z : ι0 ⊕ Fin n → K)
    (lam : ι3 ⊕ Fin n → K) (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0)
    (σ : (ι0 ⊕ Unit) ⊕ (ι3 ⊕ Fin n) ≃ (ι0 ⊕ Fin n) ⊕ (ι3 ⊕ Unit))
    (A0 : Matrix ι0 ι0 K) (A3 : Matrix ι3 ι3 K) (D : Matrix (Fin n) (Fin n) K)
    (hd0 : C.d0 = fromRows A0 0) (hd1 : C.d1 = fromBlocks 0 0 0 D) (hd2 : C.d2 = fromCols A3 0)
    (hA3 : A3.det ≠ 0) (h : Contraction (C.aug z lam hz hlam).toBased) :
    IsClassFunctionalCoord D (fun k => z (Sum.inr k))
      ((((orientSign σ : ℤ) : K) * A0.det * A3.det) • fun k => lam (Sum.inr k))
      (kmCoord C z lam hz hlam σ) := by
  set B := (C.aug z lam hz hlam).toBased with hB
  -- vanishing blocks of the contraction (degree)
  have hO11 : ∀ i j, h.hOE (Sum.inl i) (Sum.inl j) = 0 := fun i j =>
    contraction_hOE_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  have hO21 : ∀ i j, h.hOE (Sum.inr i) (Sum.inl j) = 0 := fun i j =>
    contraction_hOE_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  have hO22 : ∀ i j, h.hOE (Sum.inr i) (Sum.inr j) = 0 := fun i j =>
    contraction_hOE_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  have hE12 : ∀ i j, h.hEO (Sum.inl i) (Sum.inr j) = 0 := fun i j =>
    contraction_hEO_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  have hE21 : ∀ i j, h.hEO (Sum.inr i) (Sum.inl j) = 0 := fun i j =>
    contraction_hEO_eq_zero h _ _ (by simp [hB, FourCx.toBased_degE, FourCx.toBased_degO])
  -- the blocks of the contraction used below
  set z' : Fin n → K := fun k => z (Sum.inr k) with hz'
  set w' : Fin n → K := fun k => lam (Sum.inr k) with hw'
  set r : Fin n → K := fun k => h.hEO (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr k)) with hr
  set c : Fin n → K := fun k => h.hEO (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr ())) with hc
  set cW : ι3 → K := fun b => h.hEO (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr ())) with hcW
  set H : Matrix (Fin n) (Fin n) K := of fun k k' =>
    h.hOE (Sum.inl (Sum.inr k)) (Sum.inr (Sum.inr k')) with hH
  -- the cycle and the functional of the surviving block
  have hDz : D *ᵥ z' = 0 := by
    ext k; have := congrFun hz (Sum.inr k)
    simpa [hd1, mulVec, dotProduct, Fintype.sum_sum_type, hz'] using this
  have hwD : w' ᵥ* D = 0 := by
    ext k; have := congrFun hlam (Sum.inr k)
    simpa [hd1, vecMul, dotProduct, Fintype.sum_sum_type, hw'] using this
  -- the relations of the contraction
  have h1 : vecMulVec z' r + H * D = 1 := by
    ext k k'
    have e := congrFun (congrFun h.htpy_O (Sum.inl (Sum.inr k))) (Sum.inl (Sum.inr k'))
    simp [hB, FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply,
      Fintype.sum_sum_type, hd0, hd1, hO11, one_apply] at e
    simpa [vecMulVec_apply, mul_apply, hz', hr, hH, one_apply] using e
  have h2 : D * H + vecMulVec c w' = 1 := by
    ext k k'
    have e := congrFun (congrFun h.htpy_E (Sum.inr (Sum.inr k))) (Sum.inr (Sum.inr k'))
    simp [hB, FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply,
      Fintype.sum_sum_type, hd1, hd2, hE21, one_apply] at e
    simpa [vecMulVec_apply, mul_apply, hc, hw', hH, one_apply] using e
  have hcW0 : cW = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hA3
    ext b
    have e := congrFun (congrFun h.htpy_O (Sum.inr (Sum.inl b))) (Sum.inr (Sum.inr ()))
    simp [hB, FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply,
      Fintype.sum_sum_type, hd2, hO21, hO22] at e
    simpa [mulVec, dotProduct, hcW] using e
  have h3 : w' ⬝ᵥ c = 1 := by
    have e := congrFun (congrFun h.htpy_O (Sum.inr (Sum.inr ()))) (Sum.inr (Sum.inr ()))
    simp [hB, FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply,
      Fintype.sum_sum_type, hO21, hO22] at e
    have hcW' : ∀ b, h.hEO (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr ())) = 0 := fun b =>
      congrFun hcW0 b
    simpa [dotProduct, hw', hc, hcW'] using e
  have hcoord := classFunctionalCoord_of_relations D H z' w' r c hDz hwD h1 h2 h3
  -- the torsion determinant in block order
  set X := B.dOE + h.hOE with hX
  set Xb := X.submatrix (blockO ι0 ι3 n) (blockE ι0 ι3 n) with hXb
  have htau : tau B h σ = ((orientSign σ : ℤ) : K) * Xb.det := by
    unfold tau
    have : (B.dOE + h.hOE).submatrix σ id =
        ((Xb.submatrix ((blockE ι0 ι3 n).trans (σ.trans (blockO ι0 ι3 n).symm)) id).submatrix
          (blockE ι0 ι3 n).symm (blockE ι0 ι3 n).symm) := by
      ext i j; simp [hXb, hX]
    rw [this, det_submatrix_equiv_self, det_permute, orientSign]
  have h21 : Xb.toBlocks₂₁ = 0 := by
    ext (b | u | k) a <;>
      simp [toBlocks₂₁, hXb, hX, blockO, blockE, hB, FourCx.toBased_dOE, FourCx.aug, hd0, hO11,
        hO21]
  have h11 : Xb.toBlocks₁₁ = A0 := by
    ext a a'; simp [toBlocks₁₁, hXb, hX, blockO, blockE, hB, FourCx.toBased_dOE, FourCx.aug, hd0,
      hO11]
  set Z := Xb.toBlocks₂₂ with hZ
  have hZ12 : Z.toBlocks₁₂ = 0 := by
    ext b (u | k) <;>
      simp [hZ, toBlocks₁₂, toBlocks₂₂, hXb, hX, blockO, blockE, hB, FourCx.toBased_dOE,
        FourCx.aug, hd2, hO21, hO22]
  have hZ11 : Z.toBlocks₁₁ = A3 := by
    ext b b'; simp [hZ, toBlocks₁₁, toBlocks₂₂, hXb, hX, blockO, blockE, hB, FourCx.toBased_dOE,
      FourCx.aug, hd2, hO22]
  have hZ22 : Z.toBlocks₂₂ = tauBlock z' w' H := by
    ext (u | k) (u' | k') <;>
      simp [hZ, toBlocks₂₂, tauBlock, hXb, hX, blockO, blockE, hB, FourCx.toBased_dOE,
        FourCx.aug, hd0, hO11, hO21, hO22, hz', hw', hH]
  have hXdet : Xb.det = A0.det * (A3.det * (tauBlock z' w' H).det) := by
    rw [← fromBlocks_toBlocks Xb, h21, det_fromBlocks_zero₂₁, h11]
    rw [← hZ, ← fromBlocks_toBlocks Z, hZ12, det_fromBlocks_zero₁₂, hZ11, hZ22]
  have hkm : kmCoord C z lam hz hlam σ =
      ((orientSign σ : ℤ) : K) * A0.det * A3.det * (-(tauBlock z' w' H).det) := by
    unfold kmCoord
    rw [← hB, ← tau_eq_torsion B h σ, htau, hXdet]; ring
  rw [hkm]
  unfold IsClassFunctionalCoord at hcoord ⊢
  ext i j
  have := congrFun (congrFun hcoord i) j
  simp only [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply] at this ⊢
  linear_combination (((orientSign σ : ℤ) : K) * A0.det * A3.det) * this

end Block

/-! ### Change of basis and relabelling of a four-term complex -/

section Change

variable {K : Type*} [Field K] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- The four-term complex in new bases of `C¹` and `C²`: `T₁ d⁰`, `T₂ d¹ T₁⁻¹`, `d² T₂⁻¹`
(definition). -/
def fcChange (C : FourCx K ι0 ι1 ι2 ι3) (T1 T1i : Matrix ι1 ι1 K) (T2 T2i : Matrix ι2 ι2 K)
    (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1) : FourCx K ι0 ι1 ι2 ι3 where
  d0 := T1 * C.d0
  d1 := T2 * C.d1 * T1i
  d2 := C.d2 * T2i
  d10 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T1i, mul_eq_one_comm.mp h1, Matrix.one_mul,
      Matrix.mul_assoc, C.d10, Matrix.mul_zero]
  d21 := by
    rw [show C.d2 * T2i * (T2 * C.d1 * T1i) = C.d2 * (T2i * T2) * C.d1 * T1i by
      simp only [Matrix.mul_assoc], mul_eq_one_comm.mp h2, Matrix.mul_one, C.d21, Matrix.zero_mul]

omit [Fintype ι0] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι3] in
theorem fcChange_hz (C : FourCx K ι0 ι1 ι2 ι3) (T1 T1i : Matrix ι1 ι1 K)
    (T2 T2i : Matrix ι2 ι2 K) (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1) {z : ι1 → K}
    (hz : C.d1 *ᵥ z = 0) : (fcChange C T1 T1i T2 T2i h1 h2).d1 *ᵥ (T1 *ᵥ z) = 0 := by
  change (T2 * C.d1 * T1i) *ᵥ (T1 *ᵥ z) = 0
  rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp h1, Matrix.mul_one,
    ← mulVec_mulVec, hz, mulVec_zero]

omit [Fintype ι0] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι3] in
theorem fcChange_hlam (C : FourCx K ι0 ι1 ι2 ι3) (T1 T1i : Matrix ι1 ι1 K)
    (T2 T2i : Matrix ι2 ι2 K) (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1) {lam : ι2 → K}
    (hlam : lam ᵥ* C.d1 = 0) : (lam ᵥ* T2i) ᵥ* (fcChange C T1 T1i T2 T2i h1 h2).d1 = 0 := by
  change (lam ᵥ* T2i) ᵥ* (T2 * C.d1 * T1i) = 0
  rw [vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.mp h2,
    Matrix.one_mul, ← vecMul_vecMul, hlam, zero_vecMul]

theorem hasDeg_fromBlocks_diag {m n : Type*} (A : Matrix m m K) (B : Matrix n n K) (bm : m → ℤ)
    (bn : n → ℤ) (hA : HasDeg A bm bm 0) (hB : HasDeg B bn bn 0) :
    HasDeg (fromBlocks A 0 0 B) (Sum.elim bm bn) (Sum.elim bm bn) 0 := by
  rintro (i | i) (j | j) h
  · exact hA i j h
  · exact absurd rfl h
  · exact absurd rfl h
  · exact hB i j h

theorem hasDeg_const {m : Type*} (A : Matrix m m K) (a : ℤ) :
    HasDeg A (fun _ => a) (fun _ => a) 0 := fun _ _ _ => by ring

/-- The graded change of basis of the augmented complex induced by `T₁`, `T₂` (definition). -/
def augChange (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K) (lam : ι2 → K) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C.d1 = 0) (T1 T1i : Matrix ι1 ι1 K) (T2 T2i : Matrix ι2 ι2 K)
    (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1) : GradedBasisChange (C.aug z lam hz hlam).toBased where
  Pe := fromBlocks 1 0 0 T2
  Qe := fromBlocks 1 0 0 T2i
  Po := fromBlocks T1 0 0 1
  Qo := fromBlocks T1i 0 0 1
  hPQe := by rw [fromBlocks_multiply]; simp [h2]
  hPQo := by rw [fromBlocks_multiply]; simp [h1]
  deg_Pe := by
    rw [FourCx.toBased_degE]; exact hasDeg_fromBlocks_diag _ _ _ _ (hasDeg_const _ _)
      (hasDeg_const _ _)
  deg_Qe := by
    rw [FourCx.toBased_degE]; exact hasDeg_fromBlocks_diag _ _ _ _ (hasDeg_const _ _)
      (hasDeg_const _ _)
  deg_Po := by
    rw [FourCx.toBased_degO]; exact hasDeg_fromBlocks_diag _ _ _ _ (hasDeg_const _ _)
      (hasDeg_const _ _)
  deg_Qo := by
    rw [FourCx.toBased_degO]; exact hasDeg_fromBlocks_diag _ _ _ _ (hasDeg_const _ _)
      (hasDeg_const _ _)

theorem basedCx_ext {κe κo : Type*} [Fintype κe] [Fintype κo] {B B' : BasedCx K κe κo}
    (h1 : B.degE = B'.degE) (h2 : B.degO = B'.degO) (h3 : B.dOE = B'.dOE)
    (h4 : B.dEO = B'.dEO) : B = B' := by
  cases B; cases B'; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

/-- The augmented complex in the new bases is the augmented complex of the changed complex, with
class `T₁ z` and functional `λ T₂⁻¹`. Kind: PROVED. -/
theorem aug_rebase_eq (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K) (lam : ι2 → K)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (T1 T1i : Matrix ι1 ι1 K)
    (T2 T2i : Matrix ι2 ι2 K) (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1) :
    (C.aug z lam hz hlam).toBased.rebase (augChange C z lam hz hlam T1 T1i T2 T2i h1 h2) =
      ((fcChange C T1 T1i T2 T2i h1 h2).aug (T1 *ᵥ z) (lam ᵥ* T2i)
        (fcChange_hz C T1 T1i T2 T2i h1 h2 hz) (fcChange_hlam C T1 T1i T2 T2i h1 h2 hlam)).toBased := by
  refine basedCx_ext rfl rfl ?_ ?_
  · change fromBlocks T1 0 0 1 * fromBlocks (fromCols C.d0 (replicateCol Unit z)) 0 0
      (fromRows C.d2 (replicateRow Unit lam)) * fromBlocks 1 0 0 T2i = fromBlocks
      (fromCols (T1 * C.d0) (replicateCol Unit (T1 *ᵥ z))) 0 0
      (fromRows (C.d2 * T2i) (replicateRow Unit (lam ᵥ* T2i)))
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul]
    congr 1
    · ext i (j | j) <;> simp [mul_apply, mulVec, dotProduct]
    · ext (i | i) j <;> simp [mul_apply, vecMul, dotProduct]
  · change fromBlocks 1 0 0 T2 * fromBlocks 0 0 C.d1 0 * fromBlocks T1i 0 0 1 =
      fromBlocks 0 0 (T2 * C.d1 * T1i) 0
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp

/-- **Change of basis of the Knudsen–Mumford coordinate**: for a contractible augmented complex,
the coordinate of the changed complex is `det T₁ · u · det T₂⁻¹`, and the changed augmented
complex is contractible. Kind: PROVED. -/
theorem kmCoord_change (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K) (lam : ι2 → K)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (T1 T1i : Matrix ι1 ι1 K)
    (T2 T2i : Matrix ι2 ι2 K) (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) (h : Contraction (C.aug z lam hz hlam).toBased) :
    Nonempty (Contraction ((fcChange C T1 T1i T2 T2i h1 h2).aug (T1 *ᵥ z) (lam ᵥ* T2i)
        (fcChange_hz C T1 T1i T2 T2i h1 h2 hz) (fcChange_hlam C T1 T1i T2 T2i h1 h2 hlam)).toBased) ∧
      kmCoord (fcChange C T1 T1i T2 T2i h1 h2) (T1 *ᵥ z) (lam ᵥ* T2i)
        (fcChange_hz C T1 T1i T2 T2i h1 h2 hz) (fcChange_hlam C T1 T1i T2 T2i h1 h2 hlam) σ =
        T1.det * kmCoord C z lam hz hlam σ * T2i.det := by
  have heq := aug_rebase_eq C z lam hz hlam T1 T1i T2 T2i h1 h2
  set P := augChange C z lam hz hlam T1 T1i T2 T2i h1 h2
  have hP := tau_rebase _ h P σ
  have hPo : P.Po.det = T1.det := by
    change (fromBlocks T1 0 0 (1 : Matrix (ι3 ⊕ Unit) (ι3 ⊕ Unit) K)).det = _
    rw [det_fromBlocks_zero₂₁]; simp
  have hQe : P.Qe.det = T2i.det := by
    change (fromBlocks (1 : Matrix (ι0 ⊕ Unit) (ι0 ⊕ Unit) K) 0 0 T2i).det = _
    rw [det_fromBlocks_zero₂₁]; simp
  refine ⟨⟨heq ▸ h.rebase P⟩, ?_⟩
  unfold kmCoord
  rw [← heq, ← tau_eq_torsion _ (h.rebase P), hP, hPo, hQe, ← tau_eq_torsion _ h]
  ring

/-- The four-term complex with `C¹`, `C²` relabelled (definition). -/
def fcRelabel {ι1' ι2' : Type*} [Fintype ι1'] [Fintype ι2'] (C : FourCx K ι0 ι1 ι2 ι3)
    (e1 : ι1 ≃ ι1') (e2 : ι2 ≃ ι2') : FourCx K ι0 ι1' ι2' ι3 where
  d0 := C.d0.submatrix e1.symm id
  d1 := C.d1.submatrix e2.symm e1.symm
  d2 := C.d2.submatrix id e2.symm
  d10 := by rw [submatrix_mul_equiv, C.d10]; rfl
  d21 := by rw [submatrix_mul_equiv, C.d21]; rfl

variable {ι1' ι2' : Type*} [Fintype ι1'] [Fintype ι2'] [DecidableEq ι1'] [DecidableEq ι2']

omit [Fintype ι0] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι1'] [DecidableEq ι2'] in
theorem fcRelabel_hz (C : FourCx K ι0 ι1 ι2 ι3) (e1 : ι1 ≃ ι1') (e2 : ι2 ≃ ι2')
    {z : ι1 → K} (hz : C.d1 *ᵥ z = 0) : (fcRelabel C e1 e2).d1 *ᵥ (z ∘ e1.symm) = 0 := by
  change C.d1.submatrix e2.symm e1.symm *ᵥ (z ∘ e1.symm) = 0
  rw [submatrix_mulVec_equiv]
  have : (z ∘ e1.symm) ∘ e1.symm.symm = z := by ext; simp
  rw [this, hz]; rfl

omit [Fintype ι0] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι1'] [DecidableEq ι2'] in
theorem fcRelabel_hlam (C : FourCx K ι0 ι1 ι2 ι3) (e1 : ι1 ≃ ι1') (e2 : ι2 ≃ ι2')
    {lam : ι2 → K} (hlam : lam ᵥ* C.d1 = 0) : (lam ∘ e2.symm) ᵥ* (fcRelabel C e1 e2).d1 = 0 := by
  change (lam ∘ e2.symm) ᵥ* C.d1.submatrix e2.symm e1.symm = 0
  rw [submatrix_vecMul_equiv]
  have : (lam ∘ e2.symm) ∘ e2.symm.symm = lam := by ext; simp
  rw [this, hlam]; rfl

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] [DecidableEq ι1']
  [DecidableEq ι2'] in
/-- The relabelled augmented complex is the relabelling of the augmented complex. -/
theorem aug_relabel_eq (C : FourCx K ι0 ι1 ι2 ι3) (e1 : ι1 ≃ ι1') (e2 : ι2 ≃ ι2') (z : ι1 → K)
    (lam : ι2 → K) (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) :
    ((fcRelabel C e1 e2).aug (z ∘ e1.symm) (lam ∘ e2.symm) (fcRelabel_hz C e1 e2 hz)
        (fcRelabel_hlam C e1 e2 hlam)).toBased =
      (C.aug z lam hz hlam).toBased.reindex ((Equiv.refl _).sumCongr e2)
        (e1.sumCongr (Equiv.refl _)) := by
  apply basedCx_ext
  · funext x; rcases x with ((a | u) | b) <;> rfl
  · funext x; rcases x with (a | (b | u)) <;> rfl
  · ext (i | (i | i)) ((j | j) | j) <;>
      simp [FourCx.toBased, FourCx.aug, fcRelabel, BasedCx.reindex]
  · ext ((i | i) | i) (j | (j | j)) <;>
      simp [FourCx.toBased, FourCx.aug, fcRelabel, BasedCx.reindex]

/-- **Relabelling the Knudsen–Mumford coordinate** (orientation transported). Kind: PROVED. -/
theorem kmCoord_relabel (C : FourCx K ι0 ι1 ι2 ι3) (e1 : ι1 ≃ ι1') (e2 : ι2 ≃ ι2') (z : ι1 → K)
    (lam : ι2 → K) (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) (h : Contraction (C.aug z lam hz hlam).toBased) :
    Nonempty (Contraction ((fcRelabel C e1 e2).aug (z ∘ e1.symm) (lam ∘ e2.symm)
        (fcRelabel_hz C e1 e2 hz) (fcRelabel_hlam C e1 e2 hlam)).toBased) ∧
      kmCoord (fcRelabel C e1 e2) (z ∘ e1.symm) (lam ∘ e2.symm) (fcRelabel_hz C e1 e2 hz)
        (fcRelabel_hlam C e1 e2 hlam)
        (((Equiv.refl _).sumCongr e2).symm.trans (σ.trans (e1.sumCongr (Equiv.refl _)))) =
        kmCoord C z lam hz hlam σ := by
  have heq := aug_relabel_eq C e1 e2 z lam hz hlam
  refine ⟨⟨heq ▸ h.reindex _ _⟩, ?_⟩
  unfold kmCoord
  rw [heq, torsion_reindex _ h]

end Change

/-! ### The cancellation over a field -/

section Cancel

variable {K : Type*} [Field K] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] {n : ℕ}

theorem isClassFunctionalCoord_smul_right {D : Matrix (Fin n) (Fin n) K} {z w : Fin n → K}
    {u : K} (b : K) (h : IsClassFunctionalCoord D z w u) :
    IsClassFunctionalCoord D z (b • w) (b * u) := by
  unfold IsClassFunctionalCoord at h ⊢
  ext i j
  have := congrFun (congrFun h i) j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply] at this ⊢
  linear_combination b * this

/-- The orientation of the cancelled block complex transported from `σ` (definition). -/
def cancelOrient (e1 : ι1 ≃ ι0 ⊕ Fin n) (e2 : ι2 ≃ ι3 ⊕ Fin n)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) :
    (ι0 ⊕ Unit) ⊕ (ι3 ⊕ Fin n) ≃ (ι0 ⊕ Fin n) ⊕ (ι3 ⊕ Unit) :=
  ((Equiv.refl _).sumCongr e2).symm.trans (σ.trans (e1.sumCongr (Equiv.refl _)))

/-- The torsion factor of the cancellation: the determinants of the basis changes and of the
cancelled disks, with the orientation sign (definition). -/
def cancelFactor (T1i : Matrix ι1 ι1 K) (T2 : Matrix ι2 ι2 K) (A0 : Matrix ι0 ι0 K)
    (A3 : Matrix ι3 ι3 K) (e1 : ι1 ≃ ι0 ⊕ Fin n) (e2 : ι2 ≃ ι3 ⊕ Fin n)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) : K :=
  T1i.det * T2.det * (((orientSign (cancelOrient e1 e2 σ) : ℤ) : K) * A0.det * A3.det)

/-- **Cancellation of the degree-zero and degree-three disks** (tex 4958–4963, 4983–4986): for a
four-term complex over a field whose augmented complex is contractible, and bases of `C¹`, `C²` in
which `d⁰ = [A₀; 0]`, `d¹ = [[0, 0], [0, D]]`, `d² = [A₃, 0]` (`det A₃ ≠ 0`), the
Knudsen–Mumford coordinate of `[z] ⊗ [λ]` is the class-functional coordinate of the surviving
square block `D`, with class the surviving coordinates of `z` and functional the surviving
coordinates of `λ` times the torsion factor of the cancellation. Kind: PROVED. -/
theorem kmCoord_cancel (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K) (lam : ι2 → K)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit))
    (h : Contraction (C.aug z lam hz hlam).toBased) (T1 T1i : Matrix ι1 ι1 K)
    (T2 T2i : Matrix ι2 ι2 K) (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1) (e1 : ι1 ≃ ι0 ⊕ Fin n)
    (e2 : ι2 ≃ ι3 ⊕ Fin n) (A0 : Matrix ι0 ι0 K) (A3 : Matrix ι3 ι3 K)
    (D : Matrix (Fin n) (Fin n) K)
    (hb0 : (T1 * C.d0).submatrix e1.symm id = fromRows A0 0)
    (hb1 : (T2 * C.d1 * T1i).submatrix e2.symm e1.symm = fromBlocks 0 0 0 D)
    (hb2 : (C.d2 * T2i).submatrix id e2.symm = fromCols A3 0) (hA3 : A3.det ≠ 0) :
    IsClassFunctionalCoord D (fun k => (T1 *ᵥ z) (e1.symm (Sum.inr k)))
      (cancelFactor T1i T2 A0 A3 e1 e2 σ • fun k => (lam ᵥ* T2i) (e2.symm (Sum.inr k)))
      (kmCoord C z lam hz hlam σ) := by
  obtain ⟨⟨h'⟩, hc⟩ := kmCoord_change C z lam hz hlam T1 T1i T2 T2i h1 h2 σ h
  obtain ⟨⟨h''⟩, hr⟩ := kmCoord_relabel (fcChange C T1 T1i T2 T2i h1 h2) e1 e2 (T1 *ᵥ z)
    (lam ᵥ* T2i) _ _ σ h'
  have hB := kmCoord_block (fcRelabel (fcChange C T1 T1i T2 T2i h1 h2) e1 e2) _ _ _ _
    (cancelOrient e1 e2 σ) A0 A3 D hb0 hb1 hb2 hA3 h''
  have hB' := isClassFunctionalCoord_smul_right (T1i.det * T2.det) hB
  have hk : kmCoord (fcRelabel (fcChange C T1 T1i T2 T2i h1 h2) e1 e2) ((T1 *ᵥ z) ∘ e1.symm)
      ((lam ᵥ* T2i) ∘ e2.symm) (fcRelabel_hz _ e1 e2 (fcChange_hz C T1 T1i T2 T2i h1 h2 hz))
      (fcRelabel_hlam _ e1 e2 (fcChange_hlam C T1 T1i T2 T2i h1 h2 hlam))
      (cancelOrient e1 e2 σ) = T1.det * kmCoord C z lam hz hlam σ * T2i.det := by
    rw [cancelOrient, hr, hc]
  rw [hk] at hB'
  have hd1 : T1i.det * T1.det = 1 := by rw [← det_mul, mul_eq_one_comm.mp h1, det_one]
  have hd2 : T2.det * T2i.det = 1 := by rw [← det_mul, h2, det_one]
  have he : T1i.det * T2.det * (T1.det * kmCoord C z lam hz hlam σ * T2i.det) =
      kmCoord C z lam hz hlam σ := by
    linear_combination (T2.det * T2i.det * kmCoord C z lam hz hlam σ) * hd1 +
      kmCoord C z lam hz hlam σ * hd2
  rw [he, smul_smul] at hB'
  simpa [cancelFactor, mul_assoc] using hB'

/-- **The generic kernel after the cancellation** (tex 4928–4934): under the hypotheses of
`kmCoord_cancel`, the surviving class is nonzero and spans the kernel of `D`, and `n > 0`.
Kind: PROVED. -/
theorem kernel_cancel (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K) (lam : ι2 → K)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0)
    (h : Contraction (C.aug z lam hz hlam).toBased) (T1 T1i : Matrix ι1 ι1 K)
    (T2 T2i : Matrix ι2 ι2 K) (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1) (e1 : ι1 ≃ ι0 ⊕ Fin n)
    (e2 : ι2 ≃ ι3 ⊕ Fin n) (A0 : Matrix ι0 ι0 K) (A3 : Matrix ι3 ι3 K)
    (D : Matrix (Fin n) (Fin n) K)
    (hb0 : (T1 * C.d0).submatrix e1.symm id = fromRows A0 0)
    (hb1 : (T2 * C.d1 * T1i).submatrix e2.symm e1.symm = fromBlocks 0 0 0 D)
    (hb2 : (C.d2 * T2i).submatrix id e2.symm = fromCols A3 0) (hA3 : A3.det ≠ 0) :
    (fun k => (T1 *ᵥ z) (e1.symm (Sum.inr k))) ≠ 0 ∧
      (∀ x, D *ᵥ x = 0 → ∃ a : K, x = a • fun k => (T1 *ᵥ z) (e1.symm (Sum.inr k))) ∧
      0 < n := by
  let σ0 : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit) :=
    ((Equiv.refl _).sumCongr e2).trans ((blockE ι0 ι3 n).symm.trans
      ((blockO ι0 ι3 n).trans (e1.symm.sumCongr (Equiv.refl _))))
  obtain ⟨⟨h'⟩, -⟩ := kmCoord_change C z lam hz hlam T1 T1i T2 T2i h1 h2 σ0 h
  obtain ⟨⟨h''⟩, -⟩ := kmCoord_relabel (fcChange C T1 T1i T2 T2i h1 h2) e1 e2 (T1 *ᵥ z)
    (lam ᵥ* T2i) _ _ σ0 h'
  exact block_kernel (fcRelabel (fcChange C T1 T1i T2 T2i h1 h2) e1 e2) _ _ _ _ A0 A3 D hb0 hb1
    hb2 hA3 h''

end Cancel

end ZInQ.Contrib.OneProof.MsProp96
