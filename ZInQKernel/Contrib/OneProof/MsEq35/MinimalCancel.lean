import Mathlib

/-!
# Two-term minimal models over a local ring: cancelling unit entries

A finite free two-term complex `[R^n --M--> R^n]` over a commutative local ring `R` is
homotopy equivalent to a minimal one (all differential entries in the maximal ideal):
whenever some entry of `M` is a unit, invertible row and column operations split off a
`1 × 1` identity block (a contractible unit disk), and one recurses on the complement.

This file proves the matrix form of that statement: there are invertible `P`, `Q` with
`P * M * Q = diag(1_c, M')` up to a relabelling of the basis, where `M'` is minimal.
It also records how cycles, cocycles, determinants and adjugates transport along the
reduction.
-/

namespace ZInQ.Manuscript.MsEq35

open Matrix

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- All entries lie in the maximal ideal. -/
def IsMinimalMat {m n : Type*} (M : Matrix m n R) : Prop :=
  ∀ i j, M i j ∈ IsLocalRing.maximalIdeal R

/-- A minimal reduction of a square matrix: invertible base changes `P`, `Q` with
`P * M * Q = diag(1, M')`, `M'` minimal. -/
structure MinimalReduction {n : ℕ} (M : Matrix (Fin n) (Fin n) R) where
  k : ℕ
  /-- number of cancelled unit disks -/
  c : ℕ
  hck : c + k = n
  e : Fin c ⊕ Fin k ≃ Fin n
  P : Matrix (Fin n) (Fin n) R
  P' : Matrix (Fin n) (Fin n) R
  Q : Matrix (Fin n) (Fin n) R
  Q' : Matrix (Fin n) (Fin n) R
  hPP' : P * P' = 1
  hP'P : P' * P = 1
  hQQ' : Q * Q' = 1
  hQ'Q : Q' * Q = 1
  M' : Matrix (Fin k) (Fin k) R
  hmin : IsMinimalMat M'
  hD : P * M * Q =
    (fromBlocks (1 : Matrix (Fin c) (Fin c) R) 0 0 M').submatrix e.symm e.symm

section General

/-- Reindexing criterion: `A = B` relabelled along `g` iff `A` pulled back along `g` is `B`. -/
theorem eq_submatrix_symm_iff {S α β : Type*} (g : α ≃ β) (A : Matrix β β S)
    (B : Matrix α α S) : A = B.submatrix g.symm g.symm ↔ A.submatrix g g = B := by
  constructor
  · rintro rfl; ext; simp
  · rintro rfl; ext; simp

/-- A minimal reduction with arbitrary finite index types for the cancelled part and the
minimal part. -/
def HasGenRed {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) : Prop :=
  ∃ (γ κ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (_ : Fintype κ) (_ : DecidableEq κ)
    (e : γ ⊕ κ ≃ ι) (P P' Q Q' : Matrix ι ι R) (M' : Matrix κ κ R),
    P * P' = 1 ∧ P' * P = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧ IsMinimalMat M' ∧
    P * M * Q = (fromBlocks (1 : Matrix γ γ R) 0 0 M').submatrix e.symm e.symm

theorem HasGenRed.of_equiv {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι R}
    (P0 P0' Q0 Q0' : Matrix ι ι R) (h1 : P0 * P0' = 1) (h2 : P0' * P0 = 1)
    (h3 : Q0 * Q0' = 1) (h4 : Q0' * Q0 = 1) (hN : P0 * M * Q0 = N) (h : HasGenRed N) :
    HasGenRed M := by
  obtain ⟨γ, κ, _, _, _, _, e, P, P', Q, Q', M', hPP', hP'P, hQQ', hQ'Q, hmin, hD⟩ := h
  refine ⟨γ, κ, inferInstance, inferInstance, inferInstance, inferInstance, e, P * P0,
    P0' * P', Q0 * Q, Q' * Q0', M', ?_, ?_, ?_, ?_, hmin, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P0, h1, Matrix.one_mul, hPP']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', hP'P, Matrix.one_mul, h2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ', Matrix.one_mul, h3]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q0', h4, Matrix.one_mul, hQ'Q]
  · rw [← hD, ← hN]; simp only [Matrix.mul_assoc]

theorem HasGenRed.of_submatrix {ι κ0 : Type} [Fintype ι] [DecidableEq ι] [Fintype κ0]
    [DecidableEq κ0] (f : κ0 ≃ ι) {M : Matrix ι ι R} (h : HasGenRed (M.submatrix f f)) :
    HasGenRed M := by
  obtain ⟨γ, κ, _, _, _, _, e, P, P', Q, Q', M', hPP', hP'P, hQQ', hQ'Q, hmin, hD⟩ := h
  refine ⟨γ, κ, inferInstance, inferInstance, inferInstance, inferInstance, e.trans f,
    P.submatrix f.symm f.symm, P'.submatrix f.symm f.symm, Q.submatrix f.symm f.symm,
    Q'.submatrix f.symm f.symm, M', ?_, ?_, ?_, ?_, hmin, ?_⟩
  · rw [submatrix_mul_equiv, hPP', submatrix_one_equiv]
  · rw [submatrix_mul_equiv, hP'P, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, hQQ', submatrix_one_equiv]
  · rw [submatrix_mul_equiv, hQ'Q, submatrix_one_equiv]
  · rw [eq_submatrix_symm_iff] at hD ⊢
    rw [← hD]
    have hM : M = (M.submatrix f f).submatrix f.symm f.symm := by ext; simp
    rw [hM, submatrix_mul_equiv, submatrix_mul_equiv]
    ext a b
    simp

theorem HasGenRed.of_minimal {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (h : IsMinimalMat M) : HasGenRed M := by
  refine ⟨Empty, ι, inferInstance, inferInstance, inferInstance, inferInstance,
    Equiv.emptySum Empty ι, 1, 1, 1, 1, M, by simp, by simp, by simp, by simp, h, ?_⟩
  rw [eq_submatrix_symm_iff]
  ext (a | a) (b | b)
  · exact a.elim
  · exact a.elim
  · exact b.elim
  · simp

theorem HasGenRed.fromBlocks_one {γ0 κ0 : Type} [Fintype γ0] [DecidableEq γ0] [Fintype κ0]
    [DecidableEq κ0] {S : Matrix κ0 κ0 R} (h : HasGenRed S) :
    HasGenRed (fromBlocks (1 : Matrix γ0 γ0 R) 0 0 S) := by
  obtain ⟨γ, κ, _, _, _, _, e, P, P', Q, Q', M', hPP', hP'P, hQQ', hQ'Q, hmin, hD⟩ := h
  refine ⟨γ0 ⊕ γ, κ, inferInstance, inferInstance, inferInstance, inferInstance,
    (Equiv.sumAssoc γ0 γ κ).trans (Equiv.sumCongr (Equiv.refl γ0) e),
    fromBlocks 1 0 0 P, fromBlocks 1 0 0 P', fromBlocks 1 0 0 Q, fromBlocks 1 0 0 Q', M',
    ?_, ?_, ?_, ?_, hmin, ?_⟩
  · simp [fromBlocks_multiply, hPP']
  · simp [fromBlocks_multiply, hP'P]
  · simp [fromBlocks_multiply, hQQ']
  · simp [fromBlocks_multiply, hQ'Q]
  · rw [eq_submatrix_symm_iff]
    have hb : fromBlocks (1 : Matrix γ0 γ0 R) 0 0 P * fromBlocks 1 0 0 S * fromBlocks 1 0 0 Q
        = fromBlocks 1 0 0 (P * S * Q) := by
      simp [fromBlocks_multiply]
    rw [hb, hD]
    ext ((a | a) | a) ((b | b) | b) <;> simp [one_apply]

/-- Elimination around an invertible corner block (Schur complement). -/
theorem HasGenRed.schur {γ0 κ0 : Type} [Fintype γ0] [DecidableEq γ0] [Fintype κ0]
    [DecidableEq κ0] (A : Matrix γ0 γ0 R) (B : Matrix γ0 κ0 R) (C : Matrix κ0 γ0 R)
    (D : Matrix κ0 κ0 R) (hA : IsUnit A.det) (h : HasGenRed (D - C * A⁻¹ * B)) :
    HasGenRed (fromBlocks A B C D) := by
  set Ai := A⁻¹
  have hAAi : A * Ai = 1 := mul_nonsing_inv A hA
  have hAiA : Ai * A = 1 := nonsing_inv_mul A hA
  have hL : fromBlocks Ai 0 (-(C * Ai)) 1 * fromBlocks A B C D
      = fromBlocks 1 (Ai * B) 0 (D - C * Ai * B) := by
    rw [fromBlocks_multiply]
    congr 1
    · simp [hAiA]
    · simp
    · simp only [Matrix.neg_mul, Matrix.mul_assoc, hAiA, Matrix.mul_one, Matrix.one_mul,
        neg_add_cancel]
    · simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc]
      abel
  have hU : fromBlocks 1 (Ai * B) 0 (D - C * Ai * B) * fromBlocks 1 (-(Ai * B)) 0 1
      = fromBlocks (1 : Matrix γ0 γ0 R) 0 0 (D - C * Ai * B) := by
    rw [fromBlocks_multiply]
    congr 1 <;> simp
  refine HasGenRed.of_equiv (fromBlocks Ai 0 (-(C * Ai)) 1) (fromBlocks A 0 C 1)
    (fromBlocks 1 (-(Ai * B)) 0 1) (fromBlocks 1 (Ai * B) 0 1) ?_ ?_ ?_ ?_
    (N := fromBlocks 1 0 0 (D - C * Ai * B)) ?_ (HasGenRed.fromBlocks_one h)
  · rw [fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp [hAiA]
    · simp
    · simp only [Matrix.neg_mul, Matrix.mul_assoc, hAiA, Matrix.mul_one, Matrix.one_mul,
        neg_add_cancel]
    · simp
  · rw [fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp [hAAi]
    · simp
    · simp only [Matrix.one_mul, Matrix.mul_neg, add_neg_cancel]
    · simp
  · rw [fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> simp
  · rw [fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> simp
  · rw [hL, hU]

/-- A unit entry: some entry outside the maximal ideal. -/
theorem isUnit_of_not_mem {x : R} (hx : x ∉ IsLocalRing.maximalIdeal R) : IsUnit x := by
  by_contra h
  exact hx ((IsLocalRing.mem_maximalIdeal _).2 h)

/-- Column transposition moving the entry `(i, j)` to `(i, i)`. -/
theorem HasGenRed.of_swap {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (i j : ι)
    (h : HasGenRed (M.submatrix id (Equiv.swap i j))) : HasGenRed M := by
  set Qs : Matrix ι ι R := (1 : Matrix ι ι R).submatrix (Equiv.swap i j) id with hQs
  have hQs2 : Qs * Qs = 1 := by
    rw [hQs, mul_submatrix_one]
    ext a b
    simp [one_apply]
  have hM1' : 1 * M * Qs = M.submatrix id (Equiv.swap i j) := by
    rw [Matrix.one_mul, hQs, mul_submatrix_one]
    ext a b
    simp
  exact HasGenRed.of_equiv 1 1 Qs Qs (by simp) (by simp) hQs2 hQs2 hM1' h

theorem hasGenRed_aux (N : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι = N → ∀ (M : Matrix ι ι R), HasGenRed M := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro ι _ _ hcard M
  by_cases hmin : IsMinimalMat M
  · exact HasGenRed.of_minimal hmin
  simp only [IsMinimalMat, not_forall] at hmin
  obtain ⟨i, j, hij⟩ := hmin
  have hu : IsUnit (M i j) := isUnit_of_not_mem hij
  refine HasGenRed.of_swap M i j ?_
  set M1 : Matrix ι ι R := M.submatrix id (Equiv.swap i j) with hM1
  have hu1 : IsUnit (M1 i i) := by simpa [hM1] using hu
  -- split off the pivot index
  let f := Equiv.sumCompl (fun x : ι => x = i)
  refine HasGenRed.of_submatrix f ?_
  have hcardlt : Fintype.card {x : ι // ¬ x = i} < N :=
    hcard ▸ Fintype.card_subtype_lt (p := fun x : ι => ¬ x = i) (x := i) (by simp)
  rw [← fromBlocks_toBlocks (M1.submatrix f f)]
  refine HasGenRed.schur _ _ _ _ ?_ (ih _ hcardlt _ rfl _)
  rw [det_unique]
  exact hu1

end General

theorem nonempty_minimalReduction {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Nonempty (MinimalReduction M) := by
  obtain ⟨γ, κ, _, _, _, _, e, P, P', Q, Q', M', hPP', hP'P, hQQ', hQ'Q, hmin, hD⟩ :=
    hasGenRed_aux _ (Fin n) rfl M
  let eγ := Fintype.equivFin γ
  let eκ := Fintype.equivFin κ
  let e' : Fin (Fintype.card γ) ⊕ Fin (Fintype.card κ) ≃ Fin n :=
    (Equiv.sumCongr eγ.symm eκ.symm).trans e
  refine ⟨⟨Fintype.card κ, Fintype.card γ, ?_, e', P, P', Q, Q', hPP', hP'P, hQQ', hQ'Q,
    M'.submatrix eκ.symm eκ.symm, ?_, ?_⟩⟩
  · have := Fintype.card_congr e
    simpa [Fintype.card_sum] using this
  · intro a b; exact hmin _ _
  · rw [hD, eq_submatrix_symm_iff]
    ext (a | a) (b | b) <;> simp [e', one_apply]

namespace MinimalReduction

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (X : MinimalReduction M)

/-- transported cycle -/
def zOf (z : Fin n → R) : Fin X.k → R := fun j => (X.Q' *ᵥ z) (X.e (Sum.inr j))

/-- transported functional -/
def lamOf (l : Fin n → R) : Fin X.k → R := fun j => (l ᵥ* X.P') (X.e (Sum.inr j))

/-- The block form kills the transported cycle. -/
theorem blocks_mulVec {z : Fin n → R} (hz : M *ᵥ z = 0) :
    fromBlocks (1 : Matrix (Fin X.c) (Fin X.c) R) 0 0 X.M' *ᵥ ((X.Q' *ᵥ z) ∘ X.e) = 0 := by
  have h1 : (X.P * M * X.Q) *ᵥ (X.Q' *ᵥ z) = 0 := by
    rw [mulVec_mulVec, Matrix.mul_assoc (X.P * M), X.hQQ', Matrix.mul_one, ← mulVec_mulVec,
      hz, mulVec_zero]
  rw [X.hD, submatrix_mulVec_equiv] at h1
  funext x
  have := congrFun h1 (X.e x)
  simpa using this

/-- The transported functional kills the block form. -/
theorem vecMul_blocks {l : Fin n → R} (hl : l ᵥ* M = 0) :
    ((l ᵥ* X.P') ∘ X.e) ᵥ* fromBlocks (1 : Matrix (Fin X.c) (Fin X.c) R) 0 0 X.M' = 0 := by
  have h1 : (l ᵥ* X.P') ᵥ* (X.P * M * X.Q) = 0 := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, X.hP'P, Matrix.one_mul,
      ← vecMul_vecMul, hl, zero_vecMul]
  rw [X.hD, submatrix_vecMul_equiv] at h1
  funext x
  have := congrFun h1 (X.e x)
  simpa using this

theorem mulVec_zOf {z} (hz : M *ᵥ z = 0) : X.M' *ᵥ X.zOf z = 0 := by
  have h := X.blocks_mulVec hz
  rw [fromBlocks_mulVec] at h
  funext j
  have := congrFun h (Sum.inr j)
  simp only [Function.comp_def, Sum.elim_inr, zero_mulVec, zero_add, Pi.zero_apply] at this
  exact this

theorem zOf_ne_zero {z} (hz : M *ᵥ z = 0) (hz0 : z ≠ 0) : X.zOf z ≠ 0 := by
  intro h0
  apply hz0
  have h := X.blocks_mulVec hz
  rw [fromBlocks_mulVec] at h
  have hl : ∀ a, (X.Q' *ᵥ z) (X.e (Sum.inl a)) = 0 := by
    intro a
    have := congrFun h (Sum.inl a)
    simpa using this
  have hw : X.Q' *ᵥ z = 0 := by
    funext i
    obtain ⟨x, rfl⟩ := X.e.surjective i
    cases x with
    | inl a => exact hl a
    | inr b => exact congrFun h0 b
  calc z = X.Q *ᵥ (X.Q' *ᵥ z) := by rw [mulVec_mulVec, X.hQQ', one_mulVec]
    _ = 0 := by rw [hw, mulVec_zero]

theorem vecMul_lamOf {l} (hl : l ᵥ* M = 0) : X.lamOf l ᵥ* X.M' = 0 := by
  have h := X.vecMul_blocks hl
  rw [vecMul_fromBlocks] at h
  funext j
  have := congrFun h (Sum.inr j)
  simp only [Function.comp_def, Sum.elim_inr, vecMul_zero, zero_add, Pi.zero_apply] at this
  exact this

theorem k_pos {z} (hz : M *ᵥ z = 0) (hz0 : z ≠ 0) : 0 < X.k := by
  apply Nat.pos_of_ne_zero
  intro hk
  apply X.zOf_ne_zero hz hz0
  funext j
  exact absurd j.2 (by omega)

/-- The base change does not change the determinant of the minimal part. -/
theorem det_PMQ : (X.P * M * X.Q).det = X.M'.det := by
  rw [X.hD, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, one_mul]

theorem isUnit_det_P : IsUnit X.P.det :=
  ⟨⟨X.P.det, X.P'.det, by rw [← det_mul, X.hPP', det_one],
    by rw [← det_mul, X.hP'P, det_one]⟩, rfl⟩

theorem isUnit_det_Q : IsUnit X.Q.det :=
  ⟨⟨X.Q.det, X.Q'.det, by rw [← det_mul, X.hQQ', det_one],
    by rw [← det_mul, X.hQ'Q, det_one]⟩, rfl⟩

theorem isUnit_det_P' : IsUnit X.P'.det :=
  ⟨⟨X.P'.det, X.P.det, by rw [← det_mul, X.hP'P, det_one],
    by rw [← det_mul, X.hPP', det_one]⟩, rfl⟩

theorem isUnit_det_Q' : IsUnit X.Q'.det :=
  ⟨⟨X.Q'.det, X.Q.det, by rw [← det_mul, X.hQ'Q, det_one],
    by rw [← det_mul, X.hQQ', det_one]⟩, rfl⟩

theorem det_mul_units : M.det * (X.P.det * X.Q.det) = X.M'.det := by
  rw [← X.det_PMQ, det_mul, det_mul]
  ring

/-- `det M` and `det M'` differ by a unit factor. -/
theorem det_M'_eq : X.M'.det = (X.P.det * X.Q.det) * M.det := by
  rw [← X.det_mul_units]; ring

theorem isUnit_det_iff : IsUnit M.det ↔ IsUnit X.M'.det := by
  rw [X.det_M'_eq, IsUnit.mul_iff]
  exact ⟨fun h => ⟨X.isUnit_det_P.mul X.isUnit_det_Q, h⟩, fun h => h.2⟩

omit [IsLocalRing R] in
/-- The adjugate of an identity block plus `M'`, on the `M'` block. -/
theorem adjugate_fromBlocks_one_inr {c k : ℕ} (A : Matrix (Fin k) (Fin k) R) (i j : Fin k) :
    adjugate (fromBlocks (1 : Matrix (Fin c) (Fin c) R) 0 0 A) (Sum.inr i) (Sum.inr j) =
      adjugate A i j := by
  rw [adjugate_apply, adjugate_apply]
  have hb : (fromBlocks (1 : Matrix (Fin c) (Fin c) R) 0 0 A).updateRow (Sum.inr j)
      (Pi.single (Sum.inr i) 1) = fromBlocks 1 0 0 (A.updateRow j (Pi.single i 1)) := by
    ext (a | a) (b | b) <;> simp [updateRow_apply, Pi.single_apply]
  rw [hb, det_fromBlocks_zero₂₁, det_one, one_mul]

/-- The unit relating the transported adjugate coordinates. -/
def adjUnit : R := X.P'.det * X.Q'.det

theorem isUnit_adjUnit : IsUnit X.adjUnit := X.isUnit_det_P'.mul X.isUnit_det_Q'

theorem Q'_adjugate_P' :
    X.Q' * adjugate M * X.P' = X.adjUnit • adjugate (X.P * M * X.Q) := by
  have hQ : X.Q'.det • adjugate X.Q = X.Q' := by
    have : adjugate X.Q = X.Q.det • X.Q' := by
      calc adjugate X.Q = adjugate X.Q * (X.Q * X.Q') := by rw [X.hQQ', Matrix.mul_one]
        _ = X.Q.det • X.Q' := by
          rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [this, smul_smul, ← det_mul, X.hQ'Q, det_one, one_smul]
  have hP : X.P'.det • adjugate X.P = X.P' := by
    have : adjugate X.P = X.P.det • X.P' := by
      calc adjugate X.P = adjugate X.P * (X.P * X.P') := by rw [X.hPP', Matrix.mul_one]
        _ = X.P.det • X.P' := by
          rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [this, smul_smul, ← det_mul, X.hP'P, det_one, one_smul]
  calc X.Q' * adjugate M * X.P'
      = (X.Q'.det • adjugate X.Q) * adjugate M * (X.P'.det • adjugate X.P) := by
        rw [hQ, hP]
    _ = (X.P'.det * X.Q'.det) • (adjugate X.Q * adjugate M * adjugate X.P) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
    _ = X.adjUnit • adjugate (X.P * M * X.Q) := by
        rw [adjugate_mul_distrib, adjugate_mul_distrib, Matrix.mul_assoc, adjUnit]

/-- Coordinate transport of an adjugate factorisation `z ⊗ l = u • adj M`. -/
theorem vecMulVec_zOf_lamOf {z l : Fin n → R} {u : R} (h : vecMulVec z l = u • adjugate M) :
    vecMulVec (X.zOf z) (X.lamOf l) = (u * X.adjUnit) • adjugate X.M' := by
  have h2 : vecMulVec (X.Q' *ᵥ z) (l ᵥ* X.P') = X.Q' * vecMulVec z l * X.P' := by
    rw [vecMulVec_eq Unit, vecMulVec_eq Unit, replicateCol_mulVec, replicateRow_vecMul,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h, Matrix.mul_smul, Matrix.smul_mul, X.Q'_adjugate_P', smul_smul, X.hD,
    adjugate_submatrix_equiv_self] at h2
  ext i j
  have := congrFun (congrFun h2 (X.e (Sum.inr i))) (X.e (Sum.inr j))
  simp only [vecMulVec_apply, Matrix.smul_apply, submatrix_apply, Equiv.symm_apply_apply,
    smul_eq_mul] at this
  rw [adjugate_fromBlocks_one_inr] at this
  simpa only [zOf, lamOf, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] using this

end MinimalReduction

end ZInQ.Manuscript.MsEq35

