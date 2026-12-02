import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Contract

/-!
# Q2′, part 7: the homology of a matrix cone from the map on homology

Lemma 8.8 (M: tex 5315–5353). The stage cones of the comparison are cones of matrix chain maps
`F : P → Q` of four-term complexes. Their homology is killed by `μ²` as soon as the map induced
on homology is injective and surjective up to `μ` in every degree.

* `HomologyBound` (definition, the input): `H(F)` has kernel and cokernel killed by `μ`, in matrix
  form (a cycle of `P` whose image is a boundary of `Q` becomes a boundary after multiplication
  by `μ`; `μ` times a cycle of `Q` is the image of a cycle of `P` up to a boundary).
* `coneD0_mulVec`–`coneD3_mulVec` (PROVED): the cone differentials on block vectors.
* **`cone_H0`–`cone_H4`** (PROVED): the homology of the cone (`coneD0`–`coneD3`, part 2) is
  killed by `μ²` in every degree.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open Matrix

variable {R : Type*} [CommRing R]

section Cone

variable {α0 α1 α2 α3 β0 β1 β2 β3 : Type*} [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3]
  [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]

/-- **The map on homology is injective and surjective up to `μ`** (matrix form). Definition. -/
structure HomologyBound (A0 : Matrix α1 α0 R) (A1 : Matrix α2 α1 R) (A2 : Matrix α3 α2 R)
    (T0 : Matrix β1 β0 R) (T1 : Matrix β2 β1 R) (T2 : Matrix β3 β2 R) (F0 : Matrix β0 α0 R)
    (F1 : Matrix β1 α1 R) (F2 : Matrix β2 α2 R) (F3 : Matrix β3 α3 R) (μ : R) : Prop where
  inj0 : ∀ p : α0 → R, A0 *ᵥ p = 0 → F0 *ᵥ p = 0 → μ • p = 0
  inj1 : ∀ p : α1 → R, A1 *ᵥ p = 0 → ∀ q : β0 → R, F1 *ᵥ p = T0 *ᵥ q →
    ∃ p' : α0 → R, A0 *ᵥ p' = μ • p
  inj2 : ∀ p : α2 → R, A2 *ᵥ p = 0 → ∀ q : β1 → R, F2 *ᵥ p = T1 *ᵥ q →
    ∃ p' : α1 → R, A1 *ᵥ p' = μ • p
  inj3 : ∀ (p : α3 → R) (q : β2 → R), F3 *ᵥ p = T2 *ᵥ q → ∃ p' : α2 → R, A2 *ᵥ p' = μ • p
  surj0 : ∀ q : β0 → R, T0 *ᵥ q = 0 → ∃ p : α0 → R, A0 *ᵥ p = 0 ∧ F0 *ᵥ p = μ • q
  surj1 : ∀ q : β1 → R, T1 *ᵥ q = 0 →
    ∃ (p : α1 → R) (q' : β0 → R), A1 *ᵥ p = 0 ∧ F1 *ᵥ p + T0 *ᵥ q' = μ • q
  surj2 : ∀ q : β2 → R, T2 *ᵥ q = 0 →
    ∃ (p : α2 → R) (q' : β1 → R), A2 *ᵥ p = 0 ∧ F2 *ᵥ p + T1 *ᵥ q' = μ • q
  surj3 : ∀ q : β3 → R, ∃ (p : α3 → R) (q' : β2 → R), F3 *ᵥ p + T2 *ᵥ q' = μ • q

omit [Fintype α1] [Fintype α2] [Fintype α3] [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3] in
/-- The cone differential in degree `−1`. PROVED. -/
theorem coneD0_mulVec (A0 : Matrix α1 α0 R) (F0 : Matrix β0 α0 R) (x : α0 → R) :
    coneD0 A0 F0 *ᵥ x = Sum.elim (-(A0 *ᵥ x)) (F0 *ᵥ x) := by
  rw [coneD0, fromRows_mulVec, Matrix.neg_mulVec]

omit [Fintype α0] [Fintype α2] [Fintype α3] [Fintype β1] [Fintype β2] [Fintype β3] in
/-- The cone differential in degree `0`. PROVED. -/
theorem coneD1_mulVec (A1 : Matrix α2 α1 R) (F1 : Matrix β1 α1 R) (T0 : Matrix β1 β0 R)
    (x : α1 ⊕ β0 → R) :
    coneD1 A1 F1 T0 *ᵥ x =
      Sum.elim (-(A1 *ᵥ (x ∘ Sum.inl))) (F1 *ᵥ (x ∘ Sum.inl) + T0 *ᵥ (x ∘ Sum.inr)) := by
  rw [coneD1, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec]

omit [Fintype α0] [Fintype α1] [Fintype α3] [Fintype β0] [Fintype β2] [Fintype β3] in
/-- The cone differential in degree `1`. PROVED. -/
theorem coneD2_mulVec (A2 : Matrix α3 α2 R) (F2 : Matrix β2 α2 R) (T1 : Matrix β2 β1 R)
    (x : α2 ⊕ β1 → R) :
    coneD2 A2 F2 T1 *ᵥ x =
      Sum.elim (-(A2 *ᵥ (x ∘ Sum.inl))) (F2 *ᵥ (x ∘ Sum.inl) + T1 *ᵥ (x ∘ Sum.inr)) := by
  rw [coneD2, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec]

omit [Fintype α0] [Fintype α1] [Fintype α2] [Fintype β0] [Fintype β1] [Fintype β3] in
/-- The cone differential in degree `2`. PROVED. -/
theorem coneD3_mulVec (F3 : Matrix β3 α3 R) (T2 : Matrix β3 β2 R) (x : α3 ⊕ β2 → R) :
    coneD3 F3 T2 *ᵥ x = F3 *ᵥ (x ∘ Sum.inl) + T2 *ᵥ (x ∘ Sum.inr) := by
  rw [coneD3, fromCols_mulVec]

omit [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3] [Fintype β0] [Fintype β1] [Fintype β2]
  [Fintype β3] in
/-- A block vector vanishes if and only if both blocks do. PROVED. -/
theorem sum_elim_eq_zero {ι κ : Type*} (a : ι → R) (b : κ → R) :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun j => congrFun h (Sum.inr j)⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    rcases i with i | i <;> rfl

omit [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3] [Fintype β0] [Fintype β1] [Fintype β2]
  [Fintype β3] in
/-- A vector on a sum is the block vector of its restrictions. PROVED. -/
theorem smul_eq_sum_elim {ι κ : Type*} (c : R) (x : ι ⊕ κ → R) :
    c • x = Sum.elim (c • (x ∘ Sum.inl)) (c • (x ∘ Sum.inr)) := by
  funext i
  rcases i with i | i <;> rfl

variable {A0 : Matrix α1 α0 R} {A1 : Matrix α2 α1 R} {A2 : Matrix α3 α2 R}
  {T0 : Matrix β1 β0 R} {T1 : Matrix β2 β1 R} {T2 : Matrix β3 β2 R} {F0 : Matrix β0 α0 R}
  {F1 : Matrix β1 α1 R} {F2 : Matrix β2 α2 R} {F3 : Matrix β3 α3 R} {μ : R}

omit [Fintype β3] in
/-- **The cone homology in degree `−1` is killed by `μ²`.** PROVED. -/
theorem cone_H0 (hB : HomologyBound A0 A1 A2 T0 T1 T2 F0 F1 F2 F3 μ) (x : α0 → R)
    (hx : coneD0 A0 F0 *ᵥ x = 0) : (μ * μ) • x = 0 := by
  rw [coneD0_mulVec, sum_elim_eq_zero, neg_eq_zero] at hx
  rw [mul_smul, hB.inj0 x hx.1 hx.2, smul_zero]

omit [Fintype β3] in
/-- **The cone homology in degree `0` is killed by `μ²`.** PROVED. -/
theorem cone_H1 (hB : HomologyBound A0 A1 A2 T0 T1 T2 F0 F1 F2 F3 μ)
    (hc : F1 * A0 = T0 * F0) (x : α1 ⊕ β0 → R) (hx : coneD1 A1 F1 T0 *ᵥ x = 0) :
    ∃ y : α0 → R, coneD0 A0 F0 *ᵥ y = (μ * μ) • x := by
  rw [coneD1_mulVec, sum_elim_eq_zero, neg_eq_zero] at hx
  set p := x ∘ Sum.inl
  set q := x ∘ Sum.inr
  obtain ⟨hp, hpq⟩ := hx
  obtain ⟨p', hp'⟩ := hB.inj1 p hp (-q) (by
    rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero, hpq])
  have hq1 : T0 *ᵥ (μ • q + F0 *ᵥ p') = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec,
      hp', Matrix.mulVec_smul, ← smul_add, add_comm, hpq, smul_zero]
  obtain ⟨p'', hp''0, hp''⟩ := hB.surj0 _ hq1
  refine ⟨p'' - μ • p', ?_⟩
  rw [coneD0_mulVec, smul_eq_sum_elim, Matrix.mulVec_sub, Matrix.mulVec_sub, hp''0,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hp', hp'', mul_smul, mul_smul]
  congr 1
  · rw [zero_sub, neg_neg]
  · rw [smul_add, add_sub_cancel_right]

omit [Fintype β3] in
/-- **The cone homology in degree `1` is killed by `μ²`.** PROVED. -/
theorem cone_H2 (hB : HomologyBound A0 A1 A2 T0 T1 T2 F0 F1 F2 F3 μ)
    (hc : F2 * A1 = T1 * F1) (x : α2 ⊕ β1 → R) (hx : coneD2 A2 F2 T1 *ᵥ x = 0) :
    ∃ y : α1 ⊕ β0 → R, coneD1 A1 F1 T0 *ᵥ y = (μ * μ) • x := by
  rw [coneD2_mulVec, sum_elim_eq_zero, neg_eq_zero] at hx
  set p := x ∘ Sum.inl
  set q := x ∘ Sum.inr
  obtain ⟨hp, hpq⟩ := hx
  obtain ⟨p', hp'⟩ := hB.inj2 p hp (-q) (by
    rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero, hpq])
  have hq1 : T1 *ᵥ (μ • q + F1 *ᵥ p') = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec,
      hp', Matrix.mulVec_smul, ← smul_add, add_comm, hpq, smul_zero]
  obtain ⟨p'', q', hp''0, hp''⟩ := hB.surj1 _ hq1
  refine ⟨Sum.elim (p'' - μ • p') q', ?_⟩
  rw [coneD1_mulVec, smul_eq_sum_elim, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_sub,
    Matrix.mulVec_sub, hp''0, Matrix.mulVec_smul, Matrix.mulVec_smul, hp', mul_smul, mul_smul]
  congr 1
  · rw [zero_sub, neg_neg]
  · rw [sub_add_eq_add_sub, hp'', smul_add, add_sub_cancel_right]

omit [Fintype β3] in
/-- **The cone homology in degree `2` is killed by `μ²`.** PROVED. -/
theorem cone_H3 (hB : HomologyBound A0 A1 A2 T0 T1 T2 F0 F1 F2 F3 μ)
    (hc : F3 * A2 = T2 * F2) (x : α3 ⊕ β2 → R) (hx : coneD3 F3 T2 *ᵥ x = 0) :
    ∃ y : α2 ⊕ β1 → R, coneD2 A2 F2 T1 *ᵥ y = (μ * μ) • x := by
  rw [coneD3_mulVec] at hx
  set p := x ∘ Sum.inl
  set q := x ∘ Sum.inr
  obtain ⟨p', hp'⟩ := hB.inj3 p (-q) (by
    rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero, hx])
  have hq1 : T2 *ᵥ (μ • q + F2 *ᵥ p') = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec,
      hp', Matrix.mulVec_smul, ← smul_add, add_comm, hx, smul_zero]
  obtain ⟨p'', q', hp''0, hp''⟩ := hB.surj2 _ hq1
  refine ⟨Sum.elim (p'' - μ • p') q', ?_⟩
  rw [coneD2_mulVec, smul_eq_sum_elim, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_sub,
    Matrix.mulVec_sub, hp''0, Matrix.mulVec_smul, Matrix.mulVec_smul, hp', mul_smul, mul_smul]
  congr 1
  · rw [zero_sub, neg_neg]
  · rw [sub_add_eq_add_sub, hp'', smul_add, add_sub_cancel_right]

omit [Fintype β3] in
/-- **The cone homology in degree `3` is killed by `μ²`.** PROVED. -/
theorem cone_H4 (hB : HomologyBound A0 A1 A2 T0 T1 T2 F0 F1 F2 F3 μ) (x : β3 → R) :
    ∃ y : α3 ⊕ β2 → R, coneD3 F3 T2 *ᵥ y = (μ * μ) • x := by
  obtain ⟨p, q', h⟩ := hB.surj3 x
  refine ⟨Sum.elim (μ • p) (μ • q'), ?_⟩
  rw [coneD3_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_smul, Matrix.mulVec_smul,
    ← smul_add, h, mul_smul]

end Cone

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
