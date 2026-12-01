import ZInQKernel.Contrib.OneProof.MsAppFLocal.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Congruence subgroups and cell decompositions of `GL₂(ℚ_p)`

Group-theoretic closure properties of the principal congruence test `princ`
and of the tests `atK1 p 0`, `atK1 p 1`; the Iwasawa decomposition
`GL₂(ℚ_p) = B · GL₂(ℤ_p)`; the Iwahori factorization of `K₁(p)`; and a finite
set of representatives of `GL₂(ℤ_p)` modulo the principal congruence subgroup
of level `p^n`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open Matrix ZInQ.Manuscript.RC.O12Local

variable {p : ℕ} [Fact p.Prime]

/-! ## Norm helpers -/

omit [Fact p.Prime] in
private theorem cells_q_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg p)

private theorem cells_q_lt_one : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private theorem cells_q_le_one : (p : ℝ)⁻¹ ≤ 1 := (cells_q_lt_one (p := p)).le

private theorem cells_add_le {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)

private theorem cells_sub_le {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact cells_add_le hx (by rwa [norm_neg])

private theorem cells_mul_le {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) :
    ‖x * y‖ ≤ r := by
  rw [norm_mul]
  nlinarith [norm_nonneg x, norm_nonneg y]

private theorem cells_mul_le' {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x * y‖ ≤ r := by
  rw [mul_comm]
  exact cells_mul_le hy hx

private theorem cells_one_entry (i j : Fin 2) :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

private theorem cells_natCast_le_one (a : ℕ) : ‖(a : ℚ_[p])‖ ≤ 1 := by
  have h := PadicInt.norm_le_one (a : ℤ_[p])
  rwa [PadicInt.norm_def, PadicInt.coe_natCast] at h

/-! ## Matrix helpers -/

private theorem cells_matmul_left {A C : Matrix (Fin 2) (Fin 2) ℚ_[p]} {r : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hC : ∀ i j, ‖C i j‖ ≤ r) (i j : Fin 2) :
    ‖(A * C) i j‖ ≤ r := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact cells_add_le (cells_mul_le (hA _ _) (hC _ _)) (cells_mul_le (hA _ _) (hC _ _))

private theorem cells_matmul_right {A C : Matrix (Fin 2) (Fin 2) ℚ_[p]} {r : ℝ}
    (hC : ∀ i j, ‖C i j‖ ≤ r) (hA : ∀ i j, ‖A i j‖ ≤ 1) (i j : Fin 2) :
    ‖(C * A) i j‖ ≤ r := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact cells_add_le (cells_mul_le' (hC _ _) (hA _ _)) (cells_mul_le' (hC _ _) (hA _ _))

private theorem cells_inv_eq (g : GL (Fin 2) ℚ_[p]) :
    ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det)⁻¹ •
        !![(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1, -(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1;
          -(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0, (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']

private theorem cells_inv_apply10 (g : GL (Fin 2) ℚ_[p]) :
    ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 =
      ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det)⁻¹ * -(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 := by
  rw [cells_inv_eq]
  simp

private theorem cells_inv_apply11 (g : GL (Fin 2) ℚ_[p]) :
    ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 =
      ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det)⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 := by
  rw [cells_inv_eq]
  simp

private theorem cells_det_inv_norm {g : GL (Fin 2) ℚ_[p]}
    (hg : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1) :
    ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1 := by
  have h : ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det *
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det = 1 := by
    rw [← det_mul, Units.inv_mul, det_one]
  have h' := congrArg norm h
  rwa [norm_mul, hg, mul_one, norm_one] at h'

private theorem cells_inv_int {g : GL (Fin 2) ℚ_[p]}
    (hg : ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1)
    (hd : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1) :
    ∀ i j, ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
  intro i j
  rw [cells_inv_eq]
  fin_cases i <;> fin_cases j <;> simp [norm_inv, hd, hg]

/-! ## The principal congruence test -/

theorem princ_one (n : ℕ) : princ p n 1 := by
  refine ⟨fun i j => ?_, by simp, fun i j => ?_⟩
  · rw [Units.val_one]
    exact cells_one_entry i j
  · rw [Units.val_one, sub_self, norm_zero]
    positivity

theorem princ_mul {n : ℕ} {g h : GL (Fin 2) ℚ_[p]} (hg : princ p n g) (hh : princ p n h) :
    princ p n (g * h) := by
  obtain ⟨g1, g2, g3⟩ := hg
  obtain ⟨h1, h2, h3⟩ := hh
  refine ⟨fun i j => ?_, ?_, fun i j => ?_⟩
  · rw [Units.val_mul]
    exact cells_matmul_left g1 h1 i j
  · rw [Units.val_mul, det_mul, norm_mul, g2, h2, one_mul]
  · have e : (((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) =
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * ((h : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) +
          ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) := by
      rw [Units.val_mul, mul_sub, mul_one]
      abel
    change ‖((((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1)) i j‖ ≤ _
    rw [e, Matrix.add_apply]
    exact cells_add_le (cells_matmul_left g1 h3 i j) (g3 i j)

theorem princ_inv {n : ℕ} {g : GL (Fin 2) ℚ_[p]} (hg : princ p n g) : princ p n g⁻¹ := by
  obtain ⟨g1, g2, g3⟩ := hg
  have i1 := cells_inv_int g1 g2
  refine ⟨i1, cells_det_inv_norm g2, fun i j => ?_⟩
  have e : ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1 =
      -(((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) *
        ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
  change ‖(((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ _
  rw [e, Matrix.neg_apply, norm_neg]
  exact cells_matmul_left i1 g3 i j

theorem princ_mono {m n : ℕ} (hmn : m ≤ n) {g : GL (Fin 2) ℚ_[p]} (hg : princ p n g) :
    princ p m g := by
  obtain ⟨g1, g2, g3⟩ := hg
  exact ⟨g1, g2, fun i j =>
    (g3 i j).trans (pow_le_pow_of_le_one cells_q_nonneg cells_q_le_one hmn)⟩

theorem princ_zero_iff (g : GL (Fin 2) ℚ_[p]) : princ p 0 g ↔ atK1 p 0 g := by
  constructor
  · rintro ⟨g1, g2, -⟩
    exact ⟨g1, g2, Or.inl rfl⟩
  · rintro ⟨g1, g2, -⟩
    refine ⟨g1, g2, fun i j => ?_⟩
    rw [pow_zero]
    exact cells_sub_le (g1 i j) (cells_one_entry i j)

theorem princ_conj {n : ℕ} {k h : GL (Fin 2) ℚ_[p]} (hk : atK1 p 0 k) (hh : princ p n h) :
    princ p n (k * h * k⁻¹) := by
  obtain ⟨k1, k2, -⟩ := hk
  obtain ⟨h1, h2, h3⟩ := hh
  have ki := cells_inv_int k1 k2
  refine ⟨fun i j => ?_, ?_, fun i j => ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact cells_matmul_right (cells_matmul_left k1 h1) ki i j
  · rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, k2, h2,
      cells_det_inv_norm k2]
    norm_num
  · have e : ((k * h * k⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1 =
        (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) * ((h : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) *
          ((k⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    change ‖(((k * h * k⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ _
    rw [e]
    exact cells_matmul_right (cells_matmul_left k1 h3) ki i j

theorem atK1_of_princ {n : ℕ} (hn : 1 ≤ n) {h : GL (Fin 2) ℚ_[p]} (hh : princ p n h) :
    atK1 p 1 h := by
  obtain ⟨h1, h2, h3⟩ := hh
  have hq : ((p : ℝ)⁻¹) ^ n ≤ ((p : ℝ)⁻¹) ^ 1 :=
    pow_le_pow_of_le_one cells_q_nonneg cells_q_le_one hn
  refine ⟨h1, h2, Or.inr ⟨?_, ?_⟩⟩
  · have e := h3 1 0
    rw [Matrix.one_apply_ne (by decide), sub_zero] at e
    exact e.trans hq
  · have e := h3 1 1
    rw [Matrix.one_apply_eq] at e
    exact e.trans hq

/-! ## The tests `atK1 p 0` and `atK1 p 1` are closed under products and inverses -/

theorem atK1_zero_mul {g h : GL (Fin 2) ℚ_[p]} (hg : atK1 p 0 g) (hh : atK1 p 0 h) :
    atK1 p 0 (g * h) :=
  (princ_zero_iff _).1 (princ_mul ((princ_zero_iff _).2 hg) ((princ_zero_iff _).2 hh))

theorem atK1_zero_inv {g : GL (Fin 2) ℚ_[p]} (hg : atK1 p 0 g) : atK1 p 0 g⁻¹ :=
  (princ_zero_iff _).1 (princ_inv ((princ_zero_iff _).2 hg))

theorem atK1_one_mul {g h : GL (Fin 2) ℚ_[p]} (hg : atK1 p 1 g) (hh : atK1 p 1 h) :
    atK1 p 1 (g * h) := by
  obtain ⟨g1, g2, g3 | ⟨g4, g5⟩⟩ := hg
  · exact absurd g3 one_ne_zero
  obtain ⟨h1, h2, h3 | ⟨h4, h5⟩⟩ := hh
  · exact absurd h3 one_ne_zero
  refine ⟨fun i j => ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · rw [Units.val_mul]
    exact cells_matmul_left g1 h1 i j
  · rw [Units.val_mul, det_mul, norm_mul, g2, h2, one_mul]
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact cells_add_le (cells_mul_le' g4 (h1 0 0)) (cells_mul_le (g1 1 1) h4)
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      show ∀ a b c d : ℚ_[p], a * b + c * d - 1 = a * b + ((c - 1) * d + (d - 1)) from
        fun a b c d => by ring]
    exact cells_add_le (cells_mul_le' g4 (h1 0 1))
      (cells_add_le (cells_mul_le' g5 (h1 1 1)) h5)

theorem atK1_one_inv {g : GL (Fin 2) ℚ_[p]} (hg : atK1 p 1 g) : atK1 p 1 g⁻¹ := by
  obtain ⟨g1, g2, g3 | ⟨g4, g5⟩⟩ := hg
  · exact absurd g3 one_ne_zero
  have hd0 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det ≠ 0 := det_ne_zero_GL p g
  refine ⟨cells_inv_int g1 g2, cells_det_inv_norm g2, Or.inr ⟨?_, ?_⟩⟩
  · rw [cells_inv_apply10, norm_mul, norm_inv, g2, inv_one, one_mul, norm_neg]
    exact g4
  · rw [cells_inv_apply11]
    set M : Matrix (Fin 2) (Fin 2) ℚ_[p] := (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hM
    have e : M.det⁻¹ * M 0 0 - 1 = M.det⁻¹ * (M 0 0 * (1 - M 1 1) + M 0 1 * M 1 0) := by
      have hd1 : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by rwa [← det_fin_two]
      rw [det_fin_two]
      field_simp
      ring
    rw [e, norm_mul, norm_inv, g2, inv_one, one_mul]
    refine cells_add_le (cells_mul_le (g1 0 0) ?_) (cells_mul_le (g1 0 1) g4)
    rw [← norm_neg, neg_sub]
    exact g5

/-! ## Cell factorizations -/

private theorem cells_factor_lower (g : GL (Fin 2) ℚ_[p])
    (hn : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0) :
    g = upper (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det /
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) (div_ne_zero (det_ne_zero_GL p g) hn))
      (Units.mk0 _ hn) ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1) *
      lowerU p ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 / (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerU, upper, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  all_goals field_simp
  all_goals ring

private def cells_weylT (t : ℚ_[p]) : GL (Fin 2) ℚ_[p] :=
  GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, t] (by simp [det_fin_two])

private theorem cells_factor_weyl (g : GL (Fin 2) ℚ_[p])
    (hn : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0) :
    g = upper (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det /
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0) (div_ne_zero (det_ne_zero_GL p g) hn))
      (Units.mk0 _ hn) ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0) *
      cells_weylT ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 /
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0) := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cells_weylT, upper, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  all_goals field_simp
  all_goals ring

/-- Iwasawa decomposition `GL₂(ℚ_p) = B · GL₂(ℤ_p)`. -/
theorem iwasawa (g : GL (Fin 2) ℚ_[p]) : ∃ (a d : ℚ_[p]ˣ) (x : ℚ_[p]) (k : GL (Fin 2) ℚ_[p]),
    atK1 p 0 k ∧ g = upper a d x * k := by
  have hdet := det_ne_zero_GL p g
  by_cases hcd : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖
  · have hn : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 := by
      intro e
      have hc : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 = 0 :=
        norm_le_zero_iff.mp (by simpa [e] using hcd)
      apply hdet
      rw [det_fin_two, hc, e]
      ring
    refine ⟨_, _, _, _, ?_, cells_factor_lower g hn⟩
    have hy : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 / (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖
        ≤ 1 := by
      rwa [norm_div, div_le_one (norm_pos_iff.mpr hn)]
    refine ⟨fun i j => ?_, ?_, Or.inl rfl⟩
    · fin_cases i <;> fin_cases j <;> simp [lowerU]
      simpa using hy
    · simp [lowerU, det_fin_two]
  · have hcd' := lt_of_not_ge hcd
    have hn : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0 := by
      intro e
      rw [e, norm_zero] at hcd'
      exact (not_lt_of_ge (norm_nonneg _)) hcd'
    refine ⟨_, _, _, _, ?_, cells_factor_weyl g hn⟩
    have ht : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 / (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖
        ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hn)]
      exact hcd'.le
    refine ⟨fun i j => ?_, ?_, Or.inl rfl⟩
    · fin_cases i <;> fin_cases j <;> simp [cells_weylT]
      simpa using ht
    · simp [cells_weylT, det_fin_two]

/-- Iwahori factorization of `K₁(p)`. -/
theorem k1_factor {k : GL (Fin 2) ℚ_[p]} (hk : atK1 p 1 k) :
    ∃ (a d : ℚ_[p]ˣ) (x y : ℚ_[p]), ‖(a : ℚ_[p])‖ = 1 ∧ unitAtLevel p 1 d ∧ ‖x‖ ≤ 1 ∧
      ‖y‖ ≤ (p : ℝ)⁻¹ ∧ k = upper a d x * lowerU p y := by
  obtain ⟨k1, k2, k3 | ⟨k4, k5⟩⟩ := hk
  · exact absurd k3 one_ne_zero
  have hq := cells_q_lt_one (p := p)
  rw [pow_one] at k4 k5
  have hd1 : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ = 1 := by
    have h := Padic.add_eq_max_of_ne (q := (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1)
      (r := 1) (by rw [norm_one]; exact (k5.trans_lt hq).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (k5.trans hq.le)] at h
  have hn : (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 := by
    intro e
    rw [e, norm_zero] at hd1
    exact zero_ne_one hd1
  refine ⟨_, _, _, _, ?_, ⟨by simpa using hd1, Or.inr (by simpa using k5)⟩, k1 0 1, ?_,
    cells_factor_lower k hn⟩
  · simp [norm_div, k2, hd1]
  · rw [norm_div, hd1, div_one]
    exact k4

/-! ## Finitely many representatives modulo the principal congruence subgroup -/

private theorem cells_appr (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) (m : ℕ) :
    ∃ a : ℕ, a < p ^ m ∧ ‖x - (a : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  let z : ℤ_[p] := ⟨x, hx⟩
  refine ⟨z.appr m, z.appr_lt m, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (z.appr_spec m)
  rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  exact h

private def cells_mat (m : ℕ) (f : Fin 2 → Fin 2 → Fin (p ^ m)) :
    Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  Matrix.of fun i j => (((f i j : ℕ)) : ℚ_[p])

private theorem cells_mat_int (m : ℕ) (f : Fin 2 → Fin 2 → Fin (p ^ m)) (i j : Fin 2) :
    ‖cells_mat m f i j‖ ≤ 1 :=
  cells_natCast_le_one _

open Classical in
private def cells_rep (m : ℕ) (f : Fin 2 → Fin 2 → Fin (p ^ m)) : GL (Fin 2) ℚ_[p] :=
  if h : ‖(cells_mat m f).det‖ = 1 then
    GeneralLinearGroup.mkOfDetNeZero (cells_mat m f) (by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h)
  else 1

private theorem cells_rep_atK1 (m : ℕ) (f : Fin 2 → Fin 2 → Fin (p ^ m)) :
    atK1 p 0 (cells_rep m f) := by
  unfold cells_rep
  split_ifs with h
  · refine ⟨fun i j => ?_, ?_, Or.inl rfl⟩
    · rw [GeneralLinearGroup.val_mkOfDetNeZero]
      exact cells_mat_int m f i j
    · rw [GeneralLinearGroup.val_mkOfDetNeZero]
      exact h
  · exact (princ_zero_iff _).1 (princ_one 0)

private theorem cells_rep_val (m : ℕ) (f : Fin 2 → Fin 2 → Fin (p ^ m))
    (h : ‖(cells_mat m f).det‖ = 1) :
    ((cells_rep m f : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = cells_mat m f := by
  simp [cells_rep, h]

private theorem cells_finite_reps_pos {m : ℕ} (hm : 1 ≤ m) :
    ∃ R : Finset (GL (Fin 2) ℚ_[p]), (∀ r ∈ R, atK1 p 0 r) ∧
      ∀ k, atK1 p 0 k → ∃ r ∈ R, ∃ h, princ p m h ∧ k = r * h := by
  classical
  refine ⟨Finset.univ.image (cells_rep m), ?_, ?_⟩
  · intro r hr
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hr
    exact cells_rep_atK1 m f
  · intro k hk
    obtain ⟨k1, k2, -⟩ := hk
    set M : Matrix (Fin 2) (Fin 2) ℚ_[p] := (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hM
    have hA : ∀ i j, ∃ a : Fin (p ^ m), ‖M i j - ((a : ℕ) : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ m := by
      intro i j
      obtain ⟨a, ha, h⟩ := cells_appr _ (k1 i j) m
      exact ⟨⟨a, ha⟩, h⟩
    choose f hf using hA
    set A : Matrix (Fin 2) (Fin 2) ℚ_[p] := cells_mat m f with hAdef
    have hf' : ∀ i j, ‖M i j - A i j‖ ≤ ((p : ℝ)⁻¹) ^ m := fun i j => hf i j
    have hAint : ∀ i j, ‖A i j‖ ≤ 1 := cells_mat_int m f
    have hdd : ‖A.det - M.det‖ ≤ ((p : ℝ)⁻¹) ^ m := by
      rw [det_fin_two, det_fin_two]
      have e : A 0 0 * A 1 1 - A 0 1 * A 1 0 - (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
          -((M 0 0 - A 0 0) * A 1 1 + M 0 0 * (M 1 1 - A 1 1) -
            ((M 0 1 - A 0 1) * A 1 0 + M 0 1 * (M 1 0 - A 1 0))) := by ring
      rw [e, norm_neg]
      exact cells_sub_le
        (cells_add_le (cells_mul_le' (hf' 0 0) (hAint 1 1)) (cells_mul_le (k1 0 0) (hf' 1 1)))
        (cells_add_le (cells_mul_le' (hf' 0 1) (hAint 1 0)) (cells_mul_le (k1 0 1) (hf' 1 0)))
    have hqm : ((p : ℝ)⁻¹) ^ m < 1 := pow_lt_one₀ cells_q_nonneg cells_q_lt_one (by omega)
    have hAd : ‖A.det‖ = 1 := by
      have h := Padic.add_eq_max_of_ne (q := M.det) (r := A.det - M.det)
        (by rw [k2]; exact (hdd.trans_lt hqm).ne')
      rwa [add_sub_cancel, k2, max_eq_left (hdd.trans hqm.le)] at h
    have hr : ((cells_rep m f : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = A :=
      cells_rep_val m f hAd
    have r1 : ∀ i j, ‖((cells_rep m f : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖
        ≤ 1 := by
      rw [hr]
      exact hAint
    have r2 : ‖((cells_rep m f : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1 := by
      rw [hr]
      exact hAd
    have ri := cells_inv_int r1 r2
    refine ⟨cells_rep m f, Finset.mem_image_of_mem _ (Finset.mem_univ f),
      (cells_rep m f)⁻¹ * k, ⟨fun i j => ?_, ?_, fun i j => ?_⟩,
      (mul_inv_cancel_left _ _).symm⟩
    · rw [Units.val_mul]
      exact cells_matmul_left ri k1 i j
    · rw [Units.val_mul, det_mul, norm_mul, cells_det_inv_norm r2, ← hM, k2, one_mul]
    · have e : (((cells_rep m f)⁻¹ * k : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1 =
          (((cells_rep m f)⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) * (M - A) := by
        rw [Units.val_mul, ← hr, mul_sub, Units.inv_mul]
      change ‖((((cells_rep m f)⁻¹ * k : GL (Fin 2) ℚ_[p]) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ _
      rw [e]
      exact cells_matmul_left ri hf' i j

/-- Finitely many representatives of `GL₂(ℤ_p) / K(p^n)`. -/
theorem finite_reps (n : ℕ) : ∃ R : Finset (GL (Fin 2) ℚ_[p]), (∀ r ∈ R, atK1 p 0 r) ∧
    ∀ k, atK1 p 0 k → ∃ r ∈ R, ∃ h, princ p n h ∧ k = r * h := by
  obtain ⟨R, hR1, hR2⟩ := cells_finite_reps_pos (p := p) (m := n + 1) (by omega)
  refine ⟨R, hR1, fun k hk => ?_⟩
  obtain ⟨r, hr, h, hh, e⟩ := hR2 k hk
  exact ⟨r, hr, h, princ_mono (Nat.le_succ n) hh, e⟩

end ZInQ.Manuscript.RC.MsAppFLocal
