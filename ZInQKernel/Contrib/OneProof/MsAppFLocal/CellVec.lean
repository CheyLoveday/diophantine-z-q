import ZInQKernel.Contrib.OneProof.MsAppFLocal.Basic

/-!
# The cell vectors

Basic properties of the cell vectors `cellVec`: covariance under the upper Borel,
the value at the identity and along the lower unipotents, support, invariance
under the principal congruence subgroup of the same level and (at level one)
under `K₁(p)`, the dilation relation with the level-one vector, and the two
Bruhat-type factorizations of an element according to its lower row.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open Matrix ZInQ.Manuscript.RC.O12Local

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] {ν₁ ν₂ : LocalCharacter p E}

/-! ## Auxiliary facts -/

private theorem cellv_mul10 (g h : GL (Fin 2) ℚ_[p]) :
    ((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 * (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 +
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 * (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem cellv_mul11 (g h : GL (Fin 2) ℚ_[p]) :
    ((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 * (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 +
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 * (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem cellv_det_mul (g h : GL (Fin 2) ℚ_[p]) :
    ((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det * (h : Matrix (Fin 2) (Fin 2) ℚ_[p]).det := by
  rw [Units.val_mul, Matrix.det_mul]

private theorem cellv_q_pos : 0 < ((p : ℝ)⁻¹) :=
  inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

private theorem cellv_q_lt_one : ((p : ℝ)⁻¹) < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private theorem cellv_r_le {n : ℕ} (hn : 1 ≤ n) : ((p : ℝ)⁻¹) ^ n ≤ (p : ℝ)⁻¹ :=
  pow_le_of_le_one cellv_q_pos.le cellv_q_lt_one.le (by omega)

private theorem cellv_norm_one {x : ℚ_[p]} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h : x = (x - 1) + 1 := by ring
  rw [h, Padic.add_eq_max_of_ne (by rw [norm_one]; exact hx.ne), norm_one]
  exact max_eq_right hx.le

/-- The value of a cell vector on its cell, read through any units with the right values. -/
private theorem cellv_val {n : ℕ} {g : GL (Fin 2) ℚ_[p]} (h : InCell p n g) (u v : ℚ_[p]ˣ)
    (hu : (u : ℚ_[p]) =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det / (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1)
    (hv : (v : ℚ_[p]) = (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) :
    cellVec p E ν₁ ν₂ n g = (ν₁ u : E) * (ν₂ v : E) := by
  have e1 : Units.mk0 _ (div_ne_zero (det_ne_zero_GL p g) h.1) = u := Units.ext (by simp [hu])
  have e2 : Units.mk0 _ h.1 = v := Units.ext (by simp [hv])
  unfold cellVec
  rw [dite_eq_left_of_eq_true (eq_true h), e1, e2]

theorem cellVec_of_not_inCell {n : ℕ} {g : GL (Fin 2) ℚ_[p]} (h : ¬ InCell p n g) :
    cellVec p E ν₁ ν₂ n g = 0 := by
  unfold cellVec
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- The common invariance computation: right translation by an element whose entries
satisfy the displayed estimates fixes a cell vector of level `n ≥ 1`. -/
private theorem cellv_right {n : ℕ} (hn : 1 ≤ n) (hν₁ : charTrivialAt p ν₁ 0)
    (hν₂ : charTrivialAt p ν₂ 1) (g h : GL (Fin 2) ℚ_[p])
    (h00 : ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0‖ = 1)
    (h01 : ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1‖ ≤ 1)
    (h10 : ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ((p : ℝ)⁻¹) ^ n)
    (h11 : ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1‖ ≤ (p : ℝ)⁻¹)
    (hdet : ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1) :
    cellVec p E ν₁ ν₂ n (g * h) = cellVec p E ν₁ ν₂ n g := by
  have hq := cellv_q_pos (p := p)
  have hq1 := cellv_q_lt_one (p := p)
  have hr := cellv_r_le (p := p) hn
  have hr0 : 0 < ((p : ℝ)⁻¹) ^ n := pow_pos hq n
  have hc' := cellv_mul10 g h
  have hd' := cellv_mul11 g h
  have hD := cellv_det_mul g h
  have hH11 : ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ = 1 := cellv_norm_one (h11.trans_lt hq1)
  set r := ((p : ℝ)⁻¹) ^ n with hr_def
  set B : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
    ((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hB
  set A : Matrix (Fin 2) (Fin 2) ℚ_[p] := (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hA
  set H : Matrix (Fin 2) (Fin 2) ℚ_[p] := (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hH
  by_cases hg : InCell p n g
  · have hg1 : A 1 1 ≠ 0 := hg.1
    have hg2 : ‖A 1 0‖ ≤ r * ‖A 1 1‖ := hg.2
    have hdpos : 0 < ‖A 1 1‖ := norm_pos_iff.mpr hg1
    set w := H 1 1 + A 1 0 / A 1 1 * H 0 1 with hw
    have hcd' : ‖A 1 0 / A 1 1‖ ≤ r := by
      rw [norm_div, div_le_iff₀ hdpos]; exact hg2
    have hw1 : ‖w - 1‖ ≤ (p : ℝ)⁻¹ := by
      have e : w - 1 = (H 1 1 - 1) + A 1 0 / A 1 1 * H 0 1 := by rw [hw]; ring
      rw [e]
      refine (Padic.nonarchimedean _ _).trans (max_le h11 ?_)
      rw [norm_mul]
      calc ‖A 1 0 / A 1 1‖ * ‖H 0 1‖ ≤ r * 1 := mul_le_mul hcd' h01 (norm_nonneg _) hr0.le
        _ ≤ _ := by rw [mul_one]; exact hr
    have hwn : ‖w‖ = 1 := cellv_norm_one (hw1.trans_lt hq1)
    have hw0 : w ≠ 0 := by
      intro e; rw [e, norm_zero] at hwn; exact zero_ne_one hwn
    have hdw : B 1 1 = A 1 1 * w := by rw [hd', hw]; field_simp; ring
    have hB11 : B 1 1 ≠ 0 := by rw [hdw]; exact mul_ne_zero hg1 hw0
    have hBn : ‖B 1 1‖ = ‖A 1 1‖ := by rw [hdw, norm_mul, hwn, mul_one]
    have hgh : InCell p n (g * h) := by
      refine ⟨hB11, ?_⟩
      show ‖B 1 0‖ ≤ r * ‖B 1 1‖
      rw [hBn, hc']
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, h00, mul_one]; exact hg2
      · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h10 (norm_nonneg _)
    have hdetw : ‖H.det / w‖ = 1 := by rw [norm_div, hdet, hwn, div_one]
    let U : ℚ_[p]ˣ := Units.mk0 (H.det / w) (div_ne_zero (det_ne_zero_GL p h) hw0)
    let W : ℚ_[p]ˣ := Units.mk0 w hw0
    have hU : ν₁ U = 1 := hν₁ U ⟨hdetw, Or.inl rfl⟩
    have hW : ν₂ W = 1 := hν₂ W ⟨hwn, Or.inr (by rw [pow_one]; exact hw1)⟩
    let D0 : ℚ_[p]ˣ := Units.mk0 (A.det / A 1 1) (div_ne_zero (det_ne_zero_GL p g) hg1)
    let D1 : ℚ_[p]ˣ := Units.mk0 (A 1 1) hg1
    rw [cellv_val hgh (D0 * U) (D1 * W) ?_ ?_, cellv_val hg D0 D1 rfl rfl, map_mul, map_mul,
      hU, hW]
    · simp
    · show A.det / A 1 1 * (H.det / w) = B.det / B 1 1
      rw [hD, hdw]; field_simp
    · show A 1 1 * w = B 1 1
      rw [hdw]
  · have hc0 : 0 < ‖A 1 0‖ ∧ r * ‖A 1 1‖ < ‖A 1 0‖ := by
      by_cases hd : A 1 1 = 0
      · have hc : A 1 0 ≠ 0 := by
          intro hc
          exact det_ne_zero_GL p g (show A.det = 0 by rw [det_fin_two, hc, hd]; ring)
        have hpos := norm_pos_iff.mpr hc
        exact ⟨hpos, by rw [hd, norm_zero, mul_zero]; exact hpos⟩
      · have hlt : r * ‖A 1 1‖ < ‖A 1 0‖ := lt_of_not_ge (fun hle => hg ⟨hd, hle⟩)
        exact ⟨lt_of_le_of_lt (by positivity) hlt, hlt⟩
    obtain ⟨hcpos, hlt⟩ := hc0
    have hBc : ‖B 1 0‖ = ‖A 1 0‖ := by
      rw [hc']
      have h1 : ‖A 1 0 * H 0 0‖ = ‖A 1 0‖ := by rw [norm_mul, h00, mul_one]
      have h2 : ‖A 1 1 * H 1 0‖ < ‖A 1 0‖ := by
        rw [norm_mul]
        calc ‖A 1 1‖ * ‖H 1 0‖ ≤ ‖A 1 1‖ * r := mul_le_mul_of_nonneg_left h10 (norm_nonneg _)
          _ < _ := by rw [mul_comm]; exact hlt
      rw [Padic.add_eq_max_of_ne (by rw [h1]; exact h2.ne'), h1, max_eq_left h2.le]
    have hBd : r * ‖B 1 1‖ < ‖A 1 0‖ := by
      have hle : ‖B 1 1‖ ≤ max ‖A 1 0‖ ‖A 1 1‖ := by
        rw [hd']
        refine (Padic.nonarchimedean _ _).trans (max_le_max ?_ ?_)
        · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h01
        · rw [norm_mul, hH11, mul_one]
      calc r * ‖B 1 1‖ ≤ r * max ‖A 1 0‖ ‖A 1 1‖ := mul_le_mul_of_nonneg_left hle hr0.le
        _ < ‖A 1 0‖ := by
          rw [mul_max_of_nonneg _ _ hr0.le]
          exact max_lt (mul_lt_of_lt_one_left hcpos (hr.trans_lt hq1)) hlt
    have hgh : ¬ InCell p n (g * h) := by
      intro hin
      have h2 : ‖B 1 0‖ ≤ r * ‖B 1 1‖ := hin.2
      rw [hBc] at h2
      linarith
    rw [cellVec_of_not_inCell hg, cellVec_of_not_inCell hgh]

/-! ## The target statements -/

theorem cellVec_covariant (n : ℕ) : Covariant p E ν₁ ν₂ (cellVec p E ν₁ ν₂ n) := by
  intro a d x g
  have h10 : ((upper a d x * g : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 =
      (d : ℚ_[p]) * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 := by
    simp [upper, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((upper a d x * g : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 =
      (d : ℚ_[p]) * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 := by
    simp [upper, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : ((upper a d x * g : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det =
      (a : ℚ_[p]) * d * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det := by
    rw [Units.val_mul, Matrix.det_mul]
    simp [upper, det_fin_two]
  have hd : (d : ℚ_[p]) ≠ 0 := d.ne_zero
  have hdpos : 0 < ‖(d : ℚ_[p])‖ := norm_pos_iff.mpr hd
  have hiff : InCell p n (upper a d x * g) ↔ InCell p n g := by
    unfold InCell
    rw [h10, h11, norm_mul, norm_mul,
      show ((p : ℝ)⁻¹) ^ n * (‖(d : ℚ_[p])‖ * ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖) =
        ‖(d : ℚ_[p])‖ * (((p : ℝ)⁻¹) ^ n * ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖) by ring,
      mul_le_mul_iff_of_pos_left hdpos]
    exact and_congr_left' ⟨right_ne_zero_of_mul, mul_ne_zero hd⟩
  by_cases hg : InCell p n g
  · have hg' := hiff.mpr hg
    rw [cellv_val hg' (a * Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det /
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) (div_ne_zero (det_ne_zero_GL p g) hg.1))
        (d * Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) hg.1) ?_ ?_,
      cellv_val hg (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det /
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) (div_ne_zero (det_ne_zero_GL p g) hg.1))
        (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) hg.1) rfl rfl]
    · simp only [map_mul, Units.val_mul]
      ring
    · rw [hdet, h11]
      simp only [Units.val_mul, Units.val_mk0]
      field_simp
    · rw [h11]
      simp
  · rw [cellVec_of_not_inCell hg, cellVec_of_not_inCell (mt hiff.mp hg), mul_zero]

theorem cellVec_one (n : ℕ) : cellVec p E ν₁ ν₂ n 1 = 1 := by
  have h : InCell p n (1 : GL (Fin 2) ℚ_[p]) := ⟨by simp, by simp⟩
  rw [cellv_val h 1 1 (by simp) (by simp)]
  simp

theorem cellVec_lowerU {n : ℕ} {y : ℚ_[p]} (hy : ‖y‖ ≤ ((p : ℝ)⁻¹) ^ n) :
    cellVec p E ν₁ ν₂ n (lowerU p y) = 1 := by
  have h : InCell p n (lowerU p y) := ⟨by simp [lowerU], by simpa [lowerU] using hy⟩
  rw [cellv_val h 1 1 (by simp [lowerU, det_fin_two]) (by simp [lowerU])]
  simp

theorem not_inCell_lowerU_one {n : ℕ} (hn : 1 ≤ n) : ¬ InCell p n (lowerU p 1) := by
  rintro ⟨-, h⟩
  have hlt : ((p : ℝ)⁻¹) ^ n < 1 := pow_lt_one₀ cellv_q_pos.le cellv_q_lt_one (by omega)
  have h' : (1 : ℝ) ≤ ((p : ℝ)⁻¹) ^ n := by simpa [lowerU] using h
  linarith

/-- Invariance under the principal congruence subgroup of the same level. -/
theorem cellVec_princ (hν₁ : charTrivialAt p ν₁ 0) (hν₂ : charTrivialAt p ν₂ 1) {n : ℕ}
    (hn : 1 ≤ n) (g h : GL (Fin 2) ℚ_[p]) (hh : princ p n h) :
    cellVec p E ν₁ ν₂ n (g * h) = cellVec p E ν₁ ν₂ n g := by
  obtain ⟨hint, hdet, hcong⟩ := hh
  have hrq : ((p : ℝ)⁻¹) ^ n < 1 := (cellv_r_le hn).trans_lt cellv_q_lt_one
  have c00 : ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 - 1‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    simpa using hcong 0 0
  have c10 : ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    simpa using hcong 1 0
  have c11 : ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    simpa using hcong 1 1
  exact cellv_right hn hν₁ hν₂ g h (cellv_norm_one (c00.trans_lt hrq)) (hint 0 1) c10
    (c11.trans (cellv_r_le hn)) hdet

/-- At level one: invariance under `K₁(p)` (tex 9819–9836). -/
theorem cellVec_K1 (hν₁ : charTrivialAt p ν₁ 0) (hν₂ : charTrivialAt p ν₂ 1)
    (g k : GL (Fin 2) ℚ_[p]) (hk : atK1 p 1 k) :
    cellVec p E ν₁ ν₂ 1 (g * k) = cellVec p E ν₁ ν₂ 1 g := by
  obtain ⟨hint, hdet, hc⟩ := hk
  have hq1 := cellv_q_lt_one (p := p)
  obtain ⟨h10, h11⟩ : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ((p : ℝ)⁻¹) ^ 1 ∧
      ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1‖ ≤ ((p : ℝ)⁻¹) ^ 1 := by
    rcases hc with hc | hc
    · exact absurd hc one_ne_zero
    · exact hc
  rw [pow_one] at h10 h11
  have hK11 : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ = 1 := cellv_norm_one (h11.trans_lt hq1)
  have hK00 : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0‖ = 1 := by
    apply le_antisymm (hint 0 0)
    by_contra! hlt
    have hab : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 *
        (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ < 1 := by
      rw [norm_mul, hK11, mul_one]; exact hlt
    have hbc : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 *
        (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hint 0 1)).trans_lt (h10.trans_lt hq1)
    have hlt' : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ < 1 := by
      rw [det_fin_two, sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans_lt (by simpa using max_lt hab hbc)
    exact hlt'.ne hdet
  exact cellv_right le_rfl hν₁ hν₂ g k hK00 (hint 0 1) (by rw [pow_one]; exact h10) h11 hdet

/-- Dilating the newvector gives the cell vector of level `n`. -/
theorem cellVec_dilate (n : ℕ) (hn : 1 ≤ n) (g : GL (Fin 2) ℚ_[p]) :
    cellVec p E ν₁ ν₂ 1 (g * upper (uniformizer p ^ (1 - (n : ℤ))) 1 0) =
      (ν₁ (uniformizer p ^ (1 - (n : ℤ))) : E) * cellVec p E ν₁ ν₂ n g := by
  set t : ℚ_[p]ˣ := uniformizer p ^ (1 - (n : ℤ)) with ht_def
  have hq := cellv_q_pos (p := p)
  have hqn : 0 < ((p : ℝ)⁻¹) ^ n := pow_pos hq n
  have ht : ‖(t : ℚ_[p])‖ = (p : ℝ)⁻¹ / ((p : ℝ)⁻¹) ^ n := by
    rw [ht_def, Units.val_zpow_eq_zpow_val, norm_zpow]
    change ‖(p : ℚ_[p])‖ ^ (1 - (n : ℤ)) = _
    rw [Padic.norm_p, zpow_sub₀ hq.ne', zpow_one, zpow_natCast]
  have h10 : ((g * upper t 1 0 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 * t := by
    simp [upper, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((g * upper t 1 0 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 := by
    simp [upper, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : ((g * upper t 1 0 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det * t := by
    rw [Units.val_mul, Matrix.det_mul]
    simp [upper, det_fin_two]
  have hiff : InCell p 1 (g * upper t 1 0) ↔ InCell p n g := by
    unfold InCell
    rw [h10, h11, norm_mul, ht, pow_one, mul_div_assoc', div_le_iff₀ hqn,
      show (p : ℝ)⁻¹ * ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ * ((p : ℝ)⁻¹) ^ n =
        (((p : ℝ)⁻¹) ^ n * ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖) * (p : ℝ)⁻¹ by ring,
      mul_le_mul_iff_of_pos_right hq]
  by_cases hg : InCell p n g
  · have hg' := hiff.mpr hg
    rw [cellv_val hg' (t * Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det /
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) (div_ne_zero (det_ne_zero_GL p g) hg.1))
        (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) hg.1) ?_ ?_,
      cellv_val hg (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det /
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) (div_ne_zero (det_ne_zero_GL p g) hg.1))
        (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) hg.1) rfl rfl]
    · simp only [map_mul, Units.val_mul]
      ring
    · rw [hdet, h11]
      simp only [Units.val_mul, Units.val_mk0]
      ring
    · rw [h11]
      simp
  · rw [cellVec_of_not_inCell hg, cellVec_of_not_inCell (mt hiff.mp hg), mul_zero]

/-- Every element is in a cell or of the form `b * weylU * upper 1 1 z` with `‖z‖ ≤ 1`;
here: if not in the level-one cell then the lower row satisfies `‖d‖ ≤ ‖c‖`-type
factorization. -/
theorem factor_off_cell (g : GL (Fin 2) ℚ_[p])
    (hg : ¬ InCell p 0 g ∨ ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ ≤
      ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖) :
    ∃ (a d : ℚ_[p]ˣ) (x z : ℚ_[p]), ‖z‖ ≤ 1 ∧ g = upper a d x * (weylU p * upper 1 1 z) := by
  set A : Matrix (Fin 2) (Fin 2) ℚ_[p] := (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hA
  have hdc : ‖A 1 1‖ ≤ ‖A 1 0‖ := by
    rcases hg with hg | hg
    · by_contra! hlt
      apply hg
      have hd : A 1 1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt)
      exact ⟨hd, by simpa using hlt.le⟩
    · exact hg
  have hc : A 1 0 ≠ 0 := by
    intro hc
    have hd : A 1 1 = 0 := norm_le_zero_iff.mp (by simpa [hc] using hdc)
    exact det_ne_zero_GL p g (show A.det = 0 by rw [det_fin_two, hc, hd]; ring)
  refine ⟨Units.mk0 (A.det / A 1 0) (div_ne_zero (det_ne_zero_GL p g) hc), Units.mk0 (A 1 0) hc,
    A 0 0, A 1 1 / A 1 0, ?_, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.mpr hc)]
    exact hdc
  · apply GeneralLinearGroup.ext
    intro i j
    change A i j = _
    fin_cases i <;> fin_cases j <;>
      simp [weylU, upper, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two] <;>
      field_simp
    all_goals ring

theorem factor_in_cell (g : GL (Fin 2) ℚ_[p]) (hg : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0) :
    ∃ (a d : ℚ_[p]ˣ) (x : ℚ_[p]), g = upper a d x * lowerU p
      ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 / (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) := by
  set A : Matrix (Fin 2) (Fin 2) ℚ_[p] := (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hA
  refine ⟨Units.mk0 (A.det / A 1 1) (div_ne_zero (det_ne_zero_GL p g) hg), Units.mk0 (A 1 1) hg,
    A 0 1, ?_⟩
  apply GeneralLinearGroup.ext
  intro i j
  change A i j = _
  fin_cases i <;> fin_cases j <;>
    simp [lowerU, upper, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two] <;>
    field_simp
  all_goals ring

end ZInQ.Manuscript.RC.MsAppFLocal
