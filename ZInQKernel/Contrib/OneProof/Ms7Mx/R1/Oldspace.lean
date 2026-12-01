import ZInQKernel.Contrib.OneProof.MsAppFLocal.Component

/-!
# Fixed-space dimensions of the principal series with one tamely ramified character

For an unramified `ν₁` and a `ν₂` of conductor one, the unnormalized principal series
`indAction ν₁ ν₂` of `GL₂(ℚ_p)` has conductor one, and its `K₁(p^n)`-fixed space has dimension
`n` for every `n` (so `n + 1 - 1`, and zero at `n = 0`). This is proved here outright, by
direct computation in the explicit model; no printed source is used.

* A `K₁(p^n)`-fixed vector vanishes on the Weyl cell and at `lowerU y` for `|y| = 1`, because
  `ν₂` is ramified; its value at `lowerU y` for `|y| < 1` depends only on `|y|`, because `ν₁` is
  unramified; and below `p^{-n}` it is the value at the identity. So the evaluation
  `f ↦ (f (lowerU p^i))_{1 ≤ i ≤ n}` is injective on the fixed space.
* The cell vectors of levels `1, …, n` are `K₁(p^n)`-fixed (dilates of the newvector) and their
  evaluations are triangular, so the evaluation is onto.

Main results:

* `levelSpace_equiv` (the fixed space of level `n` is `Fin n → E`), `finrank_levelSpace`;
* `repConductor_eq_one`;
* **`casselmanOldspace_of_ramified`**: `CasselmanOldspace p (indAction ν₁ ν₂) c` at the
  conductor `c`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R1

open Matrix ZInQ.Manuscript.RC.O12Local ZInQ.Manuscript.RC.MsAppFLocal

variable {p : ℕ} [Fact p.Prime]

section Elementary

theorem pinv_pos : 0 < ((p : ℝ)⁻¹) :=
  inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem pinv_lt_one : ((p : ℝ)⁻¹) < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem pinv_pow_le_one (n : ℕ) : ((p : ℝ)⁻¹) ^ n ≤ 1 :=
  pow_le_one₀ (pinv_pos (p := p)).le (pinv_lt_one (p := p)).le

theorem pinv_pow_anti {m n : ℕ} (h : m ≤ n) : ((p : ℝ)⁻¹) ^ n ≤ ((p : ℝ)⁻¹) ^ m :=
  pow_le_pow_of_le_one (pinv_pos (p := p)).le (pinv_lt_one (p := p)).le h

theorem atK1_upper_unit (n : ℕ) {s : ℚ_[p]ˣ} (hs : ‖(s : ℚ_[p])‖ = 1) :
    atK1 p n (upper s 1 0) := by
  dsimp only [atK1]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [upper, hs]
  · simp [upper, det_fin_two, hs]
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    · exact Or.inr ⟨by simp [upper], by simp [upper]⟩

theorem atK1_upper_one (n : ℕ) {b : ℚ_[p]} (hb : ‖b‖ ≤ 1) : atK1 p n (upper 1 1 b) := by
  dsimp only [atK1]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [upper, hb]
  · simp [upper, det_fin_two]
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    · exact Or.inr ⟨by simp [upper], by simp [upper]⟩

theorem atK1_lowerU {n : ℕ} {y : ℚ_[p]} (hy : ‖y‖ ≤ ((p : ℝ)⁻¹) ^ n) :
    atK1 p n (lowerU p y) := by
  have hy1 : ‖y‖ ≤ 1 := hy.trans (pinv_pow_le_one n)
  dsimp only [atK1]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [lowerU, hy1]
  · simp [lowerU, det_fin_two]
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    · exact Or.inr ⟨by simpa [lowerU] using hy, by simp [lowerU]⟩

theorem weylU_mul_upper (u : ℚ_[p]ˣ) : weylU p * upper u 1 0 = upper 1 u 0 * weylU p := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weylU, upper, Matrix.mul_apply, Fin.sum_univ_two]

theorem lowerU_mul_upper_one (y : ℚ_[p]) (hy : y ≠ 0) (u : ℚ_[p]ˣ) :
    lowerU p y * upper 1 1 (((u : ℚ_[p]) - 1) / y) =
      upper u⁻¹ u (((u : ℚ_[p]) - 1) / y) * lowerU p (y * ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])) := by
  have hu : (u : ℚ_[p]) ≠ 0 := u.ne_zero
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerU, upper, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem lowerU_eq_weyl (y : ℚ_[p]) (hy : y ≠ 0) :
    lowerU p y = upper (Units.mk0 y hy)⁻¹ (Units.mk0 y hy) 1 * weylU p * upper 1 1 y⁻¹ := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerU, upper, weylU, Matrix.mul_apply, Fin.sum_univ_two, hy]

theorem norm_unit_inv {u : ℚ_[p]ˣ} (hu : ‖(u : ℚ_[p])‖ = 1) : ‖((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
  rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]

theorem norm_sub_one_le {u : ℚ_[p]} (hu : ‖u‖ = 1) : ‖u - 1‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans ?_
  simp [hu]

/-- The inverse of a diagonal `diag(s, 1)`. -/
theorem upper_inv (s : ℚ_[p]ˣ) : (upper s 1 0)⁻¹ = upper s⁻¹ 1 0 := by
  apply inv_eq_of_mul_eq_one_right
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two]

/-- The dilation by `diag(p^{1-m}, 1)` carries `K₁(p^n)` into `K₁(p)` for `1 ≤ m ≤ n`. -/
theorem atK1_conj_dilate {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {k : GL (Fin 2) ℚ_[p]}
    (hk : atK1 p n k) :
    atK1 p 1 ((upper (uniformizer p ^ (1 - (m : ℤ))) 1 0)⁻¹ * k *
      upper (uniformizer p ^ (1 - (m : ℤ))) 1 0) := by
  set s : ℚ_[p]ˣ := uniformizer p ^ (1 - (m : ℤ)) with hs_def
  have hq := pinv_pos (p := p)
  have hqm : 0 < ((p : ℝ)⁻¹) ^ m := pow_pos hq m
  have hs : ‖(s : ℚ_[p])‖ = (p : ℝ)⁻¹ / ((p : ℝ)⁻¹) ^ m := by
    rw [hs_def, Units.val_zpow_eq_zpow_val, norm_zpow]
    change ‖(p : ℚ_[p])‖ ^ (1 - (m : ℤ)) = _
    rw [Padic.norm_p, zpow_sub₀ hq.ne', zpow_one, zpow_natCast]
  have hsinv : ‖((s⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ m / (p : ℝ)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hs, inv_div]
  have hsinv_le : ‖((s⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
    rw [hsinv, div_le_one hq]
    calc ((p : ℝ)⁻¹) ^ m ≤ ((p : ℝ)⁻¹) ^ 1 := pinv_pow_anti hm
      _ = (p : ℝ)⁻¹ := pow_one _
  obtain ⟨hint, hdet, hc⟩ := hk
  have hn : n ≠ 0 := by omega
  obtain ⟨h10, h11⟩ : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ((p : ℝ)⁻¹) ^ n ∧
      ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    rcases hc with hc | hc
    · exact absurd hc hn
    · exact hc
  have h10s : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 * (s : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul, hs]
    calc ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ * ((p : ℝ)⁻¹ / ((p : ℝ)⁻¹) ^ m)
        ≤ ((p : ℝ)⁻¹) ^ m * ((p : ℝ)⁻¹ / ((p : ℝ)⁻¹) ^ m) :=
          mul_le_mul_of_nonneg_right (h10.trans (pinv_pow_anti hmn)) (by positivity)
      _ = (p : ℝ)⁻¹ := by rw [mul_comm, div_mul_cancel₀ _ hqm.ne']
  have h01s : ‖((s⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖((s⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ * ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1‖
        ≤ 1 * 1 := mul_le_mul hsinv_le (hint 0 1) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hpq : (p : ℝ)⁻¹ ≤ 1 := (pinv_lt_one (p := p)).le
  have e : (((upper s 1 0)⁻¹ * k * upper s 1 0 : GL (Fin 2) ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      !![(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0,
        ((s⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1;
        (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 * (s : ℚ_[p]),
        (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1] := by
    rw [upper_inv]
    ext i j
    have hs0 : (s : ℚ_[p]) ≠ 0 := s.ne_zero
    fin_cases i <;> fin_cases j
    all_goals simp [upper, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    field_simp
  have hdet' : (((upper s 1 0)⁻¹ * k * upper s 1 0 : GL (Fin 2) ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]).det = (k : Matrix (Fin 2) (Fin 2) ℚ_[p]).det := by
    rw [e, det_fin_two_of, det_fin_two]
    have : ((s⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (s : ℚ_[p]) = 1 := by simp
    linear_combination (-(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 *
      (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0) * this
  dsimp only [atK1]
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · intro i j
    rw [e]
    fin_cases i <;> fin_cases j
    · simpa using hint 0 0
    · simpa using h01s
    · simpa using h10s.trans hpq
    · simpa using hint 1 1
  · rw [hdet']
    exact hdet
  · rw [e]
    simpa using h10s
  · rw [e]
    simpa using h11.trans (pinv_pow_anti (by omega : 1 ≤ n))

end Elementary

variable {E : Type} [Field E] {ν₁ ν₂ : LocalCharacter p E}

section Values

variable {n : ℕ} {f : indSpace p E ν₁ ν₂}

/-- A fixed vector of level `n` is invariant under right translation by `K₁(p^n)`. -/
theorem fix_apply (hf : f ∈ levelSpace p (indAction ν₁ ν₂) n) (x k : GL (Fin 2) ℚ_[p])
    (hk : atK1 p n k) : f.1 (x * k) = f.1 x :=
  congrArg (fun w : indSpace p E ν₁ ν₂ => w.1 x) (hf k hk)

/-- A unit on which a ramified character is not trivial. -/
theorem ramified_unit (hν₂ : charConductor p ν₂ 1) :
    ∃ u : ℚ_[p]ˣ, ‖(u : ℚ_[p])‖ = 1 ∧ ν₂ u ≠ 1 := by
  have h := hν₂.2 0 Nat.zero_lt_one
  unfold charTrivialAt at h
  push Not at h
  obtain ⟨u, hu, hne⟩ := h
  exact ⟨u, hu.1, hne⟩

theorem eq_zero_of_mul_eq {c x : E} (hc : c ≠ 1) (h : c * x = x) : x = 0 := by
  have h' : (c - 1) * x = 0 := by rw [sub_mul, one_mul, h, sub_self]
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hc
  · exact h0

theorem val_ne_one {u : ℚ_[p]ˣ} (hne : ν₂ u ≠ 1) : (ν₂ u : E) ≠ 1 := fun h =>
  hne (Units.ext h)

/-- Rescaling by a unit does not change the value along the lower unipotents. -/
theorem val_lowerU_mul_unit (hν₁ : charTrivialAt p ν₁ 0)
    (hf : f ∈ levelSpace p (indAction ν₁ ν₂) n) (z : ℚ_[p]) {s : ℚ_[p]ˣ}
    (hs : ‖(s : ℚ_[p])‖ = 1) : f.1 (lowerU p (z * s)) = f.1 (lowerU p z) := by
  have h1 := fix_apply hf (lowerU p z) (upper s 1 0) (atK1_upper_unit n hs)
  rw [lowerU_mul_diag, indSpace_covariant f s 1 0, hν₁ s ⟨hs, Or.inl rfl⟩] at h1
  simpa using h1

/-- Vanishing on the Weyl element. -/
theorem val_weyl (hν₂ : charConductor p ν₂ 1) (hf : f ∈ levelSpace p (indAction ν₁ ν₂) n) :
    f.1 (weylU p) = 0 := by
  obtain ⟨u, hu, hne⟩ := ramified_unit hν₂
  have h1 := fix_apply hf (weylU p) (upper u 1 0) (atK1_upper_unit n hu)
  rw [weylU_mul_upper, indSpace_covariant f 1 u 0, map_one, Units.val_one, one_mul] at h1
  exact eq_zero_of_mul_eq (val_ne_one hne) h1

/-- Vanishing at `lowerU y` for `|y| = 1`. -/
theorem val_unit_norm (hν₁ : charTrivialAt p ν₁ 0) (hν₂ : charConductor p ν₂ 1)
    (hf : f ∈ levelSpace p (indAction ν₁ ν₂) n) {y : ℚ_[p]} (hy : ‖y‖ = 1) :
    f.1 (lowerU p y) = 0 := by
  obtain ⟨u, hu, hne⟩ := ramified_unit hν₂
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hb : ‖((u : ℚ_[p]) - 1) / y‖ ≤ 1 := by
    rw [norm_div, hy, div_one]
    exact norm_sub_one_le hu
  have h1 := fix_apply hf (lowerU p y) (upper 1 1 (((u : ℚ_[p]) - 1) / y)) (atK1_upper_one n hb)
  rw [lowerU_mul_upper_one y hy0 u, indSpace_covariant f u⁻¹ u _,
    hν₁ u⁻¹ ⟨norm_unit_inv hu, Or.inl rfl⟩, val_lowerU_mul_unit hν₁ hf y (norm_unit_inv hu),
    Units.val_one, one_mul] at h1
  exact eq_zero_of_mul_eq (val_ne_one hne) h1

/-- Vanishing at `lowerU y` for `|y| > 1` (the Weyl cell). -/
theorem val_large (hν₂ : charConductor p ν₂ 1) (hf : f ∈ levelSpace p (indAction ν₁ ν₂) n)
    {y : ℚ_[p]} (hy : 1 < ‖y‖) : f.1 (lowerU p y) = 0 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
    linarith
  have hb : ‖y⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hy.le
  rw [lowerU_eq_weyl y hy0, fix_apply hf _ _ (atK1_upper_one n hb),
    indSpace_covariant f _ _ _, val_weyl hν₂ hf, mul_zero]

/-- Below `p^{-n}` the value along the lower unipotents is the value at the identity. -/
theorem val_small (hf : f ∈ levelSpace p (indAction ν₁ ν₂) n) {y : ℚ_[p]}
    (hy : ‖y‖ ≤ ((p : ℝ)⁻¹) ^ n) : f.1 (lowerU p y) = f.1 1 := by
  have h := fix_apply hf 1 (lowerU p y) (atK1_lowerU hy)
  rwa [one_mul] at h

theorem norm_p_pow' (i : ℕ) : ‖((p : ℚ_[p]) ^ i)‖ = ((p : ℝ)⁻¹) ^ i := norm_p_pow i

/-- A nonzero `y` with `p^{-n} < |y| < 1` is `p^i` times a unit with `1 ≤ i < n`. -/
theorem exists_pow_mul_unit {y : ℚ_[p]} (hy0 : y ≠ 0) (hy1 : ‖y‖ < 1) :
    ∃ i : ℕ, 1 ≤ i ∧ ‖y‖ = ((p : ℝ)⁻¹) ^ i ∧
      ∃ s : ℚ_[p]ˣ, ‖(s : ℚ_[p])‖ = 1 ∧ y = (p : ℚ_[p]) ^ i * s := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm := Padic.norm_eq_zpow_neg_valuation hy0
  set v := y.valuation
  have hv : 1 ≤ v := by
    by_contra hv
    push Not at hv
    have : (1 : ℝ) ≤ (p : ℝ) ^ (-v) := one_le_zpow₀ hp1.le (by omega)
    linarith
  refine ⟨v.toNat, by omega, ?_, ?_⟩
  · rw [hnorm, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
  · have hpi : ((p : ℚ_[p]) ^ v.toNat) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have hnorm' : ‖y‖ = ‖((p : ℚ_[p]) ^ v.toNat)‖ := by
      rw [norm_p_pow', hnorm, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
    refine ⟨Units.mk0 (y / (p : ℚ_[p]) ^ v.toNat) (div_ne_zero hy0 hpi), ?_, ?_⟩
    · rw [Units.val_mk0, norm_div, ← hnorm', div_self (norm_ne_zero_iff.mpr hy0)]
    · rw [Units.val_mk0]
      field_simp

/-- **Injectivity of the evaluation**: a fixed vector of level `n` whose values at
`lowerU p^i`, `1 ≤ i ≤ n`, vanish is zero. -/
theorem eq_zero_of_vals (hν₁ : charTrivialAt p ν₁ 0) (hν₂ : charConductor p ν₂ 1)
    (hf : f ∈ levelSpace p (indAction ν₁ ν₂) n)
    (h0 : ∀ i : ℕ, 1 ≤ i → i ≤ n → f.1 (lowerU p ((p : ℚ_[p]) ^ i)) = 0) : f = 0 := by
  have hone : f.1 1 = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [← val_small hf (y := 1) (by simp)]
      exact val_unit_norm hν₁ hν₂ hf (by simp)
    · rw [← val_small hf (norm_p_pow' n).le]
      exact h0 n hn le_rfl
  have hlow : ∀ y : ℚ_[p], f.1 (lowerU p y) = 0 := by
    intro y
    rcases lt_trichotomy ‖y‖ 1 with h | h | h
    · by_cases hyn : ‖y‖ ≤ ((p : ℝ)⁻¹) ^ n
      · rw [val_small hf hyn, hone]
      · push Not at hyn
        have hy0 : y ≠ 0 := by
          rintro rfl
          simp only [norm_zero] at hyn
          exact absurd hyn (not_lt.mpr (pow_pos (pinv_pos (p := p)) n).le)
        obtain ⟨i, hi1, hiy, s, hs, rfl⟩ := exists_pow_mul_unit hy0 h
        rw [val_lowerU_mul_unit hν₁ hf _ hs]
        apply h0 i hi1
        by_contra hin
        push Not at hin
        rw [hiy] at hyn
        exact absurd hyn (not_lt.mpr (pinv_pow_anti hin.le))
    · exact val_unit_norm hν₁ hν₂ hf h
    · exact val_large hν₂ hf h
  have key : ∀ g : GL (Fin 2) ℚ_[p], (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 → f.1 g = 0 := by
    intro g hg
    obtain ⟨a, d, x, he⟩ := factor_in_cell g hg
    rw [he, indSpace_covariant f a d x, hlow, mul_zero]
  apply Subtype.ext
  funext g
  change f.1 g = 0
  by_cases hg : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 = 0
  · have hc : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0 := by
      intro hc
      apply det_ne_zero_GL p g
      rw [det_fin_two, hc, hg]
      ring
    rw [← fix_apply hf g (upper 1 1 1) (atK1_upper_one n (by simp))]
    apply key
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two, hg, hc]
  · exact key g hg

end Values

section Basis

variable [CharZero E] (hν₁ : charTrivialAt p ν₁ 0) (hν₂ : charConductor p ν₂ 1)
include hν₁ hν₂

/-- The cell vector of level `m` is fixed at every level `n ≥ m`. -/
theorem cellVecV_mem {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    cellVecV hν₁ hν₂ m hm ∈ levelSpace p (indAction ν₁ ν₂) n := by
  intro k hk
  set t : GL (Fin 2) ℚ_[p] := upper (uniformizer p ^ (1 - (m : ℤ))) 1 0 with ht
  rw [cellVecV_eq_dilate hν₁ hν₂ m hm, map_smul]
  congr 1
  have e : k * t = t * (t⁻¹ * k * t) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply,
    newvec_fixed hν₁ hν₂ _ (atK1_conj_dilate hm hmn hk)]

omit [CharZero E] hν₁ hν₂ in
theorem cellVec_lowerU_pow (m i : ℕ) :
    cellVec p E ν₁ ν₂ m (lowerU p ((p : ℚ_[p]) ^ i)) = if m ≤ i then 1 else 0 := by
  split_ifs with h
  · exact cellVec_lowerU (by rw [norm_p_pow']; exact pinv_pow_anti h)
  · apply cellVec_of_not_inCell
    rw [inCell_lowerU_iff, norm_p_pow']
    push Not at h
    exact not_le.mpr (pow_lt_pow_right_of_lt_one₀ (pinv_pos (p := p)) (pinv_lt_one (p := p)) h)

omit [CharZero E] hν₁ hν₂ in
/-- The evaluation of a fixed vector of level `n` at `lowerU p^{i+1}`, `i < n`. -/
def evalLevel (n : ℕ) : levelSpace p (indAction ν₁ ν₂) n →ₗ[E] (Fin n → E) where
  toFun f i := (f : indSpace p E ν₁ ν₂).1 (lowerU p ((p : ℚ_[p]) ^ ((i : ℕ) + 1)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero E] in
theorem evalLevel_injective (n : ℕ) : Function.Injective (evalLevel (ν₁ := ν₁) (ν₂ := ν₂) n) := by
  intro a b hab
  have hmem : (a : indSpace p E ν₁ ν₂) - b ∈ levelSpace p (indAction ν₁ ν₂) n :=
    Submodule.sub_mem _ a.2 b.2
  have h := eq_zero_of_vals hν₁ hν₂ hmem (fun i hi1 hin => by
    have := congrFun hab ⟨i - 1, by omega⟩
    simp only [evalLevel, LinearMap.coe_mk, AddHom.coe_mk, Nat.sub_add_cancel hi1] at this
    rw [Submodule.coe_sub, Pi.sub_apply, this, sub_self])
  exact Subtype.ext (sub_eq_zero.mp h)

theorem evalLevel_cellVec {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (i : Fin n) :
    evalLevel n ⟨cellVecV hν₁ hν₂ m hm, cellVecV_mem hν₁ hν₂ hm hmn⟩ i =
      if m ≤ (i : ℕ) + 1 then 1 else 0 :=
  cellVec_lowerU_pow m _

theorem evalLevel_surjective (n : ℕ) : Function.Surjective (evalLevel (ν₁ := ν₁) (ν₂ := ν₂) n) := by
  rw [← LinearMap.range_eq_top]
  apply eq_top_iff.mpr
  rw [← (Pi.basisFun E (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [Pi.basisFun_apply]
  have h1 : 1 ≤ (j : ℕ) + 1 := by omega
  have h1n : (j : ℕ) + 1 ≤ n := by omega
  by_cases hj : (j : ℕ) + 2 ≤ n
  · have h2 : 1 ≤ (j : ℕ) + 2 := by omega
    have e : (Pi.single j (1 : E) : Fin n → E) =
        evalLevel n ⟨cellVecV hν₁ hν₂ ((j : ℕ) + 1) h1, cellVecV_mem hν₁ hν₂ h1 h1n⟩ -
          evalLevel n ⟨cellVecV hν₁ hν₂ ((j : ℕ) + 2) h2, cellVecV_mem hν₁ hν₂ h2 hj⟩ := by
      funext i
      rw [Pi.sub_apply, evalLevel_cellVec hν₁ hν₂ h1 h1n i, evalLevel_cellVec hν₁ hν₂ h2 hj i]
      by_cases hij : i = j
      · subst hij
        simp
      · have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        rw [Pi.single_eq_of_ne hij]
        split_ifs <;> first | (exfalso; omega) | ring
    rw [e]
    exact Submodule.sub_mem _ (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  · have e : (Pi.single j (1 : E) : Fin n → E) =
        evalLevel n ⟨cellVecV hν₁ hν₂ ((j : ℕ) + 1) h1, cellVecV_mem hν₁ hν₂ h1 h1n⟩ := by
      funext i
      rw [evalLevel_cellVec hν₁ hν₂ h1 h1n i]
      by_cases hij : i = j
      · subst hij
        simp
      · have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        have hc : ¬ ((j : ℕ) + 1 ≤ (i : ℕ) + 1) := by omega
        rw [Pi.single_eq_of_ne hij]
        simp [hc]
    rw [e]
    exact LinearMap.mem_range_self _ _

/-- **The fixed space of level `n` is `Eⁿ`.** -/
def levelSpace_equiv (n : ℕ) : levelSpace p (indAction ν₁ ν₂) n ≃ₗ[E] (Fin n → E) :=
  LinearEquiv.ofBijective (evalLevel n)
    ⟨evalLevel_injective hν₁ hν₂ n, evalLevel_surjective hν₁ hν₂ n⟩

theorem finite_levelSpace (n : ℕ) : Module.Finite E (levelSpace p (indAction ν₁ ν₂) n) :=
  Module.Finite.equiv (levelSpace_equiv hν₁ hν₂ n).symm

theorem finrank_levelSpace (n : ℕ) : Module.finrank E (levelSpace p (indAction ν₁ ν₂) n) = n := by
  rw [(levelSpace_equiv hν₁ hν₂ n).finrank_eq, Module.finrank_fin_fun]

omit [CharZero E] in
theorem not_hasLevel_zero : ¬ hasLevel p (indAction ν₁ ν₂) 0 := by
  rintro ⟨v, hv, hne⟩
  have h := evalLevel_injective hν₁ hν₂ 0 (a₁ := ⟨v, hv⟩) (a₂ := 0) (funext fun i => i.elim0)
  exact hne (congrArg Subtype.val h)

theorem hasLevel_one : hasLevel p (indAction ν₁ ν₂) 1 :=
  ⟨newvec hν₁ hν₂, newvec_fixed hν₁ hν₂, newvec_ne_zero hν₁ hν₂⟩

/-- **The conductor is one.** -/
theorem repConductor_eq_one {c : ℕ} (hc : repConductor p (indAction ν₁ ν₂) c) : c = 1 := by
  rcases Nat.lt_trichotomy c 1 with h | h | h
  · have : c = 0 := by omega
    subst this
    exact absurd hc.1 (not_hasLevel_zero hν₁ hν₂)
  · exact h
  · exact absurd (hasLevel_one hν₁ hν₂) (hc.2 1 h)

theorem repConductor_one : repConductor p (indAction ν₁ ν₂) 1 :=
  ⟨hasLevel_one hν₁ hν₂, fun m hm => by
    have : m = 0 := by omega
    subst this
    exact not_hasLevel_zero hν₁ hν₂⟩

/-- **The fixed-space dimensions at the conductor** (PROVED): `n + 1 - c` at every level. -/
theorem casselmanOldspace_of_ramified {c : ℕ} (hc : repConductor p (indAction ν₁ ν₂) c) :
    CasselmanOldspace p (indAction ν₁ ν₂) c := by
  obtain rfl := repConductor_eq_one hν₁ hν₂ hc
  intro n
  exact ⟨finite_levelSpace hν₁ hν₂ n, by rw [finrank_levelSpace hν₁ hν₂ n]; omega⟩

end Basis

end ZInQ.Contrib.OneProof.Ms7Mx.R1
