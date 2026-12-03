import ZInQKernel.Contrib.EisensteinWt2.Weights

/-!
# Sequences of mean-square growth `O(M²)`

`msBound` is the space of complex sequences `a` with `Σ_{1 ≤ n < M} |a(n)|² ≤ C M²` for some `C` and
all `M`. It contains the `q`-coefficients of every cusp form of weight two for `Γ₁(N)`
(`coeff_mem_msBound`, from Mathlib's mean-square bound), and it is stable under `n ↦ a(pn)` and
under `degenSeq · p`, hence under the Hecke operators.
-/

noncomputable section

open Finset

namespace ZInQ.Contrib.EisensteinWt2

theorem norm_add_sq_le_two (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hxy := norm_nonneg (x + y)
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ hxy h 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Sequences whose mean square over `[1, M)` is `O(M²)`. -/
def msBound : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | ∃ C : ℝ, ∀ M : ℕ, ∑ n ∈ Ico 1 M, ‖a n‖ ^ 2 ≤ C * (M : ℝ) ^ 2}
  zero_mem' := ⟨0, fun M => by simp⟩
  add_mem' := by
    rintro a b ⟨Ca, ha⟩ ⟨Cb, hb⟩
    refine ⟨2 * Ca + 2 * Cb, fun M => ?_⟩
    calc ∑ n ∈ Ico 1 M, ‖(a + b) n‖ ^ 2
        ≤ ∑ n ∈ Ico 1 M, (2 * ‖a n‖ ^ 2 + 2 * ‖b n‖ ^ 2) :=
          sum_le_sum fun n _ => norm_add_sq_le_two (a n) (b n)
      _ = 2 * ∑ n ∈ Ico 1 M, ‖a n‖ ^ 2 + 2 * ∑ n ∈ Ico 1 M, ‖b n‖ ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 * (Ca * (M : ℝ) ^ 2) + 2 * (Cb * (M : ℝ) ^ 2) := by
          linarith [ha M, hb M]
      _ = (2 * Ca + 2 * Cb) * (M : ℝ) ^ 2 := by ring
  smul_mem' := by
    rintro c a ⟨C, ha⟩
    refine ⟨‖c‖ ^ 2 * C, fun M => ?_⟩
    calc ∑ n ∈ Ico 1 M, ‖(c • a) n‖ ^ 2 = ‖c‖ ^ 2 * ∑ n ∈ Ico 1 M, ‖a n‖ ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun n _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      _ ≤ ‖c‖ ^ 2 * (C * (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (ha M) (by positivity)
      _ = ‖c‖ ^ 2 * C * (M : ℝ) ^ 2 := by ring

theorem mem_msBound_iff (a : ℕ → ℂ) :
    a ∈ msBound ↔ ∃ C : ℝ, ∀ M : ℕ, ∑ n ∈ Ico 1 M, ‖a n‖ ^ 2 ≤ C * (M : ℝ) ^ 2 := Iff.rfl

/-- Membership depends only on the values at positive indices. -/
theorem mem_msBound_of_eq {a b : ℕ → ℂ} (h : ∀ n, n ≠ 0 → a n = b n) (hb : b ∈ msBound) :
    a ∈ msBound := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun M => ?_⟩
  calc ∑ n ∈ Ico 1 M, ‖a n‖ ^ 2 = ∑ n ∈ Ico 1 M, ‖b n‖ ^ 2 :=
        sum_congr rfl fun n hn => by
          rw [h n (by have := (mem_Ico.mp hn).1; omega)]
    _ ≤ C * (M : ℝ) ^ 2 := hC M

theorem msBound_const_nonneg {a : ℕ → ℂ} {C : ℝ}
    (hC : ∀ M : ℕ, ∑ n ∈ Ico 1 M, ‖a n‖ ^ 2 ≤ C * (M : ℝ) ^ 2) : 0 ≤ C := by
  have := hC 1
  simpa using this

/-- Stability under `n ↦ a(pn)`. -/
theorem comp_mul_mem_msBound {a : ℕ → ℂ} (ha : a ∈ msBound) {p : ℕ} (hp : 0 < p) :
    (fun n => a (p * n)) ∈ msBound := by
  obtain ⟨C, hC⟩ := ha
  have hC0 := msBound_const_nonneg hC
  refine ⟨C * (p : ℝ) ^ 2, fun M => ?_⟩
  have hinj : Set.InjOn (fun n => p * n) (Ico 1 M : Set ℕ) := fun x _ y _ hxy =>
    Nat.eq_of_mul_eq_mul_left hp hxy
  have hsub : (Ico 1 M).image (fun n => p * n) ⊆ Ico 1 (p * M) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_Ico.mp hn
    exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne' (by omega)),
      Nat.mul_lt_mul_of_pos_left h2 hp⟩
  calc ∑ n ∈ Ico 1 M, ‖a (p * n)‖ ^ 2 = ∑ x ∈ (Ico 1 M).image (fun n => p * n), ‖a x‖ ^ 2 :=
        (sum_image (f := fun x => ‖a x‖ ^ 2) hinj).symm
    _ ≤ ∑ x ∈ Ico 1 (p * M), ‖a x‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ C * ((p * M : ℕ) : ℝ) ^ 2 := hC _
    _ = C * (p : ℝ) ^ 2 * (M : ℝ) ^ 2 := by push_cast; ring

/-- Stability under `degenSeq · p`. -/
theorem degenSeq_mem_msBound {a : ℕ → ℂ} (ha : a ∈ msBound) {p : ℕ} (hp : 0 < p) :
    degenSeq a p ∈ msBound := by
  obtain ⟨C, hC⟩ := ha
  refine ⟨C, fun M => ?_⟩
  have h1 : ∑ n ∈ Ico 1 M, ‖degenSeq a p n‖ ^ 2 =
      ∑ n ∈ (Ico 1 M).filter (fun n => p ∣ n), ‖a (n / p)‖ ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : p ∣ n <;> simp [degenSeq, h]
  have hinj : Set.InjOn (fun n => n / p) ((Ico 1 M).filter (fun n => p ∣ n) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    simp only at hxy
    rw [← Nat.div_mul_cancel hx', ← Nat.div_mul_cancel hy', hxy]
  have hsub : ((Ico 1 M).filter (fun n => p ∣ n)).image (fun n => n / p) ⊆ Ico 1 M := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨hn1, hnd⟩ := mem_filter.mp hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp hn1
    refine mem_Ico.mpr ⟨?_, lt_of_le_of_lt (Nat.div_le_self n p) h2⟩
    obtain ⟨k, rfl⟩ := hnd
    rw [Nat.mul_div_cancel_left _ hp]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp at h1
    · exact hk
  calc ∑ n ∈ Ico 1 M, ‖degenSeq a p n‖ ^ 2
      = ∑ x ∈ ((Ico 1 M).filter (fun n => p ∣ n)).image (fun n => n / p), ‖a x‖ ^ 2 := by
        rw [h1, sum_image hinj]
    _ ≤ ∑ x ∈ Ico 1 M, ‖a x‖ ^ 2 := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ C * (M : ℝ) ^ 2 := hC M

/-- **Cusp forms of weight two for `Γ₁(N)` have coefficients of mean-square growth `O(M²)`.** -/
theorem coeff_mem_msBound {N : ℕ} [NeZero N]
    (g : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    (fun n => PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)) ∈ msBound := by
  have hO := CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO (k := 2) g
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hO
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hc
  set K : ℝ := ∑ n ∈ range M₀, ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)‖ ^ 2 with hK
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => by positivity
  refine ⟨max c 0 + K, fun M => ?_⟩
  have hsub : ∑ n ∈ Ico 1 M, ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)‖ ^ 2 ≤
      ∑ n ∈ range M, ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)‖ ^ 2 := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro n hn
    exact mem_range.mpr (mem_Ico.mp hn).2
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMsq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  by_cases hMM : M₀ ≤ M
  · have h := hM₀ M hMM
    have hnorm : ‖∑ n ∈ range M, ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)‖ ^ 2‖ =
        ∑ n ∈ range M, ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)‖ ^ 2 :=
      Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)
    have hnorm2 : ‖((M : ℝ)) ^ 2‖ = (M : ℝ) ^ 2 := Real.norm_of_nonneg (by positivity)
    rw [hnorm, hnorm2] at h
    calc _ ≤ _ := hsub
      _ ≤ c * (M : ℝ) ^ 2 := h
      _ ≤ max c 0 * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ (max c 0 + K) * (M : ℝ) ^ 2 := by nlinarith
  · push Not at hMM
    have h2 : ∑ n ∈ range M, ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)‖ ^ 2 ≤ K :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hMM.le) fun _ _ _ => by positivity
    calc _ ≤ _ := hsub
      _ ≤ K := h2
      _ ≤ K * (M : ℝ) ^ 2 := le_mul_of_one_le_right hK0 hMsq
      _ ≤ (max c 0 + K) * (M : ℝ) ^ 2 := by
          have : 0 ≤ max c 0 := le_max_right _ _
          nlinarith

end ZInQ.Contrib.EisensteinWt2
