import Mathlib

/-!
# A twisted sum of row sums

For `μ : ZMod N` put `Z(μ) = ∑ₙ 1/(μ/N + n)²` (sum over `n : ℤ`). For a Dirichlet character `χ`
modulo `N` with `χ (-1) = 1` we show `∑ μ, χ μ * Z(μ) = 2 N² L(χ, 2)`, so this sum is nonzero.
We also evaluate the sum of `χ a` over the even characters `χ` modulo `N`.
-/

noncomputable section

namespace ZInQ.Contrib.EisensteinWt2

/-- `Z(μ) = Σₙ 1/(μ/N + n)²`. -/
def rowZ (N : ℕ) (μ : ZMod N) : ℂ := ∑' n : ℤ, 1 / (((μ.val : ℕ) : ℂ) / N + n) ^ 2

/-- The bijection `(μ, n) ↦ μ.val + n N` from `ZMod N × ℤ` onto `ℤ`. -/
private def resEquiv (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + p.2 * N
  invFun k := ((k : ZMod N), k / (N : ℤ))
  left_inv := by
    rintro ⟨μ, n⟩
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hlt : ((μ.val : ℕ) : ℤ) < N := by exact_mod_cast ZMod.val_lt μ
    refine Prod.ext ?_ ?_
    · simp
    · show ((μ.val : ℤ) + n * N) / N = n
      rw [Int.add_mul_ediv_right _ _ hN, Int.ediv_eq_zero_of_lt (by positivity) hlt, zero_add]
  right_inv := by
    intro k
    show (((k : ZMod N).val : ℕ) : ℤ) + k / N * N = k
    rw [ZMod.val_intCast]
    exact Int.emod_add_ediv_mul k N

private lemma resEquiv_apply {N : ℕ} [NeZero N] (μ : ZMod N) (n : ℤ) :
    resEquiv N (μ, n) = (μ.val : ℤ) + n * N := rfl

/-- The summand `χ(k)/k²` over `k : ℤ` (the term at `k = 0` is `0`). -/
private def charTerm {N : ℕ} (χ : DirichletCharacter ℂ N) (k : ℤ) : ℂ :=
  χ (k : ZMod N) / (k : ℂ) ^ 2

private lemma charTerm_zero {N : ℕ} (χ : DirichletCharacter ℂ N) : charTerm χ 0 = 0 := by
  simp [charTerm]

private lemma charTerm_neg {N : ℕ} (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = 1) (k : ℤ) :
    charTerm χ (-k) = charTerm χ k := by
  have h1 : χ ((-k : ℤ) : ZMod N) = χ (k : ZMod N) := by
    rw [Int.cast_neg, ← neg_one_mul, map_mul, hχ, one_mul]
  rw [charTerm, charTerm, h1, Int.cast_neg, neg_sq]

private lemma norm_charTerm_le {N : ℕ} (χ : DirichletCharacter ℂ N) (k : ℤ) :
    ‖charTerm χ k‖ ≤ 1 / (k : ℝ) ^ 2 := by
  rw [charTerm, norm_div, norm_pow, Complex.norm_intCast, sq_abs]
  gcongr
  exact DirichletCharacter.norm_le_one χ _

private lemma summable_charTerm {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Summable (charTerm χ) :=
  Summable.of_norm_bounded (Real.summable_one_div_int_pow.mpr one_lt_two) (norm_charTerm_le χ)

private lemma tsum_charTerm_nat {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ∑' n : ℕ, charTerm χ n = LSeries (fun n => χ n) 2 := by
  rw [LSeries]
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [charTerm]
  · rw [LSeries.term_of_ne_zero hn, charTerm, Int.cast_natCast, Int.cast_natCast,
      Complex.cpow_ofNat]

private lemma tsum_charTerm {N : ℕ} (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = 1) :
    ∑' k : ℤ, charTerm χ k = 2 * LSeries (fun n => χ n) 2 := by
  have h := tsum_nat_add_neg (summable_charTerm χ)
  rw [charTerm_zero, add_zero] at h
  rw [← h, ← tsum_charTerm_nat, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [charTerm_neg χ hχ]
  ring

private lemma sum_tsum_charTerm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∑ μ : ZMod N, ∑' n : ℤ, charTerm χ ((μ.val : ℤ) + n * N) = ∑' k : ℤ, charTerm χ k := by
  have hs : Summable (fun p : ZMod N × ℤ => charTerm χ (resEquiv N p)) := by
    have h := ((resEquiv N).summable_iff (f := charTerm χ)).mpr (summable_charTerm χ)
    exact h
  rw [← (resEquiv N).tsum_eq (charTerm χ), hs.tsum_prod, tsum_fintype]
  simp only [resEquiv_apply]

private lemma char_mul_rowZ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (μ : ZMod N) :
    χ μ * rowZ N μ = (N : ℂ) ^ 2 * ∑' n : ℤ, charTerm χ ((μ.val : ℤ) + n * N) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [rowZ, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  have h1 : (((μ.val : ℤ) + n * N : ℤ) : ZMod N) = μ := by simp
  have h2 : (((μ.val : ℤ) + n * N : ℤ) : ℂ) = ((μ.val : ℕ) : ℂ) + n * N := by norm_cast
  rw [charTerm, h1, h2, div_add' _ _ _ hN, div_pow, one_div_div]
  ring

theorem sum_char_mul_rowZ_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ (-1) = 1) : ∑ μ : ZMod N, χ μ * rowZ N μ ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Finset.sum_congr rfl (fun μ _ => char_mul_rowZ χ μ), ← Finset.mul_sum,
    sum_tsum_charTerm χ, tsum_charTerm χ hχ]
  exact mul_ne_zero (pow_ne_zero 2 hN)
    (mul_ne_zero two_ne_zero (DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ (by norm_num)))

theorem sum_even_char_apply {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = 1), χ a =
      (N.totient : ℂ) / 2 * ((if a = 1 then 1 else 0) + (if a = -1 then 1 else 0)) := by
  have key : ∀ χ : DirichletCharacter ℂ N,
      (if χ (-1) = 1 then χ a else 0) = (χ a + χ (-a)) / 2 := by
    intro χ
    rw [← neg_one_mul a, map_mul]
    split_ifs with h
    · rw [h]
      ring
    · have h' : χ (-1) = -1 := χ.even_or_odd.resolve_left h
      rw [h']
      ring
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun χ _ => key χ), ← Finset.sum_div,
    Finset.sum_add_distrib, DirichletCharacter.sum_characters_eq ℂ a,
    DirichletCharacter.sum_characters_eq ℂ (-a)]
  simp only [neg_eq_iff_eq_neg]
  split_ifs <;> ring

end ZInQ.Contrib.EisensteinWt2
