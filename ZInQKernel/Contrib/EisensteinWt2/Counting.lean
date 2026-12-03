import Mathlib

/-!
# A density lemma for `σ(m) / m` along a residue class

For `N > 0` and all sufficiently large `X`, at least `X / (8 N)` of the integers
`m ∈ [X, 2X)` with `m ≡ 1 (mod N)` satisfy `8 σ(m) ≤ 15 m`.

The proof averages `σ(m) / m = ∑_{e ∣ m} 1 / e` over the progression: swapping the sums,
each `e` coprime to `N` divides at most `X / (e N) + 1` members of the progression (and no
other `e` divides any member), so the average is at most `7/4` up to an error term.
Markov's inequality then bounds the number of exceptions.
-/

namespace ZInQ.Contrib.EisensteinWt2

open Finset

/-- A finite set of naturals in `[X, 2X)` whose members are pairwise congruent modulo `k`
has at most `X / k + 1` elements. -/
private lemma card_le_of_modEq (X k : ℕ) (hk : 0 < k) (S : Finset ℕ)
    (hS : ∀ m ∈ S, X ≤ m ∧ m < 2 * X) (hmod : ∀ m ∈ S, ∀ m' ∈ S, m ≡ m' [MOD k]) :
    S.card ≤ X / k + 1 := by
  have key : S.card ≤ (range (X / k + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m - X) / k) ?_ ?_
    · intro m hm
      have h1 := hS m hm
      have h2 : (m - X) / k ≤ X / k := Nat.div_le_div_right (by omega)
      simp only [coe_range, Set.mem_Iio]
      omega
    · intro m hm m' hm' h
      have h1 := hS m hm
      have h2 := hS m' hm'
      have hq : (m - X) / k = (m' - X) / k := h
      have hr : (m - X) ≡ (m' - X) [MOD k] :=
        Nat.ModEq.add_right_cancel' X (by
          rw [Nat.sub_add_cancel h1.1, Nat.sub_add_cancel h2.1]
          exact hmod m hm m' hm')
      have e1 := Nat.div_add_mod (m - X) k
      have e2 := Nat.div_add_mod (m' - X) k
      rw [hq, show (m - X) % k = (m' - X) % k from hr] at e1
      have h3 : m - X = m' - X := e1.symm.trans e2
      have := hk
      omega
  simpa using key

/-- At least `X / N - 2` integers in `[X, 2X)` are congruent to `1` modulo `N`. -/
private lemma card_progression_ge (N X : ℕ) (hN : 0 < N) :
    X ≤ N * (((Ico X (2 * X)).filter (fun m => m % N = 1 % N)).card + 2) := by
  have hsub : (Ico (X / N + 1) ((2 * X - 1) / N)).image (fun q => N * q + 1) ⊆
      (Ico X (2 * X)).filter (fun m => m % N = 1 % N) := by
    intro m hm
    simp only [mem_image, mem_Ico] at hm
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hm
    simp only [mem_filter, mem_Ico]
    have a1 := Nat.lt_mul_div_succ X hN
    rw [mul_add, mul_one] at a1
    have a2 := Nat.mul_le_mul_left N hq1
    rw [mul_add, mul_one] at a2
    have a3 := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hq2)
    rw [Nat.mul_succ] at a3
    have a4 := Nat.mul_div_le (2 * X - 1) N
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.mul_add_mod]
  have hinj : Function.Injective (fun q : ℕ => N * q + 1) := by
    intro a b h
    have h' : N * a = N * b := by simp only at h; omega
    exact Nat.eq_of_mul_eq_mul_left hN h'
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Ico] at hcard
  have b1 : (2 * X - 1) / N ≤
      ((Ico X (2 * X)).filter (fun m => m % N = 1 % N)).card + X / N + 1 := by omega
  have b2 := Nat.mul_le_mul_left N b1
  rw [mul_add, mul_add, mul_one] at b2
  have b3 := Nat.lt_mul_div_succ (2 * X - 1) hN
  rw [mul_add, mul_one] at b3
  have b4 := Nat.mul_div_le X N
  rw [mul_add]
  omega

/-- `∑_{e < M} 1 / e² ≤ 7 / 4` (the `e = 0` term is `0`). -/
private lemma sum_inv_sq_le (M : ℕ) : ∑ e ∈ range M, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 7 / 4 := by
  have key : ∀ n : ℕ,
      ∑ e ∈ range (n + 3), (1 : ℝ) / (e : ℝ) ^ 2 ≤ 7 / 4 - 1 / ((n : ℝ) + 2) := by
    intro n
    induction n with
    | zero => norm_num [Finset.sum_range_succ]
    | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 by ring, Finset.sum_range_succ]
      have h1 : (1 : ℝ) / ((n : ℝ) + 3) ^ 2 ≤ 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; ring
      have h3 : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
      rw [h2, h3]
      linarith
  calc ∑ e ∈ range M, (1 : ℝ) / (e : ℝ) ^ 2
      ≤ ∑ e ∈ range (M + 3), (1 : ℝ) / (e : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => by positivity)
    _ ≤ 7 / 4 - 1 / ((M : ℝ) + 2) := key M
    _ ≤ 7 / 4 := by
        have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 2) := by positivity
        linarith

/-- A crude bound for the harmonic sum: `∑_{e < M} 1 / e ≤ K + M / K` for any `K > 0`. -/
private lemma harmonic_le (M K : ℕ) (hK : 0 < K) :
    ∑ e ∈ range M, (1 : ℝ) / e ≤ K + M / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∀ e ∈ range M, (1 : ℝ) / e ≤ 1 / K + (if e < K then 1 else 0) := by
    intro e _
    split_ifs with h
    · have h2 : (1 : ℝ) / e ≤ 1 := by
        rcases Nat.eq_zero_or_pos e with rfl | he
        · simp
        · rw [div_le_one (by exact_mod_cast he)]
          exact_mod_cast he
      have h3 : (0 : ℝ) ≤ 1 / K := by positivity
      linarith
    · have h2 : (1 : ℝ) / e ≤ 1 / K :=
        one_div_le_one_div_of_le hK' (by exact_mod_cast not_lt.mp h)
      linarith
  have hc : ((range M).filter (fun e => e < K)).card ≤ K := by
    calc ((range M).filter (fun e => e < K)).card ≤ (range K).card :=
          Finset.card_le_card (fun e he => by
            simp only [mem_filter, mem_range] at he ⊢
            exact he.2)
      _ = K := Finset.card_range K
  have hc' : (((range M).filter (fun e => e < K)).card : ℝ) ≤ K := by exact_mod_cast hc
  calc ∑ e ∈ range M, (1 : ℝ) / e
      ≤ ∑ e ∈ range M, ((1 : ℝ) / K + (if e < K then 1 else 0)) := Finset.sum_le_sum h1
    _ = M * (1 / K) + ((range M).filter (fun e => e < K)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_boole]
    _ ≤ K + M / K := by
        rw [mul_one_div]
        linarith

/-- `σ(m) = m · ∑_{e ∣ m} 1 / e` for `m > 0`. -/
private lemma sigma_eq_mul_sum (m : ℕ) :
    ((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) = m * ∑ e ∈ m.divisors, (1 : ℝ) / e := by
  rw [ArithmeticFunction.sigma_one_apply, Finset.mul_sum,
    ← Nat.sum_div_divisors m (fun d => d), Nat.cast_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  show ((m / d : ℕ) : ℝ) = (m : ℝ) * (1 / (d : ℝ))
  rw [Nat.cast_div hdm hd0, mul_one_div]

/-- Upper bound for the sum of `σ(m) / m` over the progression. -/
private lemma sum_le (N X : ℕ) (hN : 0 < N) (hX : 0 < X) :
    ∑ m ∈ (Ico X (2 * X)).filter (fun m => m % N = 1 % N), ∑ e ∈ m.divisors, (1 : ℝ) / e ≤
      7 / 4 * ((X : ℝ) / N) + ∑ e ∈ range (2 * X), (1 : ℝ) / e := by
  set A := (Ico X (2 * X)).filter (fun m => m % N = 1 % N) with hA
  have hmemA : ∀ m ∈ A, X ≤ m ∧ m < 2 * X ∧ m % N = 1 % N := by
    intro m hm
    simp only [hA, mem_filter, mem_Ico] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  have h1 : ∀ m ∈ A, ∑ e ∈ m.divisors, (1 : ℝ) / e =
      ∑ e ∈ range (2 * X), if e ∣ m then (1 : ℝ) / e else 0 := by
    intro m hm
    obtain ⟨hm1, hm2, -⟩ := hmemA m hm
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp only [Nat.mem_divisors, mem_filter, mem_range]
    constructor
    · rintro ⟨he, -⟩
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (by omega) he) hm2, he⟩
    · rintro ⟨-, he⟩
      exact ⟨he, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : ∀ e ∈ range (2 * X), (∑ m ∈ A, if e ∣ m then (1 : ℝ) / e else 0) ≤
      (X : ℝ) / N * ((1 : ℝ) / (e : ℝ) ^ 2) + (1 : ℝ) / e := by
    intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · have hc : (A.filter (fun m => e ∣ m)).card ≤ X / (e * N) + 1 := by
        apply card_le_of_modEq X (e * N) (Nat.mul_pos he hN)
        · intro m hm
          obtain ⟨a, b, -⟩ := hmemA m (Finset.mem_filter.mp hm).1
          exact ⟨a, b⟩
        · intro m hm m' hm'
          obtain ⟨hmA, hem⟩ := Finset.mem_filter.mp hm
          obtain ⟨hmA', hem'⟩ := Finset.mem_filter.mp hm'
          obtain ⟨-, -, hmN⟩ := hmemA m hmA
          obtain ⟨-, -, hmN'⟩ := hmemA m' hmA'
          have hg : Nat.gcd m N = Nat.gcd 1 N := Nat.ModEq.gcd_eq hmN
          have hmc : Nat.Coprime m N := hg.trans (Nat.gcd_one_left N)
          have hcop : Nat.Coprime e N := Nat.Coprime.coprime_dvd_left hem hmc
          have hNm : m ≡ m' [MOD N] := hmN.trans hmN'.symm
          have hem2 : m ≡ m' [MOD e] :=
            (Nat.modEq_zero_iff_dvd.mpr hem).trans (Nat.modEq_zero_iff_dvd.mpr hem').symm
          exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hem2, hNm⟩
      have h3 : ((A.filter (fun m => e ∣ m)).card : ℝ) ≤ ((X / (e * N) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hc
      have h4 := Nat.cast_div_le (α := ℝ) (m := X) (n := e * N)
      push_cast at h4
      have hc' : ((A.filter (fun m => e ∣ m)).card : ℝ) ≤ (X : ℝ) / (e * N) + 1 := by
        linarith
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have he0 : (e : ℝ) ≠ 0 := he'.ne'
      have hN0 : (N : ℝ) ≠ 0 := hN'.ne'
      calc ((A.filter (fun m => e ∣ m)).card : ℝ) * (1 / e)
          ≤ ((X : ℝ) / (e * N) + 1) * (1 / e) :=
            mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = (X : ℝ) / N * ((1 : ℝ) / (e : ℝ) ^ 2) + (1 : ℝ) / e := by
            field_simp
  calc ∑ e ∈ range (2 * X), ∑ m ∈ A, (if e ∣ m then (1 : ℝ) / e else 0)
      ≤ ∑ e ∈ range (2 * X), ((X : ℝ) / N * ((1 : ℝ) / (e : ℝ) ^ 2) + (1 : ℝ) / e) :=
        Finset.sum_le_sum h2
    _ = (X : ℝ) / N * ∑ e ∈ range (2 * X), (1 : ℝ) / (e : ℝ) ^ 2 +
          ∑ e ∈ range (2 * X), (1 : ℝ) / e := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 7 / 4 * ((X : ℝ) / N) + ∑ e ∈ range (2 * X), (1 : ℝ) / e := by
        have h4 := sum_inv_sq_le (2 * X)
        have h5 : (0 : ℝ) ≤ (X : ℝ) / N := by positivity
        have h6 := mul_le_mul_of_nonneg_left h4 h5
        linarith

/-- For `N > 0` and all large `X`, at least `X / (8 N)` of the `m ∈ [X, 2X)` with
`m ≡ 1 (mod N)` satisfy `σ(m) / m ≤ 15 / 8`. -/
theorem exists_card_filter_ge (N : ℕ) (hN : 0 < N) : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    X ≤ 8 * N * ((Finset.Ico X (2 * X)).filter
      (fun m => m % N = 1 % N ∧ 8 * ArithmeticFunction.sigma 1 m ≤ 15 * m)).card := by
  refine ⟨34000 * N ^ 2, fun X hX => ?_⟩
  have hN2 : 0 < 34000 * N ^ 2 := by positivity
  have hX0 : 0 < X := by omega
  have hup := sum_le N X hN hX0
  have hA2 := card_progression_ge N X hN
  have hH := harmonic_le (2 * X) (256 * N) (by omega)
  set A := (Ico X (2 * X)).filter (fun m => m % N = 1 % N) with hA
  set T := (Ico X (2 * X)).filter
    (fun m => m % N = 1 % N ∧ 8 * ArithmeticFunction.sigma 1 m ≤ 15 * m) with hT
  have hTA : T = A.filter (fun m => 8 * ArithmeticFunction.sigma 1 m ≤ 15 * m) := by
    rw [hT, hA, Finset.filter_filter]
  have hlow : (15 / 8 : ℝ) * A.card - 7 / 8 * T.card ≤
      ∑ m ∈ A, ∑ e ∈ m.divisors, (1 : ℝ) / e := by
    have hpt : ∀ m ∈ A, (15 / 8 : ℝ) -
        7 / 8 * (if 8 * ArithmeticFunction.sigma 1 m ≤ 15 * m then 1 else 0) ≤
        ∑ e ∈ m.divisors, (1 : ℝ) / e := by
      intro m hm
      have hmX : X ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hm0 : 0 < m := by omega
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
      split_ifs with h
      · have h1 : (1 : ℝ) ≤ ∑ e ∈ m.divisors, (1 : ℝ) / e := by
          have := Finset.single_le_sum (f := fun e : ℕ => (1 : ℝ) / e)
            (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg i))
            (Nat.one_mem_divisors.mpr hm0.ne')
          simpa using this
        linarith
      · have h' : 15 * m < 8 * ArithmeticFunction.sigma 1 m := not_le.mp h
        have h'' : (15 : ℝ) * m < 8 * ((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) := by
          exact_mod_cast h'
        rw [sigma_eq_mul_sum m] at h''
        have h3 : (15 : ℝ) < 8 * ∑ e ∈ m.divisors, (1 : ℝ) / e := by nlinarith
        linarith
    calc (15 / 8 : ℝ) * A.card - 7 / 8 * T.card
        = ∑ m ∈ A, ((15 / 8 : ℝ) -
            7 / 8 * (if 8 * ArithmeticFunction.sigma 1 m ≤ 15 * m then 1 else 0)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            Finset.sum_boole, ← hTA]
          ring
      _ ≤ _ := Finset.sum_le_sum hpt
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hXr : (34000 : ℝ) * N ^ 2 ≤ X := by exact_mod_cast hX
  have hAr : (X : ℝ) ≤ N * ((A.card : ℝ) + 2) := by exact_mod_cast hA2
  set y : ℝ := (X : ℝ) / N with hy_def
  have hy : (X : ℝ) = N * y := by
    rw [hy_def]
    field_simp
  have hy1 : y ≤ A.card + 2 := by
    have h : (N : ℝ) * y ≤ N * ((A.card : ℝ) + 2) := by rw [← hy]; exact hAr
    exact le_of_mul_le_mul_left h hNpos
  have hy2 : 34000 * (N : ℝ) ≤ y := by
    have h : (N : ℝ) * (34000 * N) ≤ N * y := by rw [← hy]; nlinarith
    exact le_of_mul_le_mul_left h hNpos
  have hH' : ∑ e ∈ range (2 * X), (1 : ℝ) / e ≤ 256 * N + y / 128 := by
    have e2 : ((2 * X : ℕ) : ℝ) / ((256 * N : ℕ) : ℝ) = y / 128 := by
      rw [hy_def]
      push_cast
      field_simp
      ring
    have e1 : ((256 * N : ℕ) : ℝ) = 256 * N := by push_cast; ring
    rw [e2, e1] at hH
    exact hH
  have ht : y ≤ 8 * T.card := by linarith
  suffices h : (X : ℝ) ≤ 8 * N * T.card by exact_mod_cast h
  rw [hy]
  nlinarith [mul_le_mul_of_nonneg_left ht hNpos.le]

end ZInQ.Contrib.EisensteinWt2
