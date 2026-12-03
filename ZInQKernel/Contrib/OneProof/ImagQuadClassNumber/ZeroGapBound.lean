import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.ClnImq2k.B4ClassNumber

/-!
# A class-number lower bound for every threshold

From the zero-gap certificate at `T₀ = 35.0131`, `GapFrom (1193/200000) T₀`, the conversion lemma
`h_bound_of_gap` and the class number formula `classNumber_gt_of`, every imaginary quadratic field
with `log |d_K| ≥ T₀ + 2N` has class number greater than `N`, for every natural number `N`.
-/

open NumberField Module

namespace ZInQ.ImagQuadClassNumber

/-- `classP` is antitone in the threshold once `2VA·T₀ ≥ e`. -/
theorem classP_le {c T₀ T A V : ℝ} (hc : 0 ≤ c) (hB : 0 < 2 * V * A)
    (he : Real.exp 1 ≤ 2 * V * A * T₀) (hT : T₀ ≤ T) :
    B4.classP c T A V ≤ B4.classP c T₀ A V := by
  unfold B4.classP
  have h := B4.log_div_le_of_le (B := 2 * V * A) (T := T₀) (ℓ := T) hB he hT
  have h1 : 1 + Real.log (2 * V * A * T) / T ≤ 1 + Real.log (2 * V * A * T₀) / T₀ := by linarith
  exact mul_le_mul_of_nonneg_left h1 hc

/-- `classEps` is antitone in the threshold, under the side conditions of the certificates. -/
theorem classEps_le {c T₀ T A V : ℝ} (hc : 0 < c) (hcT : c ≤ T₀) (hA : 1 ≤ A) (hV : 1 ≤ V)
    (heA : Real.exp 1 ≤ A * T₀) (heB : Real.exp 1 ≤ 2 * V * A * T₀) (hT : T₀ ≤ T) :
    B4.classEps c T A V ≤ B4.classEps c T₀ A V := by
  have hT₀ : 0 < T₀ := lt_of_lt_of_le hc hcT
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT
  have hApos : 0 < A := by linarith
  have hVpos : 0 < V := by linarith
  have hP := classP_le (c := c) (A := A) (V := V) hc.le (by positivity) heB hT
  -- (a) the first exponent
  have ha : c * Real.log (A * T) / T ≤ c * Real.log (A * T₀) / T₀ := by
    have h := B4.log_div_le_of_le (B := A) (T := T₀) (ℓ := T) hApos heA hT
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h hc.le
  -- (b) the second exponent
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hb : c / T * Real.log V ≤ c / T₀ * Real.log V := by
    have : c / T ≤ c / T₀ := div_le_div_of_nonneg_left hc.le hT₀ hT
    exact mul_le_mul_of_nonneg_right this hlogV
  -- (c), (f) the decaying exponents
  have hq : 1 - c / T₀ ≤ 1 - c / T := by
    have : c / T ≤ c / T₀ := div_le_div_of_nonneg_left hc.le hT₀ hT
    linarith
  have hq0 : 0 ≤ 1 - c / T₀ := by
    have : c / T₀ ≤ 1 := (div_le_one hT₀).mpr hcT
    linarith
  have hAT₀ : 1 ≤ A * T₀ := by
    have : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  have hlogAT₀ : 0 ≤ Real.log (A * T₀) := Real.log_nonneg hAT₀
  have hlogAT : Real.log (A * T₀) ≤ Real.log (A * T) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hT hApos.le)
  have hc' : -(1 - c / T) * Real.log (A * T) ≤ -(1 - c / T₀) * Real.log (A * T₀) := by
    have : (1 - c / T₀) * Real.log (A * T₀) ≤ (1 - c / T) * Real.log (A * T) :=
      mul_le_mul hq hlogAT hlogAT₀ (by linarith)
    linarith
  have hf : -(1 - c / T) * Real.log V ≤ -(1 - c / T₀) * Real.log V := by
    have : (1 - c / T₀) * Real.log V ≤ (1 - c / T) * Real.log V :=
      mul_le_mul_of_nonneg_right hq hlogV
    linarith
  -- (e) the last denominator
  have he' : Real.exp (B4.classP c T A V) / (A * T) ≤ Real.exp (B4.classP c T₀ A V) / (A * T₀) := by
    apply div_le_div₀ (by positivity) (Real.exp_le_exp.mpr hP) (by positivity)
    exact mul_le_mul_of_nonneg_left hT hApos.le
  unfold B4.classEps
  have hcA : 0 < c * A := by positivity
  have e1 := Real.exp_le_exp.mpr ha
  have e2 := Real.exp_le_exp.mpr hb
  have e3 := Real.exp_le_exp.mpr hc'
  have e4 := Real.exp_le_exp.mpr hP
  have e5 := Real.exp_le_exp.mpr hf
  have t1 : Real.exp (c * Real.log (A * T) / T) * Real.exp (c / T * Real.log V) / (c * A) ≤
      Real.exp (c * Real.log (A * T₀) / T₀) * Real.exp (c / T₀ * Real.log V) / (c * A) := by
    apply div_le_div_of_nonneg_right _ hcA.le
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have t2 : Real.exp (B4.classP c T A V) / (c * A) ≤ Real.exp (B4.classP c T₀ A V) / (c * A) :=
    div_le_div_of_nonneg_right e4 hcA.le
  have t3 : 4 * Real.exp (-(1 - c / T) * Real.log V) * Real.exp (B4.classP c T A V) ≤
      4 * Real.exp (-(1 - c / T₀) * Real.log V) * Real.exp (B4.classP c T₀ A V) := by
    apply mul_le_mul _ e4 (by positivity) (by positivity)
    linarith
  have t4 : Real.exp c * (Real.exp (c * Real.log (A * T) / T) * Real.exp (c / T * Real.log V) /
        (c * A) + 4 * Real.exp (-(1 - c / T) * Real.log (A * T))) ≤
      Real.exp c * (Real.exp (c * Real.log (A * T₀) / T₀) * Real.exp (c / T₀ * Real.log V) /
        (c * A) + 4 * Real.exp (-(1 - c / T₀) * Real.log (A * T₀))) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos c).le
    linarith
  linarith

/-- The elementary growth step: `e^{T/2}/T` at `T₀ + 2N` dominates `N/2000` times its value
at `T₀`. -/
theorem growth (N : ℕ) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    (N : ℝ) / 2000 * (Real.exp (T₀ / 2) / T₀) ≤
      Real.exp ((T₀ + 2 * N) / 2) / (T₀ + 2 * N) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hT₀' : (0 : ℝ) < T₀ := by linarith
  have hden : 0 < T₀ + 2 * N := by positivity
  have hsplit : Real.exp ((T₀ + 2 * N) / 2) = Real.exp (T₀ / 2) * Real.exp N := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hq := Real.quadratic_le_exp_of_nonneg hN
  have hE := Real.exp_pos (T₀ / 2)
  have key : (N : ℝ) * (T₀ + 2 * N) ≤ 2000 * T₀ * Real.exp N := by
    have a1 : (N : ℝ) * T₀ ≤ 2000 * T₀ * N := by nlinarith
    have a2 : 2 * (N : ℝ) ^ 2 ≤ 1000 * T₀ * (N : ℝ) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
    have h1 : (N : ℝ) * (T₀ + 2 * N) ≤ 2000 * T₀ * (1 + N + N ^ 2 / 2) := by nlinarith
    have h2 : 2000 * T₀ * (1 + N + N ^ 2 / 2) ≤ 2000 * T₀ * Real.exp N :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    exact h1.trans h2
  rw [show (N : ℝ) / 2000 * (Real.exp (T₀ / 2) / T₀) = (N * Real.exp (T₀ / 2)) / (2000 * T₀) by
    field_simp]
  rw [div_le_div_iff₀ (by positivity) hden]
  calc (N : ℝ) * Real.exp (T₀ / 2) * (T₀ + 2 * N)
      = Real.exp (T₀ / 2) * ((N : ℝ) * (T₀ + 2 * N)) := by ring
    _ ≤ Real.exp (T₀ / 2) * (2000 * T₀ * Real.exp N) := mul_le_mul_of_nonneg_left key hE.le
    _ = Real.exp (T₀ / 2) * Real.exp N * (2000 * T₀) := by ring

/-- **Every imaginary quadratic field with `log |d_K| ≥ 35.0131 + 2N` has class number `> N`**,
for every natural number `N`. -/
theorem classNumber_gt_general (N : ℕ) (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : finrank ℚ K = 2)
    (h : (350131 / 10000 : ℝ) + 2 * N ≤ Real.log |(NumberField.discr K : ℝ)|) :
    N < NumberField.classNumber K := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hT₀pos : (0 : ℝ) < 350131 / 10000 := by norm_num
  have hT₀T : (350131 / 10000 : ℝ) ≤ 350131 / 10000 + 2 * N := by linarith
  have hT3 : (3 : ℝ) ≤ 350131 / 10000 + 2 * N := by linarith
  refine B4.ClassNumber.classNumber_gt_of N (350131 / 10000 + 2 * N) hT3 ?_ K hK h
  have hgap : B4.GapFrom (1193 / 200000) (350131 / 10000 + 2 * N) := by
    intro q _ h3 h8 χ hre hprim hne β h0 h1 hz hl
    exact B4.Cert.zero_gap_for_h2000 q h3 h8 χ hre hprim hne β h0 h1 hz (hT₀T.trans hl)
  have hc : (0 : ℝ) < 1193 / 200000 := by norm_num
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hcT : (1193 / 200000 : ℝ) / (350131 / 10000 + 2 * N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have heAT : Real.exp 1 ≤ (1000000 : ℝ) * (350131 / 10000 + 2 * N) := by nlinarith
  have heA₀ : Real.exp 1 ≤ (1000000 : ℝ) * (350131 / 10000) := by nlinarith
  have heB₀ : Real.exp 1 ≤ 2 * ((10000 : ℕ) : ℝ) * 1000000 * (350131 / 10000) := by
    push_cast; nlinarith
  have hε := classEps_le (c := 1193 / 200000) (T₀ := 350131 / 10000) (T := 350131 / 10000 + 2 * N)
    (A := 1000000) (V := ((10000 : ℕ) : ℝ)) hc (by norm_num) (by norm_num) (by norm_num)
    heA₀ heB₀ hT₀T
  have hε₀ := B4.ClassCert.eps_lt_2000
  have hεlt : B4.classEps (1193 / 200000) (350131 / 10000 + 2 * N) 1000000 ((10000 : ℕ) : ℝ) < 1 :=
    lt_of_le_of_lt hε hε₀
  have hP := classP_le (c := 1193 / 200000) (T₀ := 350131 / 10000) (T := 350131 / 10000 + 2 * N)
    (A := 1000000) (V := ((10000 : ℕ) : ℝ)) hc.le (by norm_num) heB₀ hT₀T
  refine B4.h_bound_of_gap (c := 1193 / 200000) (T := 350131 / 10000 + 2 * N) (A := 1000000)
    (Nh := (N : ℝ)) (V := 10000) hc (by linarith) hcT heAT (by norm_num) hgap hεlt ?_
  -- the main inequality, from the certificate at `T₀` and the growth step
  have hmain := B4.ClassCert.main_2000
  have hgrowth := growth N (by norm_num : (1 : ℝ) ≤ 350131 / 10000)
  set ε₀ := B4.classEps (1193 / 200000) (350131 / 10000) 1000000 ((10000 : ℕ) : ℝ) with hε₀def
  set ε := B4.classEps (1193 / 200000) (350131 / 10000 + 2 * N) 1000000 ((10000 : ℕ) : ℝ) with hεdef
  set P₀ := B4.classP (1193 / 200000) (350131 / 10000) 1000000 ((10000 : ℕ) : ℝ) with hP₀def
  set P := B4.classP (1193 / 200000) (350131 / 10000 + 2 * N) 1000000 ((10000 : ℕ) : ℝ) with hPdef
  set E₀ := Real.exp ((350131 / 10000 : ℝ) / 2) with hE₀def
  set E := Real.exp ((350131 / 10000 + 2 * (N : ℝ)) / 2) with hEdef
  have hK₀ : 0 < (1 - ε₀) * (1193 / 200000) * Real.exp (-P₀) := by
    have : 0 < 1 - ε₀ := by linarith
    positivity
  have hKK : (1 - ε₀) * (1193 / 200000) * Real.exp (-P₀) ≤ (1 - ε) * (1193 / 200000) * Real.exp (-P) := by
    have h1 : 1 - ε₀ ≤ 1 - ε := by linarith
    have h2 : Real.exp (-P₀) ≤ Real.exp (-P) := Real.exp_le_exp.mpr (by linarith)
    have h3 : 0 ≤ 1 - ε₀ := by linarith
    have := mul_le_mul (mul_le_mul_of_nonneg_right h1 hc.le) h2 (Real.exp_pos _).le
      (by nlinarith)
    exact this
  have hTpos : (0 : ℝ) < 350131 / 10000 + 2 * N := by linarith
  have hRHS : (1 - ε₀) * (1193 / 200000) * Real.exp (-P₀) * (E / (350131 / 10000 + 2 * N)) ≤
      (1 - ε) * (1193 / 200000) * Real.exp (-P) * E / (350131 / 10000 + 2 * N) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hKK (by positivity)
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    have : 0 < (1 - ε) * (1193 / 200000) * Real.exp (-P) * E / (350131 / 10000 + 2 * ((0 : ℕ) : ℝ)) := by
      have : 0 < 1 - ε := by linarith
      have hE : 0 < E := Real.exp_pos _
      positivity
    simpa using this
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hstep : (N : ℝ) * Real.pi < (N : ℝ) / 2000 *
        ((1 - ε₀) * (1193 / 200000) * Real.exp (-P₀) * E₀ / (350131 / 10000)) := by
      have := mul_lt_mul_of_pos_left hmain (by positivity : (0 : ℝ) < (N : ℝ) / 2000)
      calc (N : ℝ) * Real.pi = (N : ℝ) / 2000 * (2000 * Real.pi) := by ring
        _ < _ := this
    have hstep2 : (N : ℝ) / 2000 *
        ((1 - ε₀) * (1193 / 200000) * Real.exp (-P₀) * E₀ / (350131 / 10000)) =
        (1 - ε₀) * (1193 / 200000) * Real.exp (-P₀) * ((N : ℝ) / 2000 * (E₀ / (350131 / 10000))) := by
      ring
    have hstep3 : (1 - ε₀) * (1193 / 200000) * Real.exp (-P₀) * ((N : ℝ) / 2000 * (E₀ / (350131 / 10000))) ≤
        (1 - ε₀) * (1193 / 200000) * Real.exp (-P₀) * (E / (350131 / 10000 + 2 * N)) :=
      mul_le_mul_of_nonneg_left hgrowth hK₀.le
    linarith

end ZInQ.ImagQuadClassNumber
