import ZInQKernel.Contrib.EisensteinWt2.Weights

/-!
# Strata of functions on `(ℤ/N)²`

For `D ∣ N` and a Dirichlet character `ψ` modulo `N / D`, the function `strat N D ψ` on `ℤ/N`
vanishes off the stratum `{x : gcd(x, N) = D}` and takes the value `ψ(x / D)` on it.

* `phiSeq_strat`: the divisor sum `phiSeq` of a product of two strata is `K` times a degenerate
  `sigmaChar` sequence.
* `eq_sum_stratCoef`: the restriction of `g` to the stratum of gcd type `(D, K)` is the combination
  of products of strata with the coefficients `stratCoef`.
* `stratCoef_eq_zero_of_twist`: if `g` transforms by `χ` under the diagonal action of the units,
  only the pairs `(ψ, φ)` whose product is `χ` contribute.
* `stratCoef_eq_zero_of_support`: if `g` is supported on `{N ∣ x y}`, only the strata with
  `N ∣ D K` contribute.
-/

noncomputable section

namespace ZInQ.Contrib.EisensteinWt2

/-- The function on `ℤ/N` with value `ψ(x / D)` if `D ∣ x`, and `0` otherwise. -/
def strat (N D : ℕ) (ψ : DirichletCharacter ℂ (N / D)) (x : ZMod N) : ℂ :=
  if D ∣ x.val then ψ ((x.val / D : ℕ) : ZMod (N / D)) else 0

/-- `phiSeq N G n = Σ_{d e = N n} e G(d, e)`. -/
def phiSeq (N : ℕ) (G : ZMod N → ZMod N → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ (N * n).divisors, (((N * n) / d : ℕ) : ℂ) * G (d : ZMod N) (((N * n) / d : ℕ) : ZMod N)

/-- The coefficient of `strat N D ψ ⊗ strat N K φ` in a function `g` on `(ℤ/N)²`. -/
def stratCoef (N D K : ℕ) [NeZero N] (g : ZMod N → ZMod N → ℂ) (ψ : DirichletCharacter ℂ (N / D))
    (φ : DirichletCharacter ℂ (N / K)) : ℂ :=
  (((N / D).totient * (N / K).totient : ℕ) : ℂ)⁻¹ *
    ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y

section Lemmas

variable {N D : ℕ}

theorem strat_natCast (hD : D ∣ N) (ψ : DirichletCharacter ℂ (N / D)) (a : ℕ) :
    strat N D ψ (a : ZMod N) = if D ∣ a then ψ ((a / D : ℕ) : ZMod (N / D)) else 0 := by
  have key : a % N / D = a / D % (N / D) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hD]
    exact Nat.mod_mul_right_div_self a D (N / D)
  simp only [strat, ZMod.val_natCast, Nat.dvd_mod_iff hD, key, ZMod.natCast_mod]

theorem gcd_eq_of_isUnit (hD : D ∣ N) {a : ℕ} (ha : D ∣ a)
    (hu : IsUnit ((a / D : ℕ) : ZMod (N / D))) : Nat.gcd a N = D := by
  rw [ZMod.isUnit_iff_coprime] at hu
  calc Nat.gcd a N = Nat.gcd (D * (a / D)) (D * (N / D)) := by
        rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hD]
    _ = D * Nat.gcd (a / D) (N / D) := Nat.gcd_mul_left _ _ _
    _ = D := by rw [Nat.Coprime.gcd_eq_one hu, mul_one]

theorem isUnit_of_gcd_eq (hN : N ≠ 0) {a : ℕ} (h : Nat.gcd a N = D) :
    D ∣ a ∧ IsUnit ((a / D : ℕ) : ZMod (N / D)) := by
  refine ⟨by rw [← h]; exact Nat.gcd_dvd_left a N, ?_⟩
  rw [ZMod.isUnit_iff_coprime]
  have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hN))
  rwa [h] at this

theorem gcd_eq_of_strat_ne_zero (hD : D ∣ N) {ψ : DirichletCharacter ℂ (N / D)} {x : ZMod N}
    (h : strat N D ψ x ≠ 0) : Nat.gcd x.val N = D := by
  unfold strat at h
  by_cases hx : D ∣ x.val
  · simp only [hx, ↓reduceIte] at h
    refine gcd_eq_of_isUnit hD hx ?_
    by_contra hu
    exact h (ψ.map_nonunit hu)
  · simp [hx] at h

theorem sum_inv_mul_eq {n : ℕ} [NeZero n] (a' a : ZMod n) :
    ∑ ψ : DirichletCharacter ℂ n, ψ⁻¹ a' * ψ a =
      if IsUnit a' ∧ a' = a then (n.totient : ℂ) else 0 := by
  by_cases hu : IsUnit a'
  · obtain ⟨u, rfl⟩ := hu
    have e : ∀ ψ : DirichletCharacter ℂ n, ψ⁻¹ (u : ZMod n) = ψ (u : ZMod n)⁻¹ := by
      intro ψ
      rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    simp only [e, Units.isUnit, true_and]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit a
  · simp only [MulChar.map_nonunit _ hu, zero_mul, Finset.sum_const_zero, hu, false_and,
      ↓reduceIte]

variable [NeZero N]

theorem strat_units_mul (hD : D ∣ N) (ψ : DirichletCharacter ℂ (N / D)) (δ : (ZMod N)ˣ)
    (x : ZMod N) :
    strat N D ψ ((δ : ZMod N) * x) =
      DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ δ * strat N D ψ x := by
  have hδ : Nat.Coprime D (δ : ZMod N).val :=
    ((ZMod.val_coe_unit_coprime δ).coprime_dvd_right hD).symm
  have e : (δ : ZMod N) * x = (((δ : ZMod N).val * x.val : ℕ) : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [e, strat_natCast hD, DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.cast_eq_val, strat]
  by_cases hx : D ∣ x.val
  · simp only [hδ.dvd_mul_left, hx, ↓reduceIte, Nat.mul_div_assoc _ hx, Nat.cast_mul, map_mul]
  · simp only [hδ.dvd_mul_left, hx, ↓reduceIte, mul_zero]

theorem sum_strat_inv_mul_strat (hD : D ∣ N) [NeZero (N / D)] (x' x : ZMod N) :
    ∑ ψ : DirichletCharacter ℂ (N / D), strat N D ψ⁻¹ x' * strat N D ψ x =
      if x' = x ∧ Nat.gcd x.val N = D then ((N / D).totient : ℂ) else 0 := by
  have hN : N ≠ 0 := NeZero.ne N
  by_cases hx' : D ∣ x'.val
  · by_cases hx : D ∣ x.val
    · simp only [strat, hx', hx, ↓reduceIte]
      rw [sum_inv_mul_eq]
      have hiff : (IsUnit ((x'.val / D : ℕ) : ZMod (N / D)) ∧
          ((x'.val / D : ℕ) : ZMod (N / D)) = ((x.val / D : ℕ) : ZMod (N / D))) ↔
          (x' = x ∧ Nat.gcd x.val N = D) := by
        constructor
        · rintro ⟨hu, he⟩
          have hlt : ∀ z : ZMod N, z.val / D < N / D := fun z =>
            Nat.div_lt_div_of_lt_of_dvd hD (ZMod.val_lt z)
          have hq : x'.val / D = x.val / D := by
            have := congrArg ZMod.val he
            rwa [ZMod.val_cast_of_lt (hlt x'), ZMod.val_cast_of_lt (hlt x)] at this
          have hv : x' = x := ZMod.val_injective N ((Nat.div_left_inj hx' hx).mp hq)
          subst hv
          exact ⟨rfl, gcd_eq_of_isUnit hD hx hu⟩
        · rintro ⟨rfl, hg⟩
          exact ⟨(isUnit_of_gcd_eq hN hg).2, rfl⟩
      simp only [hiff]
    · have hc : ¬ (x' = x ∧ Nat.gcd x.val N = D) := fun hc =>
        hx (by rw [← hc.2]; exact Nat.gcd_dvd_left _ _)
      simp only [strat, hx, hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · have hc : ¬ (x' = x ∧ Nat.gcd x.val N = D) := fun hc =>
      hx' (by rw [hc.1, ← hc.2]; exact Nat.gcd_dvd_left _ _)
    simp only [strat, hx', hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]

theorem sum_strat_mul_coef (hD : D ∣ N) [NeZero (N / D)] (h : ZMod N → ℂ) (x : ZMod N) :
    ∑ ψ : DirichletCharacter ℂ (N / D),
        ((N / D).totient : ℂ)⁻¹ * (∑ x' : ZMod N, strat N D ψ⁻¹ x' * h x') * strat N D ψ x =
      if Nat.gcd x.val N = D then h x else 0 := by
  have hT : ((N / D).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  calc ∑ ψ : DirichletCharacter ℂ (N / D),
        ((N / D).totient : ℂ)⁻¹ * (∑ x' : ZMod N, strat N D ψ⁻¹ x' * h x') * strat N D ψ x
      = ((N / D).totient : ℂ)⁻¹ * ∑ x' : ZMod N, h x' *
          ∑ ψ : DirichletCharacter ℂ (N / D), strat N D ψ⁻¹ x' * strat N D ψ x := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun ψ _ => ?_
        ring
    _ = ((N / D).totient : ℂ)⁻¹ * ∑ x' : ZMod N, h x' *
          (if x' = x ∧ Nat.gcd x.val N = D then ((N / D).totient : ℂ) else 0) := by
        simp only [sum_strat_inv_mul_strat hD]
    _ = if Nat.gcd x.val N = D then h x else 0 := by
        by_cases hx : Nat.gcd x.val N = D
        · simp only [hx, and_true, mul_ite, mul_zero, Fintype.sum_ite_eq', ↓reduceIte]
          field_simp
        · simp only [hx, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]

end Lemmas

theorem sigmaChar_eq_sum_div {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (n : ℕ) :
    sigmaChar ψ φ n =
      ∑ d ∈ n.divisors, ψ (d : ZMod u) * φ ((n / d : ℕ) : ZMod v) * ((n / d : ℕ) : ℂ) := by
  rw [sigmaChar, ← Nat.sum_div_divisors n
    (fun m => ψ ((n / m : ℕ) : ZMod u) * φ (m : ZMod v) * (m : ℂ))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Nat.mem_divisors.mp hd
  rw [Nat.div_div_self hd'.1 hd'.2]

/-- Reindexing a divisor sum along `d' ↦ D d'` when the summand vanishes off the image. -/
theorem sum_divisors_eq_of_vanish {a b D : ℕ} (F : ℕ → ℂ) (hD : 0 < D)
    (hsub : ∀ d' ∈ b.divisors, D * d' ∈ a.divisors)
    (hvan : ∀ d ∈ a.divisors, F d ≠ 0 → ∃ d' ∈ b.divisors, d = D * d') :
    ∑ d ∈ a.divisors, F d = ∑ d' ∈ b.divisors, F (D * d') := by
  rw [← Finset.sum_image (f := F) (g := (D * ·))
    fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hD hxy]
  symm
  refine Finset.sum_subset (fun d hd => ?_) (fun d hd hnot => ?_)
  · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    exact hsub d' hd'
  · by_contra hF
    obtain ⟨d', hd', rfl⟩ := hvan d hd hF
    exact hnot (Finset.mem_image.mpr ⟨d', hd', rfl⟩)

theorem phiSeq_strat {N D K : ℕ} [NeZero N] (hD : D ∣ N) (hK : K ∣ N) (hDK : N ∣ D * K)
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K)) (n : ℕ) :
    phiSeq N (fun x y => strat N D ψ x * strat N K φ y) n =
      (K : ℂ) * degenSeq (sigmaChar ψ φ) (D * K / N) n := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD hN
  have hK0 : 0 < K := Nat.pos_of_dvd_of_pos hK hN
  obtain ⟨m, hm⟩ := hDK
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm
      exact absurd hm (Nat.mul_pos hD0 hK0).ne'
    · exact h0
  have key : ∀ d, d ∣ N * n → D ∣ d → K ∣ N * n / d → m * (d / D * (N * n / d / K)) = n := by
    intro d hd hDd hKd
    apply Nat.eq_of_mul_eq_mul_left hN
    calc N * (m * (d / D * (N * n / d / K))) = (N * m) * (d / D * (N * n / d / K)) := by ring
      _ = (D * (d / D)) * (K * (N * n / d / K)) := by rw [← hm]; ring
      _ = N * n := by rw [Nat.mul_div_cancel' hDd, Nat.mul_div_cancel' hKd, Nat.mul_div_cancel' hd]
  rw [hm, Nat.mul_div_cancel_left m hN]
  simp only [phiSeq, degenSeq, strat_natCast hD, strat_natCast hK]
  by_cases hmn : m ∣ n
  · obtain ⟨n', rfl⟩ := hmn
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n' hm0]
    have hNn : N * (m * n') = D * (K * n') := by rw [← mul_assoc, ← hm, mul_assoc]
    refine (sum_divisors_eq_of_vanish (b := n') _ hD0 ?_ ?_).trans ?_
    · intro d' hd'
      rw [Nat.mem_divisors] at hd' ⊢
      refine ⟨?_, mul_ne_zero hN.ne' (mul_ne_zero hm0.ne' hd'.2)⟩
      rw [hNn]
      exact Nat.mul_dvd_mul_left D (Dvd.dvd.mul_left hd'.1 K)
    · intro d hd hF
      rw [Nat.mem_divisors] at hd
      have hDd : D ∣ d := by
        by_contra hc
        apply hF
        simp only [hc, ↓reduceIte, zero_mul, mul_zero]
      have hKd : K ∣ N * (m * n') / d := by
        by_contra hc
        apply hF
        simp only [hc, ↓reduceIte, mul_zero]
      have h2 : d / D * (N * (m * n') / d / K) = n' :=
        Nat.eq_of_mul_eq_mul_left hm0 (key d hd.1 hDd hKd)
      refine ⟨d / D, Nat.mem_divisors.mpr ⟨Dvd.intro _ h2, ?_⟩, (Nat.mul_div_cancel' hDd).symm⟩
      rintro rfl
      exact hd.2 (by rw [mul_zero, mul_zero])
    · rw [sigmaChar_eq_sum_div ψ φ n', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' hd' => ?_
      have hd'n : d' ∣ n' := Nat.dvd_of_mem_divisors hd'
      have e1 : N * (m * n') / (D * d') = K * (n' / d') := by
        rw [hNn, Nat.mul_div_mul_left _ _ hD0, Nat.mul_div_assoc _ hd'n]
      simp only [e1, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hD0,
        Nat.mul_div_cancel_left _ hK0]
      rw [Nat.cast_mul]
      ring
  · simp only [hmn, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Nat.mem_divisors] at hd
    by_cases hDd : D ∣ d
    · by_cases hKd : K ∣ N * n / d
      · exact absurd (Dvd.intro _ (key d hd.1 hDd hKd)) hmn
      · simp only [hKd, ↓reduceIte, mul_zero]
    · simp only [hDd, ↓reduceIte, zero_mul, mul_zero]

theorem eq_sum_stratCoef {N D K : ℕ} [NeZero N] (hD : D ∣ N) (hK : K ∣ N) [NeZero (N / D)]
    [NeZero (N / K)] (g : ZMod N → ZMod N → ℂ) (x y : ZMod N) :
    (if Nat.gcd x.val N = D ∧ Nat.gcd y.val N = K then g x y else 0) =
      ∑ ψ : DirichletCharacter ℂ (N / D), ∑ φ : DirichletCharacter ℂ (N / K),
        stratCoef N D K g ψ φ * (strat N D ψ x * strat N K φ y) := by
  have step : ∀ ψ : DirichletCharacter ℂ (N / D),
      ∑ φ : DirichletCharacter ℂ (N / K), stratCoef N D K g ψ φ * (strat N D ψ x * strat N K φ y) =
        ((N / D).totient : ℂ)⁻¹ * (∑ x' : ZMod N, strat N D ψ⁻¹ x' *
          ∑ φ : DirichletCharacter ℂ (N / K), ((N / K).totient : ℂ)⁻¹ *
            (∑ y' : ZMod N, strat N K φ⁻¹ y' * g x' y') * strat N K φ y) * strat N D ψ x := by
    intro ψ
    simp only [stratCoef, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun φ _ =>
      Finset.sum_congr rfl fun y' _ => ?_
    push_cast
    ring
  simp only [step, sum_strat_mul_coef hD, sum_strat_mul_coef hK]
  by_cases hx : Nat.gcd x.val N = D <;> by_cases hy : Nat.gcd y.val N = K <;> simp [hx, hy]

theorem mulChar_apply_mul_inv_apply {n : ℕ} (χ : DirichletCharacter ℂ n) (δ : (ZMod n)ˣ) :
    χ δ * χ⁻¹ δ = 1 := by
  rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]

theorem stratSum_units {N D K : ℕ} [NeZero N] (hD : D ∣ N) (hK : K ∣ N)
    (χ : DirichletCharacter ℂ N) (g : ZMod N → ZMod N → ℂ)
    (hg : ∀ δ : (ZMod N)ˣ, ∀ x y, g (δ * x) (δ * y) = χ δ * g x y)
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K)) (δ : (ZMod N)ˣ) :
    ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y =
      (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ)⁻¹ δ *
        (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ)⁻¹ δ * χ δ *
          ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y := by
  have e : ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ (δ * x) * strat N K φ⁻¹ (δ * y) *
        g (δ * x) (δ * y) =
      ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y := by
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (Equiv.sum_comp (Units.mulLeft δ)
      (fun x => ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y))
    exact Equiv.sum_comp (Units.mulLeft δ)
      (fun y => strat N D ψ⁻¹ (δ * x) * strat N K φ⁻¹ y * g (δ * x) y)
  conv_lhs => rw [← e]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [strat_units_mul hD, strat_units_mul hK, hg, map_inv, map_inv]
  ring

theorem stratCoef_eq_zero_of_twist {N D K : ℕ} [NeZero N] (hD : D ∣ N) (hK : K ∣ N)
    [NeZero (N / D)] [NeZero (N / K)] (χ : DirichletCharacter ℂ N) (g : ZMod N → ZMod N → ℂ)
    (hg : ∀ δ : (ZMod N)ˣ, ∀ x y, g (δ * x) (δ * y) = χ δ * g x y)
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K))
    (h : DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ *
      DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ ≠ χ) :
    stratCoef N D K g ψ φ = 0 := by
  have hS : ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y = 0 := by
    by_contra hne
    apply h
    refine MulChar.ext fun δ => mul_right_cancel₀ hne ?_
    have e := stratSum_units hD hK χ g hg ψ φ δ
    calc (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ *
          DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ) δ *
          ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y
        = (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ δ *
            (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ)⁻¹ δ) *
          (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ δ *
            (DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ)⁻¹ δ) * χ δ *
          ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y := by
          conv_lhs => rw [e]
          rw [MulChar.mul_apply]
          ring
      _ = χ δ * ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y := by
          rw [mulChar_apply_mul_inv_apply, mulChar_apply_mul_inv_apply, one_mul, one_mul]
  simp only [stratCoef, hS, mul_zero]

theorem stratCoef_eq_zero_of_support {N D K : ℕ} [NeZero N] (hD : D ∣ N) (hK : K ∣ N)
    (g : ZMod N → ZMod N → ℂ) (hg : ∀ x y, g x y ≠ 0 → N ∣ x.val * y.val)
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K)) (h : ¬ N ∣ D * K) :
    stratCoef N D K g ψ φ = 0 := by
  have hS : ∑ x : ZMod N, ∑ y : ZMod N, strat N D ψ⁻¹ x * strat N K φ⁻¹ y * g x y = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_contra hne
    obtain ⟨h12, h3⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h12
    have hx := gcd_eq_of_strat_ne_zero hD h1
    have hy := gcd_eq_of_strat_ne_zero hK h2
    have := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (hg x y h3)
    rw [Nat.gcd_comm N x.val, Nat.gcd_comm N y.val, hx, hy] at this
    exact h this
  simp only [stratCoef, hS, mul_zero]

end ZInQ.Contrib.EisensteinWt2
