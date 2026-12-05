import ZInQKernel.Contrib.EisensteinWt2.MSBound
import ZInQKernel.Contrib.EisensteinWt2.Counting

/-!
# A nonzero single-system combination of Eisenstein coefficients is not `O(M²)` in mean square

Let `f = σ^{ψ,φ}`. For a finite set `T` of divisors of `N`, a combination
`h = Σ_{t ∈ T} c_t · f(n/t)` with some `c_t ≠ 0` does not belong to `msBound`. Let `s₀` be the least
`t` with `c_t ≠ 0`. For `m ≡ 1 (mod N)`, `h(s₀ m) = c_{s₀} f(m)` and `|f(m)| ≥ 2m − σ(m)`; a positive
proportion of such `m ∈ [X, 2X)` have `σ(m) ≤ 15m/8`, which gives `Σ_{n < 2s₀X} |h(n)|² ≫ X³`.
-/

noncomputable section

open Finset

namespace ZInQ.Contrib.EisensteinWt2

/-- `m ≡ 1 (mod N)` implies that `m` is prime to `N`. -/
theorem coprime_of_mod_eq_one_mod {N m : ℕ} (h : m % N = 1 % N) : m.Coprime N := by
  have h' : Nat.ModEq N m 1 := h
  rw [Nat.Coprime, h'.gcd_eq, Nat.gcd_one_left]

/-- `m ≡ 1 (mod N)` and `v ∣ N` give `(m : ZMod v) = 1`. -/
theorem natCast_eq_one_of_mod {N v m : ℕ} (hv : v ∣ N) (h : m % N = 1 % N) :
    (m : ZMod v) = 1 := by
  have h' : Nat.ModEq v m 1 := Nat.ModEq.of_dvd hv h
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact h'

/-- **The lower bound `|σ^{ψ,φ}(m)| ≥ 2m − σ(m)` for `m ≡ 1 (mod N)`.** -/
theorem sub_sigma_le_norm_sigmaChar {N u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hv : v ∣ N) {m : ℕ} (hm : 0 < m) (hmN : m % N = 1 % N) :
    2 * (m : ℝ) - (ArithmeticFunction.sigma 1 m : ℝ) ≤ ‖sigmaChar ψ φ m‖ := by
  have hmem : m ∈ m.divisors := Nat.mem_divisors_self m hm.ne'
  have hsplit : sigmaChar ψ φ m = ψ ((m / m : ℕ) : ZMod u) * φ (m : ZMod v) * (m : ℂ) +
      ∑ d ∈ m.divisors.erase m, ψ ((m / d : ℕ) : ZMod u) * φ (d : ZMod v) * (d : ℂ) := by
    rw [sigmaChar, ← add_sum_erase _ _ hmem]
  have hlead : ψ ((m / m : ℕ) : ZMod u) * φ (m : ZMod v) * (m : ℂ) = m := by
    rw [Nat.div_self hm, Nat.cast_one, map_one, natCast_eq_one_of_mod hv hmN, map_one, one_mul,
      one_mul]
  have hrest : ‖∑ d ∈ m.divisors.erase m, ψ ((m / d : ℕ) : ZMod u) * φ (d : ZMod v) * (d : ℂ)‖ ≤
      ∑ d ∈ m.divisors.erase m, (d : ℝ) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := DirichletCharacter.norm_le_one ψ ((m / d : ℕ) : ZMod u)
    have h2 := DirichletCharacter.norm_le_one φ (d : ZMod v)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc ‖ψ ((m / d : ℕ) : ZMod u)‖ * ‖φ (d : ZMod v)‖ * (d : ℝ) ≤ 1 * 1 * (d : ℝ) := by
          gcongr
      _ = d := by ring
  have hsigma : (ArithmeticFunction.sigma 1 m : ℝ) = m + ∑ d ∈ m.divisors.erase m, (d : ℝ) := by
    rw [ArithmeticFunction.sigma_one_apply, ← add_sum_erase _ _ hmem]
    push_cast
    ring
  rw [hsplit, hlead]
  have htri := norm_sub_norm_le (m : ℂ) (-(∑ d ∈ m.divisors.erase m,
    ψ ((m / d : ℕ) : ZMod u) * φ (d : ZMod v) * (d : ℂ)))
  rw [norm_neg, sub_neg_eq_add, Complex.norm_natCast] at htri
  linarith

/-- The value of a combination of degenerate sequences at `s₀ m`, for `m` prime to `N`. -/
theorem sum_degenSeq_apply_mul {N : ℕ} (hN : N ≠ 0) (f : ℕ → ℂ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t ∣ N) (c : ℕ → ℂ) {s₀ : ℕ} (hs₀ : s₀ ∈ T)
    (hmin : ∀ t ∈ T, c t ≠ 0 → s₀ ≤ t) {m : ℕ} (hm : m.Coprime N) :
    (∑ t ∈ T, c t • degenSeq f t) (s₀ * m) = c s₀ * f m := by
  have hs₀pos : 0 < s₀ := Nat.pos_of_ne_zero fun h => hN (Nat.eq_zero_of_zero_dvd (h ▸ hT s₀ hs₀))
  rw [Finset.sum_apply, ← add_sum_erase _ _ hs₀]
  have hmain : (c s₀ • degenSeq f s₀) (s₀ * m) = c s₀ * f m := by
    simp [degenSeq, Nat.mul_div_cancel_left _ hs₀pos]
  rw [hmain, add_eq_left]
  refine sum_eq_zero fun t ht => ?_
  obtain ⟨hts, htT⟩ := mem_erase.mp ht
  by_cases hc : c t = 0
  · simp [hc]
  · have hle := hmin t htT hc
    have hndvd : ¬ t ∣ s₀ * m := by
      intro hd
      have hcop : t.Coprime m := Nat.Coprime.coprime_dvd_left (hT t htT) hm.symm
      have hts' : t ∣ s₀ := hcop.dvd_of_dvd_mul_right hd
      exact hts (le_antisymm (Nat.le_of_dvd hs₀pos hts') hle)
    simp [degenSeq, hndvd]

/-- **A nonzero single-system combination of degenerate `σ^{ψ,φ}` is not in `msBound`.** -/
theorem coeff_eq_zero_of_mem_msBound {N u v : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hv : v ∣ N) (T : Finset ℕ) (hT : ∀ t ∈ T, t ∣ N)
    (c : ℕ → ℂ) (h : (∑ t ∈ T, c t • degenSeq (sigmaChar ψ φ) t) ∈ msBound) :
    ∀ t ∈ T, c t = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hN0 : N ≠ 0 := NeZero.ne N
  set T' := T.filter (fun t => c t ≠ 0) with hT'
  have hT'ne : T'.Nonempty := by
    obtain ⟨t, ht, hct⟩ := hne
    exact ⟨t, mem_filter.mpr ⟨ht, hct⟩⟩
  set s₀ := T'.min' hT'ne with hs₀def
  have hs₀T' : s₀ ∈ T' := min'_mem T' hT'ne
  have hs₀T : s₀ ∈ T := (mem_filter.mp hs₀T').1
  have hcs₀ : c s₀ ≠ 0 := (mem_filter.mp hs₀T').2
  have hmin : ∀ t ∈ T, c t ≠ 0 → s₀ ≤ t := fun t ht hct =>
    min'_le T' t (mem_filter.mpr ⟨ht, hct⟩)
  have hs₀pos : 0 < s₀ :=
    Nat.pos_of_ne_zero fun h0 => hN0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hT s₀ hs₀T))
  obtain ⟨C, hC⟩ := h
  obtain ⟨X₀, hX₀⟩ := exists_card_filter_ge N (Nat.pos_of_ne_zero hN0)
  set f := sigmaChar ψ φ with hf
  set hseq := ∑ t ∈ T, c t • degenSeq f t with hhseq
  set κ : ℝ := ‖c s₀‖ ^ 2 with hκ
  have hκpos : 0 < κ := by positivity
  set B : ℝ := 2048 * N * C * (s₀ : ℝ) ^ 2 / κ with hB
  set X : ℕ := max (max X₀ 1) (⌈B⌉₊ + 1) with hXdef
  have hX₀X : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hXB : B < (X : ℝ) := by
    have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have h2 : (⌈B⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  set A := (Ico X (2 * X)).filter (fun m => m % N = 1 % N ∧ 8 * ArithmeticFunction.sigma 1 m ≤ 15 * m)
    with hA
  have hcard : (X : ℝ) ≤ 8 * N * A.card := by exact_mod_cast hX₀ X hX₀X
  -- each `m ∈ A` contributes at least `κ (X/8)²`
  have hterm : ∀ m ∈ A, κ * ((X : ℝ) / 8) ^ 2 ≤ ‖hseq (s₀ * m)‖ ^ 2 := by
    intro m hm
    obtain ⟨hmI, hmN, hms⟩ := mem_filter.mp hm
    obtain ⟨hXm, hm2X⟩ := mem_Ico.mp hmI
    have hmpos : 0 < m := lt_of_lt_of_le (by omega) hXm
    rw [hhseq, sum_degenSeq_apply_mul hN0 f T hT c hs₀T hmin (coprime_of_mod_eq_one_mod hmN),
      norm_mul, mul_pow]
    have hlow := sub_sigma_le_norm_sigmaChar ψ φ hv hmpos hmN
    have hs8 : (8 : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) ≤ 15 * (m : ℝ) := by exact_mod_cast hms
    have hXm' : (X : ℝ) ≤ (m : ℝ) := by exact_mod_cast hXm
    have hfm : (X : ℝ) / 8 ≤ ‖f m‖ := by rw [hf]; linarith
    have hX8 : (0 : ℝ) ≤ (X : ℝ) / 8 := by positivity
    have := pow_le_pow_left₀ hX8 hfm 2
    exact mul_le_mul_of_nonneg_left this hκpos.le
  -- the image of `A` under `m ↦ s₀ m` lies in `[1, 2 s₀ X)`
  have hinj : Set.InjOn (fun m => s₀ * m) (A : Set ℕ) := fun x _ y _ hxy =>
    Nat.eq_of_mul_eq_mul_left hs₀pos hxy
  have hsub : A.image (fun m => s₀ * m) ⊆ Ico 1 (2 * s₀ * X) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hmI, -⟩ := mem_filter.mp hm
    obtain ⟨hXm, hm2X⟩ := mem_Ico.mp hmI
    refine mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hs₀pos.ne' (by omega)), ?_⟩
    calc s₀ * m < s₀ * (2 * X) := Nat.mul_lt_mul_of_pos_left hm2X hs₀pos
      _ = 2 * s₀ * X := by ring
  have hlower : (A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) ≤
      ∑ n ∈ Ico 1 (2 * s₀ * X), ‖hseq n‖ ^ 2 := by
    calc (A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) = ∑ m ∈ A, κ * ((X : ℝ) / 8) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ A, ‖hseq (s₀ * m)‖ ^ 2 := sum_le_sum hterm
      _ = ∑ n ∈ A.image (fun m => s₀ * m), ‖hseq n‖ ^ 2 :=
          (sum_image (f := fun n => ‖hseq n‖ ^ 2) hinj).symm
      _ ≤ ∑ n ∈ Ico 1 (2 * s₀ * X), ‖hseq n‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hupper := hC (2 * s₀ * X)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  -- combine: `κ X³ / (512 N) ≤ 4 C s₀² X²`
  have hcomb : κ * (X : ℝ) ^ 3 ≤ 2048 * N * C * (s₀ : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
    have h1 : (X : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) ≤ 8 * N * A.card * (κ * ((X : ℝ) / 8) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : (8 * N * A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) ≤
        8 * N * (C * ((2 * s₀ * X : ℕ) : ℝ) ^ 2) := by
      have := le_trans hlower hupper
      calc (8 * N * A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) =
            8 * N * ((A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2)) := by ring
        _ ≤ 8 * N * (C * ((2 * s₀ * X : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
    push_cast at h2
    nlinarith
  have hfinal : κ * (X : ℝ) ≤ 2048 * N * C * (s₀ : ℝ) ^ 2 := by
    have hX2 : (0 : ℝ) < (X : ℝ) ^ 2 := by positivity
    have : κ * (X : ℝ) * (X : ℝ) ^ 2 ≤ 2048 * N * C * (s₀ : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_right this hX2
  have hBX : B * κ = 2048 * N * C * (s₀ : ℝ) ^ 2 := by
    rw [hB]; field_simp
  have : (X : ℝ) * κ ≤ B * κ := by rw [hBX]; linarith
  have := le_of_mul_le_mul_right this hκpos
  linarith

end ZInQ.Contrib.EisensteinWt2
