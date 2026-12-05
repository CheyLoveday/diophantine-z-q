import ZInQKernel.Contrib.EisensteinWt2.Defs

/-!
# The `q`-expansion of `wpTorsion` and boundedness at `i∞`

For `N ≠ 0`, `v = (a, b) ∈ ℤ²` and `q_N = exp(2πiτ/N)` we prove

  `wpTorsion N v τ = wpConst N v + ∑_{r ≥ 1} wpCoeff N v r * q_N ^ r`,

and deduce that `wpTorsion N v` is bounded at `i∞`.
-/

noncomputable section

open UpperHalfPlane Complex

namespace ZInQ.Contrib.EisensteinWt2

/-- The constant term of the `q`-expansion of `wpTorsion N v`. -/
def wpConst (N : ℕ) (v : Fin 2 → ℤ) : ℂ :=
  -(Real.pi : ℂ) ^ 2 / 3 + if (N : ℤ) ∣ v 0 then ∑' n : ℤ, 1 / ((v 1 : ℂ) / N + n) ^ 2 else 0

/-- The `r`-th coefficient (`r ≥ 1`) of the `q`-expansion of `wpTorsion N v`. -/
def wpCoeff (N : ℕ) (v : Fin 2 → ℤ) (r : ℕ) : ℂ :=
  -4 * (Real.pi : ℂ) ^ 2 * ∑ d ∈ r.divisors, ((r / d : ℕ) : ℂ) *
    ((if ((d : ℤ) : ZMod N) = ((v 0 : ℤ) : ZMod N) then
        Complex.exp (2 * Real.pi * Complex.I * ((v 1 : ℂ) * ((r / d : ℕ) : ℂ)) / N) else 0) +
     (if ((d : ℤ) : ZMod N) = -((v 0 : ℤ) : ZMod N) then
        Complex.exp (-(2 * Real.pi * Complex.I * ((v 1 : ℂ) * ((r / d : ℕ) : ℂ))) / N) else 0) -
     (if (N : ℤ) ∣ (d : ℤ) then 2 else 0))

/-- The row sum `∑ₙ 1/(w + n)²`. -/
def rowSum (w : ℂ) : ℂ := ∑' n : ℤ, 1 / (w + n) ^ 2

theorem summable_rowSum (w : ℂ) : Summable (fun n : ℤ => 1 / (w + n) ^ 2) := by
  have h := EisensteinSeries.linear_right_summable w 1 (k := 2) le_rfl
  refine h.congr (fun n => ?_)
  simp [one_div]

theorem hasSum_rowSum (w : ℂ) : HasSum (fun n : ℤ => 1 / (w + n) ^ 2) (rowSum w) :=
  (summable_rowSum w).hasSum

theorem rowSum_neg (w : ℂ) : rowSum (-w) = rowSum w := by
  unfold rowSum
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => 1 / (w + n) ^ 2)]
  congr 1
  funext n
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring

theorem norm_qN_lt_one {N : ℕ} (hN : N ≠ 0) (τ : ℍ) :
    ‖cexp (2 * Real.pi * Complex.I * τ / N)‖ < 1 := by
  have hpos : 0 < ((τ : ℂ) / N).im := by
    rw [div_natCast_im]
    exact div_pos τ.im_pos (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have := UpperHalfPlane.norm_exp_two_pi_I_lt_one (UpperHalfPlane.mk ((τ : ℂ) / N) hpos)
  simpa [mul_div_assoc] using this

/-- Lipschitz summation for `w = (dτ + c)/N` with `d ≥ 1`. -/
theorem hasSum_rowSum_pnat {N : ℕ} (hN : N ≠ 0) (τ : ℍ) (c : ℤ) (d : ℕ+) :
    HasSum (fun k : ℕ+ => -4 * (Real.pi : ℂ) ^ 2 * (((k : ℕ) : ℂ) *
        (cexp (2 * Real.pi * Complex.I * ((c : ℂ) * ((k : ℕ) : ℂ)) / N) *
          cexp (2 * Real.pi * Complex.I * τ / N) ^ ((d : ℕ) * (k : ℕ)))))
      (rowSum ((((d : ℕ) : ℂ) * τ + c) / N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set w : ℂ := (((d : ℕ) : ℂ) * τ + c) / N with hw
  have him : 0 < w.im := by
    rw [hw, div_natCast_im]
    have : ((((d : ℕ) : ℂ) * τ + c)).im = ((d : ℕ) : ℝ) * τ.im := by simp
    rw [this]
    exact div_pos (mul_pos (by exact_mod_cast d.pos) τ.im_pos) hN'
  set W : ℍ := UpperHalfPlane.mk w him with hWdef
  have hW : (W : ℂ) = w := rfl
  have hL := EisensteinSeries.qExpansion_identity_pnat (k := 1) le_rfl W
  have hX : ‖cexp (2 * Real.pi * Complex.I * (W : ℂ))‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one W
  have hS : Summable (fun k : ℕ+ =>
      ((k : ℕ) : ℂ) ^ 1 * cexp (2 * Real.pi * Complex.I * (W : ℂ)) ^ (k : ℕ)) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hX).summable
    have h2 := h1.comp_injective PNat.coe_injective
    refine h2.congr (fun k => ?_)
    simp
  have hE : ∀ k : ℕ+, cexp (2 * Real.pi * Complex.I * (W : ℂ)) ^ (k : ℕ) =
      cexp (2 * Real.pi * Complex.I * ((c : ℂ) * ((k : ℕ) : ℂ)) / N) *
        cexp (2 * Real.pi * Complex.I * τ / N) ^ ((d : ℕ) * (k : ℕ)) := by
    intro k
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [hW, hw]
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    push_cast
    field_simp
    ring
  have e2 : ((-2 * (Real.pi : ℂ) * Complex.I) ^ (1 + 1) / ((Nat.factorial 1 : ℕ) : ℂ)) =
      -4 * (Real.pi : ℂ) ^ 2 := by
    have h4 : (-2 * (Real.pi : ℂ) * Complex.I) ^ (1 + 1) = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    rw [h4, Complex.I_sq]
    simp only [Nat.factorial_one, Nat.cast_one, div_one]
    ring
  rw [e2, hW] at hL
  have hval : rowSum w = -4 * (Real.pi : ℂ) ^ 2 *
      ∑' k : ℕ+, ((k : ℕ) : ℂ) ^ 1 * cexp (2 * Real.pi * Complex.I * (W : ℂ)) ^ (k : ℕ) := by
    rw [hW, ← hL]
    rfl
  rw [hval]
  have h3 := hS.hasSum.mul_left (-4 * (Real.pi : ℂ) ^ 2)
  convert h3 using 1
  funext k
  rw [hE k, pow_one]

/-- Reindexing a sum over an arithmetic progression `a - Nℤ` by the positive and the
negative residues. -/
theorem hasSum_comp_affine {N : ℕ} (hN : N ≠ 0) (a : ℤ) (φ : ℤ → ℂ) {S₁ S₂ : ℂ}
    (h₁ : HasSum (fun d : ℕ+ =>
      if (((d : ℕ) : ℤ) : ZMod N) = (a : ZMod N) then φ ((d : ℕ) : ℤ) else 0) S₁)
    (h₂ : HasSum (fun d : ℕ+ =>
      if (((d : ℕ) : ℤ) : ZMod N) = -(a : ZMod N) then φ (-((d : ℕ) : ℤ)) else 0) S₂) :
    HasSum (fun m : ℤ => φ (a - N * m)) (S₁ + (if (N : ℤ) ∣ a then φ 0 else 0) + S₂) := by
  let ψ : ℤ → ℂ := fun t => if (t : ZMod N) = (a : ZMod N) then φ t else 0
  have hψ : HasSum ψ (S₁ + ψ 0 + S₂) := by
    apply HasSum.of_add_one_of_neg_add_one
    · have := (Equiv.pnatEquivNat.symm.hasSum_iff).mpr h₁
      convert this using 1
      funext n
      simp only [ψ, Function.comp_apply, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe,
        Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    · have := (Equiv.pnatEquivNat.symm.hasSum_iff).mpr h₂
      convert this using 1
      funext n
      simp only [ψ, Function.comp_apply, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe,
        Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Int.cast_neg, neg_eq_iff_eq_neg]
  have h0 : ψ 0 = if (N : ℤ) ∣ a then φ 0 else 0 := by
    have hiff : ((0 : ℤ) : ZMod N) = (a : ZMod N) ↔ (N : ℤ) ∣ a := by
      rw [Int.cast_zero, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [ψ, hiff]
  rw [← h0]
  have hinj : Function.Injective (fun m : ℤ => a - N * m) := by
    intro m m' h
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
    simp only at h
    exact mul_left_cancel₀ hN' (by linarith)
  have hrange : ∀ t ∉ Set.range (fun m : ℤ => a - N * m), ψ t = 0 := by
    intro t ht
    simp only [ψ]
    split_ifs with h
    · exfalso
      apply ht
      obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub t a N).mp h
      exact ⟨m, by simp only; linarith⟩
    · rfl
  have := (hinj.hasSum_iff hrange).mpr hψ
  convert this using 1
  funext m
  simp only [ψ, Function.comp_apply]
  split_ifs with h
  · rfl
  · exact (h (by push_cast; simp)).elim

/-- Regrouping a summable family on `ℕ+ × ℕ+` along `r = d * k`. -/
theorem hasSum_divisorsAntidiagonal {F : ℕ → ℕ → ℂ} {S : ℂ}
    (h : HasSum (fun p : ℕ+ × ℕ+ => F p.1 p.2) S) :
    HasSum (fun r : ℕ+ => ∑ x ∈ (r : ℕ).divisorsAntidiagonal, F x.1 x.2) S := by
  have h' := (sigmaAntidiagonalEquivProd.hasSum_iff).mpr h
  refine h'.sigma (fun r => ?_)
  have h2 := hasSum_fintype (fun c : (r : ℕ).divisorsAntidiagonal => F c.1.1 c.1.2)
  rw [Finset.sum_coe_sort (r : ℕ).divisorsAntidiagonal (fun x => F x.1 x.2)] at h2
  exact h2

theorem norm_cexp_two_pi_I_int_mul (N : ℕ) (c : ℤ) (k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (k : ℂ)) / N)‖ = 1 := by
  have : (2 * Real.pi * Complex.I * ((c : ℂ) * (k : ℂ)) / N) =
      ((2 * Real.pi * c * k / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_cexp_neg_two_pi_I_int_mul (N : ℕ) (c : ℤ) (k : ℕ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * ((c : ℂ) * (k : ℂ))) / N)‖ = 1 := by
  have : (-(2 * Real.pi * Complex.I * ((c : ℂ) * (k : ℂ))) / N) =
      ((-(2 * Real.pi * c * k / N) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_neg_four_pi_sq : ‖(-4 * (Real.pi : ℂ) ^ 2)‖ = 4 * Real.pi ^ 2 := by
  simp [abs_of_pos Real.pi_pos]

/-- One residue-class piece of the double series, indexed by `(d, k)`. -/
def piece (N : ℕ) (τ : ℍ) (s : ZMod N) (c : ℤ) (d k : ℕ) : ℂ :=
  if ((d : ℤ) : ZMod N) = s then -4 * (Real.pi : ℂ) ^ 2 * ((k : ℂ) *
    (Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (k : ℂ)) / N) *
      Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ (d * k))) else 0

theorem summable_piece {N : ℕ} (hN : N ≠ 0) (τ : ℍ) (s : ZMod N) (c : ℤ) :
    Summable (fun p : ℕ+ × ℕ+ => piece N τ s c p.1 p.2) := by
  have hρ : ‖‖Complex.exp (2 * Real.pi * Complex.I * τ / N)‖‖ < 1 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_qN_lt_one hN τ
  have hs := (summable_prod_mul_pow (𝕜 := ℝ) 1 hρ).mul_left (4 * Real.pi ^ 2)
  refine Summable.of_norm_bounded hs (fun p => ?_)
  unfold piece
  split_ifs
  · rw [norm_mul, norm_neg_four_pi_sq, norm_mul, norm_mul, norm_cexp_two_pi_I_int_mul, norm_pow,
      Complex.norm_natCast, one_mul, pow_one]
  · simp only [norm_zero]; positivity

theorem hasSum_piece_rows {N : ℕ} (hN : N ≠ 0) (τ : ℍ) (s : ZMod N) (c : ℤ) :
    HasSum (fun d : ℕ+ => if (((d : ℕ) : ℤ) : ZMod N) = s then
        rowSum ((((d : ℕ) : ℂ) * τ + c) / N) else 0)
      (∑' p : ℕ+ × ℕ+, piece N τ s c p.1 p.2) := by
  refine (summable_piece hN τ s c).hasSum.prod_fiberwise (fun d => ?_)
  simp only [piece]
  split_ifs
  · exact hasSum_rowSum_pnat hN τ c d
  · exact hasSum_zero

/-- The summand of the double series, indexed by `(d, k)`. -/
def wpTerm (N : ℕ) (v : Fin 2 → ℤ) (τ : ℍ) (d k : ℕ) : ℂ :=
  -4 * (Real.pi : ℂ) ^ 2 * ((k : ℂ) *
    ((if ((d : ℤ) : ZMod N) = ((v 0 : ℤ) : ZMod N) then
        Complex.exp (2 * Real.pi * Complex.I * ((v 1 : ℂ) * (k : ℂ)) / N) else 0) +
     (if ((d : ℤ) : ZMod N) = -((v 0 : ℤ) : ZMod N) then
        Complex.exp (-(2 * Real.pi * Complex.I * ((v 1 : ℂ) * (k : ℂ))) / N) else 0) -
     (if (N : ℤ) ∣ (d : ℤ) then 2 else 0))) *
    Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ (d * k)

theorem sum_divisorsAntidiagonal_wpTerm (N : ℕ) (v : Fin 2 → ℤ) (τ : ℍ) (r : ℕ) :
    ∑ x ∈ r.divisorsAntidiagonal, wpTerm N v τ x.1 x.2 =
      wpCoeff N v r * Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r := by
  rw [Nat.sum_divisorsAntidiagonal (fun d k => wpTerm N v τ d k), wpCoeff, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [wpTerm, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

theorem wpTerm_eq (N : ℕ) (v : Fin 2 → ℤ) (τ : ℍ) (d k : ℕ) :
    wpTerm N v τ d k = piece N τ ((v 0 : ℤ) : ZMod N) (v 1) d k +
      piece N τ (-((v 0 : ℤ) : ZMod N)) (-v 1) d k - 2 * piece N τ ((0 : ℤ) : ZMod N) 0 d k := by
  have hdvd : (N : ℤ) ∣ (d : ℤ) ↔ ((d : ℤ) : ZMod N) = ((0 : ℤ) : ZMod N) := by
    rw [Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e2 : Complex.exp (-(2 * Real.pi * Complex.I * ((v 1 : ℂ) * (k : ℂ))) / N) =
      Complex.exp (2 * Real.pi * Complex.I * (((-v 1 : ℤ) : ℂ) * (k : ℂ)) / N) := by
    congr 1; push_cast; ring
  have e3 : Complex.exp (2 * Real.pi * Complex.I * (((0 : ℤ) : ℂ) * (k : ℂ)) / N) = 1 := by
    simp
  simp only [wpTerm, piece, hdvd, e2, e3]
  split_ifs <;> ring

theorem rowSum_zero : rowSum 0 = (Real.pi : ℂ) ^ 2 / 3 := by
  have h1 : HasSum (fun n : ℕ => 1 / ((n : ℂ)) ^ 2) ((Real.pi : ℂ) ^ 2 / 6) := by
    have := (Complex.hasSum_ofReal).mpr hasSum_zeta_two
    push_cast at this
    exact this
  have h2 : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ 2) ((Real.pi : ℂ) ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr h1
    simpa using this
  have h3 : HasSum (fun n : ℤ => 1 / ((0 : ℂ) + n) ^ 2)
      ((Real.pi : ℂ) ^ 2 / 6 + 1 / ((0 : ℂ) + ((0 : ℤ) : ℂ)) ^ 2 + (Real.pi : ℂ) ^ 2 / 6) := by
    apply HasSum.of_add_one_of_neg_add_one
    · simpa using h2
    · convert h2 using 1
      funext n
      push_cast
      ring
  have h0 : (1 : ℂ) / ((0 : ℂ) + ((0 : ℤ) : ℂ)) ^ 2 = 0 := by simp
  rw [rowSum, h3.tsum_eq, h0]
  ring

theorem hasSum_rows {N : ℕ} (hN : N ≠ 0) (v : Fin 2 → ℤ) (τ : ℍ) :
    HasSum (fun m : ℤ => rowSum ((((v 0 - N * m : ℤ) : ℂ) * τ + v 1) / N) -
      rowSum ((m : ℂ) * τ)) (wpTorsion N v τ) := by
  have h2 := ((finTwoArrowEquiv ℤ).symm.hasSum_iff).mpr (hasSum_wpTorsion N v τ)
  refine h2.prod_fiberwise (fun m => ?_)
  have hA := ((Equiv.neg ℤ).hasSum_iff).mpr
    (hasSum_rowSum ((((v 0 - N * m : ℤ) : ℂ) * τ + v 1) / N))
  have hB := hasSum_rowSum ((m : ℂ) * τ)
  convert hA.sub hB using 1
  funext n
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have key : ((v 0 : ℂ) * τ + v 1) / N - ((m : ℂ) * τ + n) =
      (((v 0 : ℂ) - N * m) * τ + v 1) / N + -(n : ℂ) := by
    field_simp; ring
  simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, torsionPoint, latticePt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.neg_apply, Int.cast_neg,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [key]

theorem hasSum_wpTerm {N : ℕ} (hN : N ≠ 0) (v : Fin 2 → ℤ) (τ : ℍ) :
    HasSum (fun p : ℕ+ × ℕ+ => wpTerm N v τ p.1 p.2) (wpTorsion N v τ - wpConst N v) := by
  have hS₁ := hasSum_piece_rows hN τ ((v 0 : ℤ) : ZMod N) (v 1)
  have hS₂ := hasSum_piece_rows hN τ (-((v 0 : ℤ) : ZMod N)) (-v 1)
  have hS₃ := hasSum_piece_rows hN τ ((0 : ℤ) : ZMod N) 0
  set S₁ := ∑' p : ℕ+ × ℕ+, piece N τ ((v 0 : ℤ) : ZMod N) (v 1) p.1 p.2
  set S₂ := ∑' p : ℕ+ × ℕ+, piece N τ (-((v 0 : ℤ) : ZMod N)) (-v 1) p.1 p.2
  set S₃ := ∑' p : ℕ+ × ℕ+, piece N τ ((0 : ℤ) : ZMod N) 0 p.1 p.2
  let φA : ℤ → ℂ := fun t => rowSum (((t : ℂ) * τ + v 1) / N)
  let φB : ℤ → ℂ := fun t => rowSum (((t : ℂ) * τ + ((0 : ℤ) : ℂ)) / N)
  have hA := hasSum_comp_affine hN (v 0) φA (S₁ := S₁) (S₂ := S₂) ?_ ?_
  rotate_left
  · convert hS₁ using 1
  · convert hS₂ using 1
    funext d
    simp only [φA]
    congr 1
    rw [← rowSum_neg]
    congr 1
    push_cast
    ring
  have hB := hasSum_comp_affine hN 0 φB (S₁ := S₃) (S₂ := S₃) ?_ ?_
  rotate_left
  · convert hS₃ using 1
  · convert hS₃ using 1
    funext d
    simp only [φB, Int.cast_zero, neg_zero]
    congr 1
    rw [← rowSum_neg]
    congr 1
    push_cast
    ring
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have heq : wpTorsion N v τ = (S₁ + (if (N : ℤ) ∣ v 0 then φA 0 else 0) + S₂) -
      (S₃ + (if (N : ℤ) ∣ 0 then φB 0 else 0) + S₃) := by
    refine (hasSum_rows hN v τ).unique ?_
    convert hA.sub hB using 1
    funext m
    simp only [φA, φB]
    congr 1
    rw [← rowSum_neg]
    congr 1
    push_cast
    field_simp
    ring
  have hA0 : φA 0 = ∑' n : ℤ, 1 / ((v 1 : ℂ) / N + n) ^ 2 := by simp [φA, rowSum]
  have hB0 : φB 0 = (Real.pi : ℂ) ^ 2 / 3 := by
    have : φB 0 = rowSum 0 := by simp [φB]
    rw [this, rowSum_zero]
  have hval : wpTorsion N v τ - wpConst N v = S₁ + S₂ - 2 * S₃ := by
    rw [heq, wpConst, hA0, hB0]
    simp only [dvd_zero, ↓reduceIte]
    ring
  rw [hval]
  have hG := (((summable_piece hN τ ((v 0 : ℤ) : ZMod N) (v 1)).hasSum.add
    (summable_piece hN τ (-((v 0 : ℤ) : ZMod N)) (-v 1)).hasSum).sub
    ((summable_piece hN τ ((0 : ℤ) : ZMod N) 0).hasSum.mul_left 2))
  convert hG using 1
  funext p
  exact wpTerm_eq N v τ p.1 p.2

theorem hasSum_wpTorsion_qExpansion {N : ℕ} (hN : N ≠ 0) (v : Fin 2 → ℤ)
    (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1)) (τ : ℍ) :
    HasSum (fun r : ℕ => (if r = 0 then wpConst N v else wpCoeff N v r) *
      Complex.exp (2 * Real.pi * Complex.I * τ / N) ^ r) (wpTorsion N v τ) := by
  have _ := hv
  have h1 := hasSum_divisorsAntidiagonal (hasSum_wpTerm hN v τ)
  simp only [sum_divisorsAntidiagonal_wpTerm] at h1
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, pow_zero,
    mul_one]
  have h2 := (Equiv.pnatEquivNat.symm.hasSum_iff).mpr h1
  convert h2 using 1
  funext n
  simp [Nat.succPNat_coe]

theorem norm_chi_le {p₁ p₂ p₃ : Prop} [Decidable p₁] [Decidable p₂] [Decidable p₃] {z₁ z₂ : ℂ}
    (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) :
    ‖(if p₁ then z₁ else 0) + (if p₂ then z₂ else 0) - (if p₃ then (2 : ℂ) else 0)‖ ≤ 4 := by
  refine (norm_sub_le _ _).trans ?_
  have e1 : ‖(if p₁ then z₁ else 0)‖ ≤ 1 := by split_ifs <;> simp [h₁]
  have e2 : ‖(if p₂ then z₂ else 0)‖ ≤ 1 := by split_ifs <;> simp [h₂]
  have e3 : ‖(if p₃ then (2 : ℂ) else 0)‖ ≤ 2 := by split_ifs <;> simp
  have e4 := norm_add_le (if p₁ then z₁ else 0) (if p₂ then z₂ else 0)
  linarith

theorem norm_wpCoeff_le (N : ℕ) (v : Fin 2 → ℤ) (r : ℕ) :
    ‖wpCoeff N v r‖ ≤ 16 * Real.pi ^ 2 * (r : ℝ) ^ 2 := by
  unfold wpCoeff
  rw [norm_mul, norm_neg_four_pi_sq]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_card_nsmul _ _ ((r : ℝ) * 4) (fun d _ => ?_))) (by positivity)) ?_
  · rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast Nat.div_le_self r d)
      (norm_chi_le (norm_cexp_two_pi_I_int_mul N (v 1) (r / d))
        (norm_cexp_neg_two_pi_I_int_mul N (v 1) (r / d))) (norm_nonneg _) (Nat.cast_nonneg r)
  · rw [nsmul_eq_mul]
    have hcard : ((r.divisors.card : ℕ) : ℝ) ≤ r := by
      exact_mod_cast Nat.card_divisors_le_self r
    have hpi : 0 ≤ Real.pi ^ 2 := by positivity
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_le_mul_of_nonneg_right hcard hr]

theorem isBoundedAtImInfty_wpTorsion {N : ℕ} (hN : N ≠ 0) (v : Fin 2 → ℤ)
    (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1)) :
    UpperHalfPlane.IsBoundedAtImInfty (wpTorsion N v) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set ρ : ℝ := Real.exp (-(2 * Real.pi / N)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ‖ρ‖ < 1 := by
    rw [Real.norm_of_nonneg hρ0, hρ, ← Real.exp_zero, Real.exp_lt_exp]
    have : 0 < 2 * Real.pi / N := by positivity
    linarith
  have hsum : Summable (fun r : ℕ =>
      (‖wpConst N v‖ + 16 * Real.pi ^ 2 * (r : ℝ) ^ 2) * ρ ^ r) := by
    have h1 := (summable_geometric_of_lt_one hρ0
      (by rwa [Real.norm_of_nonneg hρ0] at hρ1)).mul_left ‖wpConst N v‖
    have h2 := (summable_pow_mul_geometric_of_norm_lt_one 2 hρ1).mul_left (16 * Real.pi ^ 2)
    refine (h1.add h2).congr (fun r => ?_)
    ring
  refine ⟨∑' r : ℕ, (‖wpConst N v‖ + 16 * Real.pi ^ 2 * (r : ℝ) ^ 2) * ρ ^ r, 1,
    fun τ hτ => ?_⟩
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * τ / N)‖ ≤ ρ := by
    rw [Complex.norm_exp, hρ, Real.exp_le_exp]
    have hre : (2 * Real.pi * Complex.I * τ / N).re = -(2 * Real.pi * τ.im / N) := by
      rw [div_natCast_re]
      simp
      ring
    rw [hre, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hNr.le
  refine (hasSum_wpTorsion_qExpansion hN v hv τ).norm_le_of_bounded hsum.hasSum (fun r => ?_)
  rw [norm_mul, norm_pow]
  have hc : ‖(if r = 0 then wpConst N v else wpCoeff N v r)‖ ≤
      ‖wpConst N v‖ + 16 * Real.pi ^ 2 * (r : ℝ) ^ 2 := by
    split_ifs
    · have : 0 ≤ 16 * Real.pi ^ 2 * (r : ℝ) ^ 2 := by positivity
      linarith
    · have := norm_wpCoeff_le N v r
      have := norm_nonneg (wpConst N v)
      linarith
  exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hq r) (by positivity) (by positivity)

end ZInQ.Contrib.EisensteinWt2
