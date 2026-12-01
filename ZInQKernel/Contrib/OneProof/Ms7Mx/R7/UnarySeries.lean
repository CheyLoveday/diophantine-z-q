import ZInQKernel.Contrib.OneProof.Ms7Mx.R7.UnaryDefs

/-!
# The unary theta series of an odd character: analytic properties and a Gauss-sum identity

* `unaryFun_hasQSeries`: the series `∑ b_m q^m` converges absolutely on `ℍ`.
* `unaryFun_mdifferentiable`: it is holomorphic on `ℍ`.
* `unaryFun_growth`: `|unaryFun ψ w| ≤ C (1 + 1 / (Im w)²)`.
* `exists_gauss_unary`: for a primitive odd `ψ` modulo `r`,
  `∑_{u mod r} ψ⁻¹(u) θ'(u/r, 2z) = 4πi τ(ψ⁻¹) ∑_{n ≥ 1} ψ(n) n q^{n²}`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R7

open ZInQ.Contrib.OneProof.Ms3HalfWeight UpperHalfPlane
open scoped Manifold

/-- The coefficient bound `‖b_m‖ ≤ m`. -/
theorem norm_unaryCoeffs_le {r : ℕ} (ψ : DirichletCharacter ℂ r) (m : ℕ) :
    ‖unaryCoeffs ψ m‖ ≤ m := by
  unfold unaryCoeffs
  split_ifs with h
  · rw [norm_mul, Complex.norm_natCast]
    calc ‖ψ (Nat.sqrt m : ZMod r)‖ * (Nat.sqrt m : ℝ) ≤ 1 * (Nat.sqrt m : ℝ) := by
          gcongr; exact DirichletCharacter.norm_le_one ψ _
      _ ≤ m := by rw [one_mul]; exact_mod_cast Nat.sqrt_le_self m
  · simp

/-- `‖e^{2πiw}‖ = e^{-2π Im w}`. -/
theorem norm_qParam_one (w : ℂ) :
    ‖Function.Periodic.qParam 1 w‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [Function.Periodic.norm_qParam, div_one]

theorem norm_qH_lt_one (z : ℍ) : ‖qH z‖ < 1 := by
  rw [qH, norm_qParam_one, UpperHalfPlane.coe_im, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos, z.im_pos])

theorem norm_term_le {r : ℕ} (ψ : DirichletCharacter ℂ r) (q : ℂ) (m : ℕ) :
    ‖unaryCoeffs ψ m * q ^ m‖ ≤ m * ‖q‖ ^ m := by
  rw [norm_mul, norm_pow]
  gcongr
  exact norm_unaryCoeffs_le ψ m

theorem summable_geom_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable (fun m : ℕ => (m : ℝ) * x ^ m) := by
  have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := x)
    (by rwa [Real.norm_of_nonneg h0])
  simpa using this

theorem summable_norm_term {r : ℕ} (ψ : DirichletCharacter ℂ r) (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun m => ‖unaryCoeffs ψ m * q ^ m‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le ψ q)
    (summable_geom_bound (norm_nonneg q) hq)

theorem unaryFun_hasQSeries {r : ℕ} (ψ : DirichletCharacter ℂ r) :
    HasQSeries (unaryFun ψ) (unaryCoeffs ψ) := by
  intro z
  have hs := summable_norm_term ψ (qH z) (norm_qH_lt_one z)
  exact ⟨hs, hs.of_norm.hasSum⟩

/-- The elementary bound `x / (1 - x)² ≤ 2 (1 + 1 / y²)` for `x = e^{-2πy}`. -/
theorem real_bound {y : ℝ} (hy : 0 < y) :
    Real.exp (-2 * Real.pi * y) / (1 - Real.exp (-2 * Real.pi * y)) ^ 2 ≤ 2 * (1 + 1 / y ^ 2) := by
  have htpos : 0 < 2 * Real.pi * y := by positivity
  have hty : y ≤ 2 * Real.pi * y := by nlinarith [Real.pi_gt_three]
  have hx : Real.exp (-2 * Real.pi * y) = Real.exp (-(2 * Real.pi * y)) := by ring_nf
  rw [hx]
  set t := 2 * Real.pi * y with ht
  set x := Real.exp (-t) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  have hxt : x * (1 + t) ≤ 1 := by
    have h1 := Real.add_one_le_exp t
    have h2 : x * Real.exp t = 1 := by rw [hxdef, ← Real.exp_add]; simp
    nlinarith
  have h1x : t ≤ (1 - x) * (1 + t) := by nlinarith
  have hpos : 0 < 1 - x := by nlinarith
  have hx1 : x ≤ 1 := by linarith
  have hA : x / (1 - x) ^ 2 ≤ 1 / (1 - x) ^ 2 := by gcongr
  have hC : 1 ≤ (1 + 1 / t) * (1 - x) := by
    rw [show (1 + 1 / t) * (1 - x) = (1 - x) * (1 + t) / t by field_simp; ring,
      le_div_iff₀ htpos]
    linarith
  have hB : 1 / (1 - x) ^ 2 ≤ (1 + 1 / t) ^ 2 := by
    rw [div_le_iff₀ (pow_pos hpos 2)]
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ ((1 + 1 / t) * (1 - x)) ^ 2 := by gcongr
      _ = (1 + 1 / t) ^ 2 * (1 - x) ^ 2 := by ring
  have hD : (1 + 1 / t) ^ 2 ≤ 2 * (1 + 1 / t ^ 2) := by
    rw [← one_div_pow]
    nlinarith [sq_nonneg (1 - 1 / t)]
  have hE : 1 / t ^ 2 ≤ 1 / y ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hy 2) (pow_le_pow_left₀ hy.le hty 2)
  linarith

theorem unaryFun_growth {r : ℕ} (ψ : DirichletCharacter ℂ r) :
    ∃ C : ℝ, ∀ w : ℍ, ‖unaryFun ψ w‖ ≤ C * (1 + 1 / w.im ^ 2) := by
  refine ⟨2, fun w => ?_⟩
  have hq := norm_qH_lt_one w
  have hs := summable_norm_term ψ (qH w) hq
  have hg := summable_geom_bound (norm_nonneg (qH w)) hq
  calc ‖unaryFun ψ w‖ ≤ ∑' m, ‖unaryCoeffs ψ m * qH w ^ m‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' m : ℕ, (m : ℝ) * ‖qH w‖ ^ m := Summable.tsum_le_tsum (norm_term_le ψ _) hs hg
    _ = ‖qH w‖ / (1 - ‖qH w‖) ^ 2 :=
        tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg (norm_nonneg _)])
    _ = Real.exp (-2 * Real.pi * w.im) / (1 - Real.exp (-2 * Real.pi * w.im)) ^ 2 := by
        rw [qH, norm_qParam_one, UpperHalfPlane.coe_im]
    _ ≤ 2 * (1 + 1 / w.im ^ 2) := real_bound w.im_pos

/-- The series `∑ b_m e^{2πimw}` is holomorphic on each half-plane `Im w > y₀ > 0`. -/
theorem differentiableOn_unarySeries {r : ℕ} (ψ : DirichletCharacter ℂ r) (y0 : ℝ)
    (hy0 : 0 < y0) :
    DifferentiableOn ℂ
      (fun w : ℂ => ∑' m : ℕ, unaryCoeffs ψ m * Function.Periodic.qParam 1 w ^ m)
      {w : ℂ | y0 < w.im} := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (u := fun m : ℕ => (m : ℝ) * Real.exp (-2 * Real.pi * y0) ^ m)
    (summable_geom_bound (Real.exp_pos _).le ?_) (fun m => ?_) ?_ (fun m w hw => ?_)
  · rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  · apply Differentiable.differentiableOn
    unfold Function.Periodic.qParam
    fun_prop
  · exact isOpen_lt continuous_const Complex.continuous_im
  · have hw' : y0 < w.im := hw
    calc ‖unaryCoeffs ψ m * Function.Periodic.qParam 1 w ^ m‖
        ≤ m * ‖Function.Periodic.qParam 1 w‖ ^ m := norm_term_le ψ _ m
      _ ≤ m * Real.exp (-2 * Real.pi * y0) ^ m := by
        gcongr
        rw [norm_qParam_one]
        apply Real.exp_le_exp.2
        nlinarith [Real.pi_pos]

theorem unaryFun_mdifferentiable {r : ℕ} (ψ : DirichletCharacter ℂ r) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (unaryFun ψ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hG : DifferentiableOn ℂ
      (fun w : ℂ => ∑' m : ℕ, unaryCoeffs ψ m * Function.Periodic.qParam 1 w ^ m)
      {w : ℂ | 0 < w.im} := by
    intro w hw
    have hw' : (0 : ℝ) < w.im := hw
    have hd := differentiableOn_unarySeries ψ (w.im / 2) (by linarith)
    exact (hd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show w.im / 2 < w.im by linarith))).differentiableWithinAt
  refine hG.congr (fun w hw => ?_)
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rfl

/-- The inverse of a primitive character is primitive. -/
theorem isPrimitive_inv {r : ℕ} (ψ : DirichletCharacter ℂ r) (h : ψ.IsPrimitive) :
    ψ⁻¹.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive at *
  rw [DirichletCharacter.conductor_inv]
  exact h

/-- The Gauss sum of a primitive character does not vanish (Fourier inversion). -/
theorem gaussSum_stdAddChar_ne_zero {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) : gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro h0
  have hF : ZMod.dft (χ : ZMod r → ℂ) = 0 := by
    funext k
    simp [hχ.fourierTransform_eq_inv_mul_gaussSum, h0]
  have h2 := congr_fun (ZMod.dft_dft (χ : ZMod r → ℂ)) (-1)
  rw [hF, map_zero] at h2
  simp at h2
  exact NeZero.ne r (by exact_mod_cast h2.symm)

/-- `∑_u ψ⁻¹(u) e(nu/r) = ψ(n) τ(ψ⁻¹)` for primitive `ψ` and every integer `n`. -/
theorem charSum_eq {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) (hprim : ψ.IsPrimitive)
    (n : ℤ) :
    ∑ u : ZMod r, ψ⁻¹ u * ZMod.stdAddChar ((n : ZMod r) * u) =
      ψ (n : ZMod r) * gaussSum ψ⁻¹ ZMod.stdAddChar := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar (isPrimitive_inv ψ hprim)
    (n : ZMod r)
  rw [inv_inv] at h
  rw [← h]
  simp only [gaussSum, AddChar.mulShift_apply]

theorem exp_eq_stdAddChar {r : ℕ} [NeZero r] (n : ℤ) (u : ZMod r) :
    Complex.exp (2 * Real.pi * Complex.I * n * (((u.val : ℤ) : ℂ) / r)) =
      ZMod.stdAddChar ((n : ZMod r) * u) := by
  have hc : ((n : ZMod r) * u) = ((n * (u.val : ℤ) : ℤ) : ZMod r) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hc, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  congr 1
  push_cast
  ring

/-- The summand `n ψ(n) q^{n²}` over `n ∈ ℤ`. -/
def fT {r : ℕ} (ψ : DirichletCharacter ℂ r) (z : ℍ) (n : ℤ) : ℂ :=
  (n : ℂ) * ψ (n : ZMod r) * Complex.exp (2 * Real.pi * Complex.I * z * (n : ℂ) ^ 2)

theorem term_identity {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) (hprim : ψ.IsPrimitive)
    (n : ℤ) (z : ℍ) :
    ∑ u : ZMod r, ψ⁻¹ u * jacobiTheta₂'_term n (((u.val : ℤ) : ℂ) / r) (2 * (z : ℂ)) =
      (2 * Real.pi * Complex.I * gaussSum ψ⁻¹ ZMod.stdAddChar) * fT ψ z n := by
  have hsplit : ∀ u : ZMod r,
      jacobiTheta₂'_term n (((u.val : ℤ) : ℂ) / r) (2 * (z : ℂ)) =
        (2 * Real.pi * Complex.I * n *
          Complex.exp (2 * Real.pi * Complex.I * z * (n : ℂ) ^ 2)) *
          ZMod.stdAddChar ((n : ZMod r) * u) := by
    intro u
    rw [jacobiTheta₂'_term, jacobiTheta₂_term, ← exp_eq_stdAddChar n u,
      show (2 * Real.pi * Complex.I * n *
          Complex.exp (2 * Real.pi * Complex.I * z * (n : ℂ) ^ 2)) *
          Complex.exp (2 * Real.pi * Complex.I * n * (((u.val : ℤ) : ℂ) / r)) =
        2 * Real.pi * Complex.I * n *
          (Complex.exp (2 * Real.pi * Complex.I * n * (((u.val : ℤ) : ℂ) / r)) *
          Complex.exp (2 * Real.pi * Complex.I * z * (n : ℂ) ^ 2)) by ring,
      ← Complex.exp_add]
    congr 2
    ring
  calc ∑ u : ZMod r, ψ⁻¹ u * jacobiTheta₂'_term n (((u.val : ℤ) : ℂ) / r) (2 * (z : ℂ))
      = ∑ u : ZMod r, (2 * Real.pi * Complex.I * n *
          Complex.exp (2 * Real.pi * Complex.I * z * (n : ℂ) ^ 2)) *
          (ψ⁻¹ u * ZMod.stdAddChar ((n : ZMod r) * u)) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [hsplit u]
        ring
    _ = (2 * Real.pi * Complex.I * n *
          Complex.exp (2 * Real.pi * Complex.I * z * (n : ℂ) ^ 2)) *
          ∑ u : ZMod r, ψ⁻¹ u * ZMod.stdAddChar ((n : ZMod r) * u) :=
        (Finset.mul_sum _ _ _).symm
    _ = _ := by
        rw [charSum_eq ψ hprim n]
        unfold fT
        ring

theorem hasSum_fT_nat {r : ℕ} (ψ : DirichletCharacter ℂ r) (z : ℍ) :
    HasSum (fun n : ℕ => fT ψ z n) (unaryFun ψ z) := by
  have h := (unaryFun_hasQSeries ψ z).2
  have hinj : Function.Injective (fun n : ℕ => n ^ 2) := Nat.pow_left_injective two_ne_zero
  have hsupp : ∀ m ∉ Set.range (fun n : ℕ => n ^ 2), unaryCoeffs ψ m * qH z ^ m = 0 := by
    intro m hc
    have : ¬ (IsSquare m ∧ m ≠ 0) := fun ⟨⟨k, hk⟩, _⟩ => hc ⟨k, by simp only [hk]; ring⟩
    simp only [unaryCoeffs, this, ↓reduceIte, zero_mul]
  rw [← hinj.hasSum_iff hsupp] at h
  convert h using 1
  funext n
  simp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fT, unaryCoeffs]
  · have hsq : IsSquare (n ^ 2) := ⟨n, sq n⟩
    have hne : n ^ 2 ≠ 0 := by positivity
    have he : Complex.exp (2 * Real.pi * Complex.I * z * ((n : ℤ) : ℂ) ^ 2) = qH z ^ (n ^ 2) := by
      simp only [qH, Function.Periodic.qParam]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [fT]
    rw [he]
    simp only [unaryCoeffs, hsq, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
      Nat.sqrt_eq', Int.cast_natCast]
    ring

theorem fT_neg {r : ℕ} (ψ : DirichletCharacter ℂ r) (hodd : ψ.Odd) (z : ℍ) (n : ℤ) :
    fT ψ z (-n) = fT ψ z n := by
  have h1 : ψ (-1) = -1 := hodd
  have hψ : ψ ((-n : ℤ) : ZMod r) = - ψ (n : ZMod r) := by
    rw [Int.cast_neg, neg_eq_neg_one_mul, map_mul, h1]
    ring
  unfold fT
  rw [hψ, Int.cast_neg, neg_sq]
  ring

theorem hasSum_fT_int {r : ℕ} (ψ : DirichletCharacter ℂ r) (hodd : ψ.Odd) (z : ℍ) :
    HasSum (fun n : ℤ => fT ψ z n) (2 * unaryFun ψ z) := by
  have hN := hasSum_fT_nat ψ z
  have h0 : fT ψ z 0 = 0 := by simp [fT]
  have hN1 : HasSum (fun n : ℕ => fT ψ z ((n : ℤ) + 1)) (unaryFun ψ z) := by
    have := (hasSum_nat_add_iff' 1).2 hN
    simpa [h0] using this
  have hneg : HasSum (fun n : ℕ => fT ψ z (-((n : ℤ) + 1))) (unaryFun ψ z) := by
    simpa only [fT_neg ψ hodd] using hN1
  rw [two_mul]
  exact HasSum.of_nat_of_neg_add_one hN hneg

theorem exists_gauss_unary {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hprim : ψ.IsPrimitive) (hodd : ψ.Odd) :
    ∃ K : ℂ, K ≠ 0 ∧ ∀ z : ℍ,
      ∑ u : ZMod r, ψ⁻¹ u * phiU r (u.val : ℤ) z = K * unaryFun ψ z := by
  refine ⟨4 * Real.pi * Complex.I * gaussSum ψ⁻¹ ZMod.stdAddChar, ?_, fun z => ?_⟩
  · have hG := gaussSum_stdAddChar_ne_zero (isPrimitive_inv ψ hprim)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp [hG, hpi, Complex.I_ne_zero]
  · have hτ : 0 < (2 * (z : ℂ)).im := by simp [z.im_pos]
    have hS : HasSum (fun n : ℤ => ∑ u : ZMod r,
        ψ⁻¹ u * jacobiTheta₂'_term n (((u.val : ℤ) : ℂ) / r) (2 * (z : ℂ)))
        (∑ u : ZMod r, ψ⁻¹ u * phiU r (u.val : ℤ) z) :=
      hasSum_sum (fun u _ => (hasSum_jacobiTheta₂'_term _ hτ).mul_left (ψ⁻¹ u))
    simp only [term_identity ψ hprim _ z] at hS
    have h2 := (hasSum_fT_int ψ hodd z).mul_left
      (2 * Real.pi * Complex.I * gaussSum ψ⁻¹ ZMod.stdAddChar)
    rw [hS.unique h2]
    ring

end ZInQ.Contrib.OneProof.Ms7Mx.R7
