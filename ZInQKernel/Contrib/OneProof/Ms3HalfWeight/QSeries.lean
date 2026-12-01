import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Multiplier

/-!
# `q`-expansions under `V_t`, `U_m` and linear combinations

Manuscript tex 9500–9503: `U_p(∑ a(n) qⁿ) = ∑ a(pn) qⁿ`, `V_p g(τ) = g(pτ)`; tex 9544:
"On Fourier expansions `U_{p²} V_p = U_p`."

PROVED here: `HasQSeries.vOp` (coefficients `degenC b t`), `HasQSeries.uOpN` (coefficients
`b(mn)`, by the character sum `∑_{r mod m} e(kr/m) = m [m ∣ k]`), `HasQSeries.uOp`, and the
linear operations.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane

variable {f g : ℍ → ℂ} {b c : ℕ → ℂ}

theorem coe_affH (m : ℕ) [NeZero m] (r : ℤ) (z : ℍ) :
    ((affH m r z : ℍ) : ℂ) = ((z : ℂ) + r) / m := rfl

theorem coe_mulH (t : ℕ) [NeZero t] (z : ℍ) : ((mulH t z : ℍ) : ℂ) = (t : ℂ) * z := rfl

theorem qH_mulH (t : ℕ) [NeZero t] (z : ℍ) : qH (mulH t z) = qH z ^ t := by
  simp only [qH, Function.Periodic.qParam, coe_mulH]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem qH_affH (m : ℕ) [NeZero m] (r : ℕ) (z : ℍ) :
    qH (affH m r z) = qH (affH m 0 z) * Complex.exp (2 * Real.pi * Complex.I / m) ^ r := by
  simp only [qH, Function.Periodic.qParam, coe_affH]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem qH_affH_pow (m : ℕ) [NeZero m] (z : ℍ) : qH (affH m 0 z) ^ m = qH z := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [qH, Function.Periodic.qParam, coe_affH]
  rw [← Complex.exp_nat_mul]
  congr 1
  simp only [Int.cast_zero, add_zero]
  field_simp

theorem geom_sum_primRoot {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (k : ℕ) :
    ∑ r ∈ Finset.range m, (ζ ^ k) ^ r = if m ∣ k then (m : ℂ) else 0 := by
  by_cases hd : m ∣ k
  · simp only [hd, ↓reduceIte]
    have h1 : ζ ^ k = 1 := (hζ.pow_eq_one_iff_dvd k).2 hd
    simp [h1]
  · simp only [hd, ↓reduceIte]
    have hne : ζ ^ k ≠ 1 := mt (hζ.pow_eq_one_iff_dvd k).1 hd
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

theorem geom_sum_rootOfUnity (m : ℕ) [NeZero m] (k : ℕ) :
    ∑ r ∈ Finset.range m, (Complex.exp (2 * Real.pi * Complex.I / m) ^ k) ^ r
      = if m ∣ k then (m : ℂ) else 0 :=
  geom_sum_primRoot (Complex.isPrimitiveRoot_exp m (NeZero.ne m)) k

theorem HasQSeries.zero : HasQSeries (fun _ => 0) (fun _ => 0) := by
  intro z
  simp only [zero_mul, norm_zero]
  exact ⟨summable_zero, hasSum_zero⟩

theorem HasQSeries.add (hf : HasQSeries f b) (hg : HasQSeries g c) :
    HasQSeries (f + g) (b + c) := by
  intro z
  obtain ⟨hf1, hf2⟩ := hf z
  obtain ⟨hg1, hg2⟩ := hg z
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hf1.add hg1)
    simp only [Pi.add_apply, add_mul]
    exact norm_add_le _ _
  · have := hf2.add hg2
    simpa only [Pi.add_apply, add_mul] using this

theorem HasQSeries.smul (a : ℂ) (hf : HasQSeries f b) : HasQSeries (a • f) (a • b) := by
  intro z
  obtain ⟨hf1, hf2⟩ := hf z
  refine ⟨?_, ?_⟩
  · have := hf1.mul_left ‖a‖
    refine this.congr fun m => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, norm_mul]
  · have := hf2.mul_left a
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using this

theorem HasQSeries.vOp (hf : HasQSeries f b) (t : ℕ) [NeZero t] :
    HasQSeries (vOp t f) (degenC b t) := by
  intro z
  have ht : t ≠ 0 := NeZero.ne t
  have hinj : Function.Injective (fun k : ℕ => t * k) := mul_right_injective₀ ht
  have hcomp : ∀ k, degenC b t (t * k) * qH z ^ (t * k) = b k * qH (mulH t z) ^ k := by
    intro k
    rw [qH_mulH, ← pow_mul]
    simp [degenC, ht]
  have hoff : ∀ n ∉ Set.range (fun k : ℕ => t * k), degenC b t n * qH z ^ n = 0 := by
    intro n hn
    have : ¬ t ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    simp [degenC, this]
  obtain ⟨h1, h2⟩ := hf (mulH t z)
  refine ⟨?_, ?_⟩
  · have hoff' : ∀ n ∉ Set.range (fun k : ℕ => t * k), ‖degenC b t n * qH z ^ n‖ = 0 := by
      intro n hn
      rw [hoff n hn, norm_zero]
    rw [← hinj.summable_iff hoff']
    refine h1.congr fun k => ?_
    simp only [Function.comp, hcomp]
  · rw [← hinj.hasSum_iff hoff]
    show HasSum _ (f (mulH t z))
    convert h2 using 1
    funext k
    simp only [Function.comp, hcomp]

theorem HasQSeries.uOpN (hf : HasQSeries f b) (m : ℕ) [NeZero m] :
    HasQSeries (uOpN m f) (fun n => b (m * n)) := by
  intro z
  have hm : m ≠ 0 := NeZero.ne m
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hinj : Function.Injective (fun k : ℕ => m * k) := mul_right_injective₀ hm
  have hw : ∀ n : ℕ, qH (affH m 0 z) ^ (m * n) = qH z ^ n := fun n => by
    rw [pow_mul, qH_affH_pow]
  refine ⟨?_, ?_⟩
  · have hs := (hf (affH m 0 z)).1.comp_injective hinj
    refine hs.congr fun n => ?_
    simp only [Function.comp, hw]
  · have h0 : HasSum (fun k => ∑ r ∈ Finset.range m, b k * qH (affH m r z) ^ k)
        (∑ r ∈ Finset.range m, f (affH m r z)) :=
      hasSum_sum fun r _ => (hf (affH m r z)).2
    have h1 := h0.mul_left ((m : ℂ)⁻¹)
    have h2 : ∀ k, (m : ℂ)⁻¹ * ∑ r ∈ Finset.range m, b k * qH (affH m r z) ^ k
        = if m ∣ k then b k * qH (affH m 0 z) ^ k else 0 := by
      intro k
      have hr : ∀ r ∈ Finset.range m, b k * qH (affH m r z) ^ k
          = b k * qH (affH m 0 z) ^ k
            * (Complex.exp (2 * Real.pi * Complex.I / m) ^ k) ^ r := by
        intro r _
        rw [qH_affH m r z, mul_pow, ← pow_mul, ← pow_mul, mul_comm r k]
        ring
      rw [Finset.sum_congr rfl hr, ← Finset.mul_sum, geom_sum_rootOfUnity]
      split_ifs
      · field_simp
      · simp
    simp only [h2] at h1
    have hoff : ∀ n ∉ Set.range (fun k : ℕ => m * k),
        (if m ∣ n then b n * qH (affH m 0 z) ^ n else 0) = 0 := by
      intro n hn
      have : ¬ m ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
      simp [this]
    rw [← hinj.hasSum_iff hoff] at h1
    show HasSum _ ((m : ℂ)⁻¹ * ∑ r ∈ Finset.range m, f (affH m r z))
    convert h1 using 1
    funext n
    simp [Function.comp, hw]

theorem HasQSeries.uOp (hf : HasQSeries f b) (p : ℕ) [NeZero p] :
    HasQSeries (uOp p f) (fun n => b (p * n)) := by
  have hp : p ≠ 0 := NeZero.ne p
  have h := (hf.vOp p).uOpN (p ^ 2)
  have hc : (fun n => degenC b p (p ^ 2 * n)) = fun n => b (p * n) := by
    funext n
    have hd : p ∣ p ^ 2 * n := ⟨p * n, by ring⟩
    have hq : p ^ 2 * n / p = p * n := by
      rw [show p ^ 2 * n = p * (p * n) by ring]
      exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)
    simp [degenC, hd, hq]
  rw [hc] at h
  exact h

end ZInQ.Contrib.OneProof.Ms3HalfWeight
