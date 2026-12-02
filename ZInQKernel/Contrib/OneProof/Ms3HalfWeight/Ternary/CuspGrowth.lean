import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageTheta

/-!
# Growth of class theta combinations on the upper half plane

With `K(t) = ∑_{n ∈ ℤ} exp(-π n² t)` one has `K(t) ≤ K(1) (1 + t^{-1/2})` for `t > 0`
(`gaussK_le`): for `t ≥ 1` termwise, and for `t < 1` by the functional equation
`K(t) = t^{-1/2} K(1/t)`. Hence every combination of class theta series satisfies
`|Θ(w)| ≤ C (1 + 1/Im(w)²)` on `ℍ` (`sysTheta_growth`).
-/

noncomputable section

open Complex
open scoped UpperHalfPlane

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight

/-- The Gaussian sum `K(t) = ∑_{n ∈ ℤ} exp(-π n² t)`. -/
def gaussK (t : ℝ) : ℝ := HurwitzZeta.evenKernel 0 t

theorem hasSum_gaussK {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) (gaussK t) := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 ht
  simp only [add_zero] at h
  unfold gaussK
  simpa using h

theorem gaussK_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ gaussK t :=
  (hasSum_gaussK ht).nonneg (fun _ => (Real.exp_pos _).le)

theorem gaussK_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : gaussK t ≤ gaussK s := by
  refine hasSum_le (fun n => ?_) (hasSum_gaussK (hs.trans_le hst)) (hasSum_gaussK hs)
  apply Real.exp_le_exp.2
  have : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
  nlinarith

/-- **`K(t) ≤ K(1) (1 + 1/√t)`.** -/
theorem gaussK_le {t : ℝ} (ht : 0 < t) : gaussK t ≤ gaussK 1 * (1 + 1 / Real.sqrt t) := by
  have hK1 := gaussK_nonneg (t := 1) one_pos
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  rcases le_or_gt 1 t with h1 | h1
  · calc gaussK t ≤ gaussK 1 := gaussK_antitone one_pos h1
      _ ≤ gaussK 1 * (1 + 1 / Real.sqrt t) := by
          have : 0 ≤ 1 / Real.sqrt t := by positivity
          nlinarith
  · have hfe := HurwitzZeta.evenKernel_functional_equation 0 t
    rw [← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] at hfe
    have hrt : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
    rw [hrt] at hfe
    have hinv : gaussK (1 / t) ≤ gaussK 1 :=
      gaussK_antitone one_pos (by rw [le_div_iff₀ ht]; linarith)
    unfold gaussK at hinv ⊢
    rw [hfe]
    calc 1 / Real.sqrt t * HurwitzZeta.evenKernel 0 (1 / t)
        ≤ 1 / Real.sqrt t * HurwitzZeta.evenKernel 0 1 :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ HurwitzZeta.evenKernel 0 1 * (1 + 1 / Real.sqrt t) := by
          have : 0 ≤ HurwitzZeta.evenKernel 0 1 := hK1
          nlinarith

theorem norm_eC_gauss (c L : ℕ) (n : ℤ) (w : ℂ) :
    ‖eC ((c : ℂ) * n ^ 2 * w / L)‖ =
      Real.exp (-Real.pi * (n : ℝ) ^ 2 * (2 * c * w.im / L)) := by
  unfold eC
  rw [Complex.norm_exp]
  congr 1
  have : (2 * ↑Real.pi * I * ((c : ℂ) * n ^ 2 * w / L)) =
      ((2 * Real.pi * c * n ^ 2 / L : ℝ) : ℂ) * (I * w) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  ring

variable {ι : Type} [Fintype ι] {ell L Mp : ℕ} [NeZero Mp]

/-- The lattice series of a combination. -/
theorem hasSum_sysTheta (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp) (c : ι → ℂ)
    (W : ι → ℤ × ℤ × ℤ → ℂ) (hW : ∀ i, ∀ y y' : ℤ × ℤ × ℤ, W i (y + (Mp : ℤ) • y') = W i y)
    {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun y => (∑ i, c i * (if (L : ℤ) ∣ qform ell y then W i y else 0)) *
      eC ((qform ell y : ℂ) * τ / L)) (sysTheta ell L Mp c W τ) := by
  have h := hasSum_sum (s := Finset.univ) (fun i _ =>
    (hasSum_classTheta hell hL hLM (W i) (hW i) hτ).mul_left (c i))
  unfold sysTheta
  convert h using 1
  funext y
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem hasSum_gauss3 {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    HasSum (fun y : ℤ × ℤ × ℤ => Real.exp (-Real.pi * (y.1 : ℝ) ^ 2 * s₁) *
      (Real.exp (-Real.pi * (y.2.1 : ℝ) ^ 2 * s₂) * Real.exp (-Real.pi * (y.2.2 : ℝ) ^ 2 * s₂)))
      (gaussK s₁ * (gaussK s₂ * gaussK s₂)) := by
  have h1 := hasSum_gaussK hs₁
  have h2 := hasSum_gaussK hs₂
  have h23 : HasSum (fun q : ℤ × ℤ => Real.exp (-Real.pi * (q.1 : ℝ) ^ 2 * s₂) *
      Real.exp (-Real.pi * (q.2 : ℝ) ^ 2 * s₂)) (gaussK s₂ * gaussK s₂) :=
    h2.mul h2 (h2.summable.mul_of_nonneg h2.summable (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le))
  exact HasSum.mul (f := fun n : ℤ => Real.exp (-Real.pi * (n : ℝ) ^ 2 * s₁))
    (g := fun q : ℤ × ℤ => Real.exp (-Real.pi * (q.1 : ℝ) ^ 2 * s₂) *
      Real.exp (-Real.pi * (q.2 : ℝ) ^ 2 * s₂)) h1 h23
    (Summable.mul_of_nonneg (f := fun n : ℤ => Real.exp (-Real.pi * (n : ℝ) ^ 2 * s₁))
      (g := fun q : ℤ × ℤ => Real.exp (-Real.pi * (q.1 : ℝ) ^ 2 * s₂) *
        Real.exp (-Real.pi * (q.2 : ℝ) ^ 2 * s₂)) h1.summable h23.summable
      (fun _ => (Real.exp_pos _).le) (fun _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le))

/-- The lattice bound by a product of three Gaussian sums. -/
theorem sysTheta_norm_le (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp) (c : ι → ℂ)
    (W : ι → ℤ × ℤ × ℤ → ℂ) (hW : ∀ i, ∀ y y' : ℤ × ℤ × ℤ, W i (y + (Mp : ℤ) • y') = W i y)
    (w : ℍ) :
    ‖sysTheta ell L Mp c W w‖ ≤ (∑ i, ‖c i‖ * ∑ ρ, ‖classF ell L Mp (W i) ρ‖) *
      (gaussK (2 * ((1 : ℕ) : ℝ) * w.im / L) *
        (gaussK (2 * (ell : ℝ) * w.im / L) * gaussK (2 * (ell : ℝ) * w.im / L))) := by
  set B : ℝ := ∑ i, ‖c i‖ * ∑ ρ, ‖classF ell L Mp (W i) ρ‖ with hB
  have hu : 0 < w.im := w.im_pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hell0 : (0 : ℝ) < ell := by exact_mod_cast hell
  have hs₁ : (0 : ℝ) < 2 * ((1 : ℕ) : ℝ) * w.im / L := by positivity
  have hs₂ : (0 : ℝ) < 2 * (ell : ℝ) * w.im / L := by positivity
  have h123 := hasSum_gauss3 hs₁ hs₂
  have hsum := hasSum_sysTheta hell hL hLM c W hW w.im_pos
  refine hsum.norm_le_of_bounded (g := fun y : ℤ × ℤ × ℤ =>
    B * (Real.exp (-Real.pi * (y.1 : ℝ) ^ 2 * (2 * ((1 : ℕ) : ℝ) * w.im / L)) *
      (Real.exp (-Real.pi * (y.2.1 : ℝ) ^ 2 * (2 * (ell : ℝ) * w.im / L)) *
        Real.exp (-Real.pi * (y.2.2 : ℝ) ^ 2 * (2 * (ell : ℝ) * w.im / L))))) ?_ ?_
  · exact h123.mul_left B
  · intro y
    have hg : ‖eC ((qform ell y : ℂ) * w / L)‖ =
        Real.exp (-Real.pi * (y.1 : ℝ) ^ 2 * (2 * ((1 : ℕ) : ℝ) * w.im / L)) *
          (Real.exp (-Real.pi * (y.2.1 : ℝ) ^ 2 * (2 * (ell : ℝ) * w.im / L)) *
            Real.exp (-Real.pi * (y.2.2 : ℝ) ^ 2 * (2 * (ell : ℝ) * w.im / L))) := by
      have e1 := norm_eC_gauss 1 L y.1 w
      have e2 := norm_eC_gauss ell L y.2.1 w
      have e3 := norm_eC_gauss ell L y.2.2 w
      rw [UpperHalfPlane.coe_im] at e1 e2 e3
      rw [← e1, ← e2, ← e3, ← norm_mul, ← norm_mul, ← eC_add, ← eC_add]
      congr 2
      unfold qform; push_cast; ring
    rw [norm_mul, ← hg]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_classWeight_le hLM (W i) (hW i) y) (norm_nonneg _)


/-- **Growth of a combination**: `|Θ(w)| ≤ C (1 + 1/Im(w)²)`. -/
theorem sysTheta_growth (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp) (c : ι → ℂ)
    (W : ι → ℤ × ℤ × ℤ → ℂ) (hW : ∀ i, ∀ y y' : ℤ × ℤ × ℤ, W i (y + (Mp : ℤ) • y') = W i y) :
    ∃ C : ℝ, ∀ w : ℍ, ‖sysTheta ell L Mp c W w‖ ≤ C * (1 + 1 / w.im ^ 2) := by
  set B : ℝ := ∑ i, ‖c i‖ * ∑ ρ, ‖classF ell L Mp (W i) ρ‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  set K1 := gaussK 1 with hK1def
  have hK1 : 0 ≤ K1 := gaussK_nonneg one_pos
  set a : ℝ := Real.sqrt (L / 2) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  refine ⟨B * K1 ^ 3 * (1 + a) ^ 3, fun w => ?_⟩
  have hu : 0 < w.im := w.im_pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hell' : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  have hnorm := sysTheta_norm_le hell hL hLM c W hW w
  rw [← hB] at hnorm
  set u := w.im with hudef
  have hs₁ : 0 < 2 * ((1 : ℕ) : ℝ) * u / L := by positivity
  have hs₂ : 0 < 2 * (ell : ℝ) * u / L := by positivity
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  set v : ℝ := 1 / Real.sqrt u with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : 1 / Real.sqrt (2 * ((1 : ℕ) : ℝ) * u / L) = a * v := by
    rw [hv, ha, mul_one_div, ← Real.sqrt_div' _ hu.le, one_div, ← Real.sqrt_inv]
    congr 1
    field_simp
    push_cast
    ring
  have hv2 : 1 / Real.sqrt (2 * (ell : ℝ) * u / L) ≤ a * v := by
    rw [← hv1]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 hs₁)
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hL'.le
    push_cast
    nlinarith
  have hk1 : gaussK (2 * ((1 : ℕ) : ℝ) * u / L) ≤ K1 * (1 + a * v) := by
    rw [← hv1]; exact gaussK_le hs₁
  have hk2 : gaussK (2 * (ell : ℝ) * u / L) ≤ K1 * (1 + a * v) :=
    (gaussK_le hs₂).trans (mul_le_mul_of_nonneg_left (by linarith) hK1)
  have hg1 := gaussK_nonneg hs₁
  have hg2 := gaussK_nonneg hs₂
  have hv4 : v ^ 4 = 1 / u ^ 2 := by
    have h2 : v ^ 2 = 1 / u := by rw [hv, div_pow, Real.sq_sqrt hu.le, one_pow]
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, h2, div_pow, one_pow]
  have hcube : (1 + a * v) ^ 3 ≤ (1 + a) ^ 3 * (1 + v ^ 4) := by
    rcases le_or_gt v 1 with h | h
    · have h1 : 1 + a * v ≤ 1 + a := by nlinarith
      have h3 : (1 + a * v) ^ 3 ≤ (1 + a) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have : 0 ≤ (1 + a) ^ 3 * v ^ 4 := by positivity
      nlinarith
    · have h1 : 1 + a * v ≤ (1 + a) * v := by nlinarith
      have h3 : (1 + a * v) ^ 3 ≤ ((1 + a) * v) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have h4 : v ^ 3 ≤ v ^ 4 := pow_le_pow_right₀ h.le (by norm_num)
      have : ((1 + a) * v) ^ 3 = (1 + a) ^ 3 * v ^ 3 := by ring
      have h5 : 0 ≤ (1 + a) ^ 3 := by positivity
      nlinarith
  calc ‖sysTheta ell L Mp c W w‖
      ≤ B * (gaussK (2 * ((1 : ℕ) : ℝ) * u / L) *
          (gaussK (2 * (ell : ℝ) * u / L) * gaussK (2 * (ell : ℝ) * u / L))) := hnorm
    _ ≤ B * ((K1 * (1 + a * v)) * ((K1 * (1 + a * v)) * (K1 * (1 + a * v)))) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        apply mul_le_mul hk1 _ (by positivity) (by positivity)
        exact mul_le_mul hk2 hk2 hg2 (by positivity)
    _ = B * K1 ^ 3 * (1 + a * v) ^ 3 := by ring
    _ ≤ B * K1 ^ 3 * ((1 + a) ^ 3 * (1 + v ^ 4)) :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = B * K1 ^ 3 * (1 + a) ^ 3 * (1 + 1 / u ^ 2) := by rw [hv4]; ring

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
