import ZInQKernel.Contrib.OneProof.Ms2Constituents.Leaves

/-!
# Fourier coefficients of a theta product

Manuscript tex 9647–9648: the forms `θ B_U`, `θ Θ_J`, `θ H_U` with `θ = 1 + 2 ∑_{m>0} q^{m²}`. The
constituent models read their Fourier coefficients through `ThetaCoeff.timesTheta`
(`(θ f)[n] = f[n] + 2 ∑_{k ≥ 1, k² ≤ n} f[n − k²]`). PROVED here:

* `hasQExp_theta`: `θ(z) = jacobiTheta (2z)` has the absolutely convergent `q`-expansion with
  coefficients `thetaCoeff` (`1` at `0`, `2` at the positive squares, `0` elsewhere);
* `sum_antidiagonal_thetaCoeff`: the Cauchy product of `thetaCoeff` with any sequence is
  `ThetaCoeff.timesTheta`;
* `fourierCoeff_theta_mul`: if `F` is a weight-two form on `Γ₁(M)` equal to `θ f` and `f` has the
  absolutely convergent `q`-expansion `∑ b_n qⁿ`, then the Fourier coefficients of `F` are
  `ThetaCoeff.timesTheta b` (uniqueness of `q`-expansions).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents

open UpperHalfPlane Function.Periodic Complex

/-- The parameter `q = e^{2πiz}`. -/
abbrev qz (z : ℍ) : ℂ := qParam 1 (z : ℂ)

/-- `f` has the absolutely convergent `q`-expansion `∑ b_n qⁿ` on `ℍ`. -/
def HasQExp (f : ℍ → ℂ) (b : ℕ → ℂ) : Prop :=
  ∀ z : ℍ, Summable (fun m => ‖b m * qz z ^ m‖) ∧ HasSum (fun m => b m * qz z ^ m) (f z)

open Classical in
/-- The coefficients of `θ = 1 + 2 ∑_{m>0} q^{m²}`. -/
def thetaCoeff (m : ℕ) : ℂ := if m = 0 then 1 else if IsSquare m then 2 else 0

theorem norm_qz_lt_one (z : ℍ) : ‖qz z‖ < 1 :=
  norm_qParam_lt_one one_pos z.im_pos

theorem norm_thetaCoeff_le (m : ℕ) : ‖thetaCoeff m‖ ≤ 2 := by
  unfold thetaCoeff
  split_ifs <;> norm_num

theorem exp_eq_qz_pow (z : ℍ) (n : ℕ) :
    Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * (2 * (z : ℂ))) = qz z ^ ((n + 1) ^ 2) := by
  rw [qz, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem mem_range_sq_iff {m : ℕ} (hm : m ≠ 0) :
    m ∈ Set.range (fun n : ℕ => (n + 1) ^ 2) ↔ IsSquare m := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n + 1, sq (n + 1)⟩
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := by rintro rfl; simp at hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    exact ⟨n, sq (n + 1)⟩

/-- **The `q`-expansion of `θ`** (PROVED from Mathlib's `jacobiTheta_eq_tsum_nat`). -/
theorem hasQExp_theta : HasQExp theta thetaCoeff := by
  intro z
  set q := qz z with hqdef
  have hq := norm_qz_lt_one z
  have hgeo : Summable (fun m : ℕ => ‖q‖ ^ m) :=
    summable_geometric_of_lt_one (norm_nonneg _) hq
  have hs : Summable (fun m => ‖thetaCoeff m * q ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hgeo.mul_left 2)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_thetaCoeff_le m) (by positivity)
  refine ⟨hs, ?_⟩
  let g : ℕ → ℕ := fun n => (n + 1) ^ 2
  have hg : Function.Injective g := fun a b h => by
    have := Nat.pow_left_injective (n := 2) (by norm_num) h
    omega
  have hsq : Summable (fun n : ℕ => q ^ g n) := by
    refine Summable.of_norm_bounded hgeo (fun n => ?_)
    rw [norm_pow]
    refine pow_le_pow_of_le_one (norm_nonneg _) hq.le ?_
    change n ≤ (n + 1) ^ 2
    nlinarith
  have h1 : HasSum (fun m => (Set.range g).indicator (fun m => q ^ m) m) (∑' n, q ^ g n) := by
    rw [← hg.hasSum_iff (fun x hx => Set.indicator_of_notMem hx _)]
    have : ((Set.range g).indicator (fun m => q ^ m)) ∘ g = fun n => q ^ g n := by
      funext n
      simp
    rw [this]
    exact hsq.hasSum
  have h0 : HasSum (fun m : ℕ => if m = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
  have htot := h0.add (h1.mul_left 2)
  have heq : (fun m => thetaCoeff m * q ^ m) = fun m =>
      (if m = 0 then (1 : ℂ) else 0) + 2 * (Set.range g).indicator (fun m => q ^ m) m := by
    funext m
    by_cases hm : m = 0
    · subst hm
      have h0g : (0 : ℕ) ∉ Set.range g := by
        rintro ⟨n, hn⟩
        simp [g] at hn
      simp [thetaCoeff, Set.indicator_of_notMem h0g]
    · by_cases hsqm : IsSquare m
      · have hmem : m ∈ Set.range g := (mem_range_sq_iff hm).2 hsqm
        simp [thetaCoeff, hm, hsqm, Set.indicator_of_mem hmem]
      · have hmem : m ∉ Set.range g := fun h => hsqm ((mem_range_sq_iff hm).1 h)
        simp [thetaCoeff, hm, hsqm, Set.indicator_of_notMem hmem]
  rw [heq]
  convert htot using 1
  have him : 0 < (2 * (z : ℂ)).im := by simpa using z.im_pos
  rw [theta, jacobiTheta_eq_tsum_nat him]
  congr 2
  exact tsum_congr fun n => exp_eq_qz_pow z n

/-- **The Cauchy product with `thetaCoeff` is `timesTheta`** (PROVED). -/
theorem sum_antidiagonal_thetaCoeff (b : ℕ → ℂ) (n : ℕ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, thetaCoeff kl.1 * b kl.2 = ThetaCoeff.timesTheta b n := by
  classical
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => thetaCoeff i * b j) n,
    Finset.sum_range_succ']
  simp only [ThetaCoeff.timesTheta]
  have hz : thetaCoeff 0 * b (n - 0) = b n := by simp [thetaCoeff]
  rw [hz, add_comm]
  congr 1
  have hL : ∑ i ∈ Finset.range n, thetaCoeff (i + 1) * b (n - (i + 1)) =
      ∑ i ∈ (Finset.range n).filter (fun i => IsSquare (i + 1)), 2 * b (n - (i + 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : IsSquare (i + 1)
    · simp [thetaCoeff, h]
    · simp [thetaCoeff, h]
  rw [hL, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => k ^ 2 - 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, -⟩, hkn⟩ := hk
    have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk1
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hk2]
    exact ⟨k, sq k⟩
  · intro a ha b' hb h
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha.1.1
    have hb2 : 1 ≤ b' ^ 2 := Nat.one_le_pow _ _ hb.1.1
    have : a ^ 2 = b' ^ 2 := by omega
    exact Nat.pow_left_injective (n := 2) (by norm_num) this
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hin, r, hr⟩ := hi
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    refine ⟨r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      have h1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 hr0
      have h2 : r ≤ r * r := Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero hr0)
      refine ⟨⟨h1, by nlinarith⟩, by rw [sq]; omega⟩
    · rw [sq, ← hr]
      omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk.1.1
    rw [Nat.sub_add_cancel hk2]

/-- **The Fourier coefficients of a theta product** (PROVED): a weight-two form `F` on `Γ₁(M)`
with `F = θ f`, where `f` has the absolutely convergent `q`-expansion `∑ b_n qⁿ`, has Fourier
coefficients `(θ f)[n] = b[n] + 2 ∑_{k ≥ 1, k² ≤ n} b[n − k²]`. -/
theorem fourierCoeff_theta_mul {M : ℕ} [NeZero M]
    (F : ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) 2)
    {f : ℍ → ℂ} {b : ℕ → ℂ} (hb : HasQExp f b) (hF : ∀ z, F z = theta z * f z) (n : ℕ) :
    fourierCoeff F n = ThetaCoeff.timesTheta b n := by
  rw [← sum_antidiagonal_thetaCoeff]
  symm
  unfold fourierCoeff
  refine ModularFormClass.qExpansion_coeff_unique (k := 2) (f := F)
    (c := fun m => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, thetaCoeff kl.1 * b kl.2) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map M) (fun z => ?_) n
  obtain ⟨hθs, hθ⟩ := hasQExp_theta z
  obtain ⟨hbs, hbz⟩ := hb z
  have hprod := (summable_norm_sum_mul_antidiagonal_of_summable_norm hθs hbs).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hθs hbs, hθ.tsum_eq,
    hbz.tsum_eq, ← hF] at hprod
  convert hprod using 1
  funext m
  rw [smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]
  ring

end ZInQ.Manuscript.RC.Ms2Constituents
