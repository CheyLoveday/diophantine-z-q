import ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewformMod3One
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSFELevel
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeEuler
import ZInQKernel.Contrib.OneProof.K16Kato134Weight

/-!
# The functional equation and level of `L(E_l, s)` from the newform of `E_l`

`NewformFE2` is the row ⟨appE_newformFE⟩: the functional equation of the completed `L`-function
of a newform of weight `2` and trivial character (Atkin–Lehner, Math. Ann. 185, §5).

For `l > 0` squarefree, odd and prime to `3`, `strongNewform_of_rows_odd` gives a newform `g` of
level `M` with `a_n(g) = a_n(E_l)` for all `n > 0` and `q ∣ M` exactly at the bad primes of `E_l`.
With `NewformFE2` and the Hasse bound at the good primes (which makes `L(E_l, s)` converge
absolutely for `Re s > 3/2`; at the bad primes `|a_{p^k}| ≤ 1`), the completed `L`-function of `g`
divided by its gamma factor continues `L(E_l, s)`, and its functional equation is the root-number
statement `RootNumberAt (E_l) M ε`:
- `hFE_proved`: `∃ N w, w = ±1 ∧ RootNumberAt (E_l) N w`;
- `newform_level_eq_ellNW`: the level `M` of the newform is `ellNW`;
- `hNW_proved`: every prime of `ellBadSet l` divides `2 · ellNW`;
- `ellNW_levelMult`: at a prime of multiplicative reduction `p ∣ ellNW` and `p² ∤ ellNW` (the only
  such prime is `3`, where `a₃(g) = a₃(E_l) = ±1 ≠ 0`, against `a_q = 0` when `q² ∣ M`).
The `_adm` forms take `Adm l`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.NewformLevel

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.CurveMod6
open ZInQ.Manuscript.RC.Even.CurveMod3One ZInQ.Manuscript.RC.Even.StrongNewform
open ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.CloudB3RC53

/-- Atkin–Lehner, Math. Ann. 185, §5 (5.4)–(5.7), pp. 149–150; AL weight 2k = 2, so ε = −γ. -/
def NewformFE2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : HeckeRing.GL2.Newform M 2), g.χ = 1 →
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
      (∀ s : ℂ, 2 < s.re →
        Λ s = (M : ℂ) ^ (s / 2) * (2 * ↑Real.pi) ^ (-s) * Complex.Gamma s *
          LSeries (fun n => coeffN g n) s) ∧
      ∀ s : ℂ, Λ (2 - s) = ε * Λ s

/-! ### Absolute convergence of `L(E_l, s)` for `Re s > 3/2` -/

/-- The Hasse bound in squared form, from `MilneEC2Thm94`. -/
theorem hasse_sq_of_milne94 {l : ℕ}
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ l).Δ →
      ellTraceOfFrob (ecurveZ l) p ^ 2 ≤ 4 * (p : ℤ) := by
  intro p hp hpΔ
  have h := hM94 p hp hpΔ
  have h0 : (0 : ℝ) ≤ 2 * Real.sqrt p := by positivity
  have hsq : ((ellTraceOfFrob (ecurveZ l) p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
    have h1 : |((ellTraceOfFrob (ecurveZ l) p : ℤ) : ℝ)| ^ 2 ≤ (2 * Real.sqrt p) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at h1
    linarith
  exact_mod_cast hsq

/-- At a prime `p` dividing the discriminant, `|a_{p^k}(E_l)| ≤ 1` for every `k`. -/
theorem abs_LFunction_bad_pow_le {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (h3 : ¬ 3 ∣ l) {p : ℕ} (hp : p.Prime) (hpΔ : (p : ℤ) ∣ (ecurveZ l).Δ) (k : ℕ) :
    |(((Ecurve l).LFunction (p ^ k) : ℤ) : ℝ)| ≤ 1 := by
  have hEll : (curve (l : ℚ)).IsElliptic := ⟨curve_isUnit_Δ hl⟩
  have hmin := curve_isMinimal hsf h2 h3
  have hpF : Fact p.Prime := ⟨hp⟩
  obtain ⟨hmul, hrec⟩ := lFunctionEulerQ_holds (curve (l : ℚ)) hmin
  have hbad := KatoLS.mem_ellBadSet_of_dvd_Δ hl.ne' hp hpΔ
  simp only [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Nat.mem_primeFactors] at hbad
  -- `E_l` is not good at `p`, and `|a_p| ≤ 1`
  have hng : ¬ ((curve (l : ℚ)).baseChange ℚ_[p]).HasGoodReduction ℤ_[p] := by
    rcases hbad with (rfl | rfl) | ⟨-, hpl, -⟩
    · exact fun h => curve_not_semistable l 2 hpF (Or.inl rfl) (Or.inl h)
    · exact (curve_hasMultiplicativeReduction_three h3 hpF).not_hasGoodReduction
    · exact fun h => curve_not_semistable l p hpF (Or.inr hpl) (Or.inl h)
  have hap : |(((curve (l : ℚ)).LFunction p : ℤ) : ℝ)| ≤ 1 := by
    rcases hbad with (rfl | rfl) | ⟨-, hpl, -⟩
    · rw [curve_LFunction_eq_zero_of_odd hl hsf h2 h3 2 Nat.prime_two (Or.inl rfl)]
      simp
    · rcases (show l % 3 = 1 ∨ l % 3 = 2 by omega) with h1 | h1
      · rw [curve_LFunction_three_of_mod3_one hl hsf h2 h1]
        simp
      · rw [curve_LFunction_three_of_mod3 hl hsf h2 h1]
        simp
    · rw [curve_LFunction_eq_zero_of_odd hl hsf h2 h3 p hp (Or.inr hpl)]
      simp
  have hrec' : ∀ r : ℕ, (curve (l : ℚ)).LFunction (p ^ (r + 2)) =
      (curve (l : ℚ)).LFunction p * (curve (l : ℚ)).LFunction (p ^ (r + 1)) := by
    intro r
    have h := hrec p r
    simp only [hng, ↓reduceIte, zero_mul, sub_zero] at h
    exact h
  have key : ∀ r : ℕ, |(((curve (l : ℚ)).LFunction (p ^ r) : ℤ) : ℝ)| ≤ 1 ∧
      |(((curve (l : ℚ)).LFunction (p ^ (r + 1)) : ℤ) : ℝ)| ≤ 1 := by
    intro r
    induction r with
    | zero =>
      refine ⟨?_, by simpa using hap⟩
      rw [pow_zero, hmul.map_one]
      simp
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec' r, Int.cast_mul, abs_mul]
      calc |(((curve (l : ℚ)).LFunction p : ℤ) : ℝ)| *
            |(((curve (l : ℚ)).LFunction (p ^ (r + 1)) : ℤ) : ℝ)| ≤ 1 * 1 :=
            mul_le_mul hap ih.2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  exact (key k).1

/-- `|a_n(E_l)| ≤ σ₀(n) √n` for every `n`, under the Hasse bound at the good primes. -/
theorem abs_curve_LFunction_le {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (h3 : ¬ 3 ∣ l)
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ l).Δ →
      ellTraceOfFrob (ecurveZ l) p ^ 2 ≤ 4 * (p : ℤ)) (n : ℕ) :
    |(((Ecurve l).LFunction n : ℤ) : ℝ)| ≤
      (ArithmeticFunction.sigma 0 n : ℝ) * Real.sqrt n := by
  have hEll : (curve (l : ℚ)).IsElliptic := ⟨curve_isUnit_Δ hl⟩
  obtain ⟨hmul, -⟩ := lFunctionEulerQ_holds (curve (l : ℚ)) (curve_isMinimal hsf h2 h3)
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    by_cases hpΔ : (p : ℤ) ∣ (ecurveZ l).Δ
    · have h1 := abs_LFunction_bad_pow_le hl hsf h2 h3 hp hpΔ k
      have hσ : (1 : ℝ) ≤ (ArithmeticFunction.sigma 0 (p ^ k) : ℝ) := by
        have : 0 < ArithmeticFunction.sigma 0 (p ^ k) := by
          rw [ArithmeticFunction.sigma_zero_apply]
          exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hp.ne_zero)⟩
        exact_mod_cast this
      have hs : (1 : ℝ) ≤ Real.sqrt ((p ^ k : ℕ) : ℝ) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast Nat.one_le_pow _ _ hp.pos
      calc |(((Ecurve l).LFunction (p ^ k) : ℤ) : ℝ)| ≤ 1 := h1
        _ = 1 * 1 := (mul_one 1).symm
        _ ≤ _ := mul_le_mul hσ hs zero_le_one (by linarith)
    · exact KatoLS.abs_ellAW_prime_pow_le hH hp hpΔ k
  | zero =>
    rw [ArithmeticFunction.map_zero]
    simp
  | one =>
    rw [hmul.map_one]
    simp
  | coprime a b _ _ hab ha hb =>
    rw [hmul.map_mul_of_coprime hab, Int.cast_mul, abs_mul,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg a)]
    calc |(((Ecurve l).LFunction a : ℤ) : ℝ)| * |(((Ecurve l).LFunction b : ℤ) : ℝ)|
        ≤ ((ArithmeticFunction.sigma 0 a : ℝ) * Real.sqrt a) *
            ((ArithmeticFunction.sigma 0 b : ℝ) * Real.sqrt b) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- `L(E_l, s)` converges absolutely for `Re s > 3/2`. -/
theorem LSeriesSummable_curve {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (h3 : ¬ 3 ∣ l)
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ l).Δ →
      ellTraceOfFrob (ecurveZ l) p ^ 2 ≤ 4 * (p : ℤ)) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n => (((Ecurve l).LFunction n : ℤ) : ℂ)) s := by
  have ht : 1 < (s - 1 / 2).re := by
    rw [Complex.sub_re]
    norm_num
    linarith
  have hz : LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)
      (s - 1 / 2) := by
    have := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ht
    simpa only [ArithmeticFunction.natCoe_apply] using this
  have hσ : LSeriesSummable (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (s - 1 / 2) := by
    have h := ArithmeticFunction.LSeriesSummable_mul hz hz
    have heq : (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n) =
        fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) := by
      funext n
      rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply,
        ← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
    rw [heq] at h
    exact h
  refine Summable.of_norm_bounded (summable_norm_iff.mpr hσ) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb := abs_curve_LFunction_le hl hsf h2 h3 hH n
  rw [Complex.norm_natCast, Complex.sub_re]
  have hre : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
  rw [hre]
  have hpow : (n : ℝ) ^ s.re = (n : ℝ) ^ (s.re - 1 / 2) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
    congr 1
    ring
  rw [hpow]
  have hpos : 0 < (n : ℝ) ^ (s.re - 1 / 2) := Real.rpow_pos_of_pos hn0 _
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  rw [div_le_div_iff₀ (mul_pos hpos hsq) hpos]
  have hnorm : ‖(((Ecurve l).LFunction n : ℤ) : ℂ)‖ =
      |(((Ecurve l).LFunction n : ℤ) : ℝ)| := Complex.norm_intCast _
  rw [hnorm]
  calc |(((Ecurve l).LFunction n : ℤ) : ℝ)| * (n : ℝ) ^ (s.re - 1 / 2)
      ≤ ((ArithmeticFunction.sigma 0 n : ℝ) * Real.sqrt (n : ℝ)) * (n : ℝ) ^ (s.re - 1 / 2) :=
        mul_le_mul_of_nonneg_right hb hpos.le
    _ = (ArithmeticFunction.sigma 0 n : ℝ) * ((n : ℝ) ^ (s.re - 1 / 2) * Real.sqrt (n : ℝ)) := by
        ring

/-! ### The root-number statement from `NewformFE2` -/

theorem cpow_ne_zero_of_ne_zero {c : ℂ} (hc : c ≠ 0) (z : ℂ) : c ^ z ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hc]
  exact Complex.exp_ne_zero _

/-- From `NewformFE2`, a newform of weight `2`, trivial character and level `M` whose coefficients
are those of `E_l` gives `RootNumberAt (E_l) M ε` with `ε = ±1`. -/
theorem rootNumberAt_of_newform {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (h3 : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p)
    {M : ℕ} [NeZero M] (g : HeckeRing.GL2.Newform M 2) (hχ : g.χ = 1)
    (hco : ∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ)) :
    ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve l) M w := by
  obtain ⟨ε, hε, Λ, hΛd, hΛeq, hΛfe⟩ := hNFE M g hχ
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h2π : (2 * ↑Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  set F : ℂ → ℂ := fun s => Λ s * ((M : ℂ) ^ (s / 2))⁻¹ * ((2 * ↑Real.pi : ℂ) ^ (-s))⁻¹ *
    (Complex.Gamma s)⁻¹ with hF
  have hFd : Differentiable ℂ F := by
    have h1 : Differentiable ℂ fun s : ℂ => ((M : ℂ) ^ (s / 2))⁻¹ := by
      refine Differentiable.inv (fun s => ?_) (fun s => cpow_ne_zero_of_ne_zero hM0 _)
      exact ((differentiable_id.div_const 2) s).const_cpow (Or.inl hM0)
    have h2 : Differentiable ℂ fun s : ℂ => ((2 * ↑Real.pi : ℂ) ^ (-s))⁻¹ := by
      refine Differentiable.inv (fun s => ?_) (fun s => cpow_ne_zero_of_ne_zero h2π _)
      exact (differentiable_id.neg s).const_cpow (Or.inl h2π)
    exact ((hΛd.mul h1).mul h2).mul Complex.differentiable_one_div_Gamma
  -- `completedL M F = Λ` on `Re s > 0`
  have hcomp : ∀ s : ℂ, 0 < s.re → completedL M F s = Λ s := by
    intro s hs
    have hΓ := Complex.Gamma_ne_zero_of_re_pos hs
    have hc1 := cpow_ne_zero_of_ne_zero hM0 (s / 2)
    have hc2 := cpow_ne_zero_of_ne_zero h2π (-s)
    simp only [completedL, hF]
    field_simp
  -- `F = L(E_l, ·)` on `Re s > 2`
  have hF2 : ∀ s : ℂ, 2 < s.re → F s = (Ecurve l).LSeries s := by
    intro s hs
    have hΓ := Complex.Gamma_ne_zero_of_re_pos (by linarith : (0 : ℝ) < s.re)
    have hc1 := cpow_ne_zero_of_ne_zero hM0 (s / 2)
    have hc2 := cpow_ne_zero_of_ne_zero h2π (-s)
    have hL : LSeries (fun n => coeffN g n) s = (Ecurve l).LSeries s := by
      rw [WeierstrassCurve.LSeries]
      exact LSeries_congr (fun {n} hn => by rw [hco n (Nat.pos_of_ne_zero hn)]; rfl) s
    simp only [hF]
    rw [hΛeq s hs, ← hL]
    field_simp
  -- the identity theorem on `Re s > 3/2`
  have hH := hasse_sq_of_milne94 hM94
  have habs : LSeries.abscissaOfAbsConv (fun n => (((Ecurve l).LFunction n : ℤ) : ℂ)) ≤
      ((3 / 2 : ℝ) : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy => ?_
    refine LSeriesSummable_curve hl hsf h2 h3 hH ?_
    rw [Complex.ofReal_re]
    exact_mod_cast hy
  set U : Set ℂ := {s : ℂ | 3 / 2 < s.re} with hU
  have hFU : AnalyticOnNhd ℂ F U := fun s _ => hFd.analyticAt s
  have hLU : AnalyticOnNhd ℂ (Ecurve l).LSeries U := by
    have hsub : U ⊆ {s : ℂ | LSeries.abscissaOfAbsConv
        (fun n => (((Ecurve l).LFunction n : ℤ) : ℂ)) < (s.re : EReal)} := by
      intro s hs
      have hs' : (3 / 2 : ℝ) < s.re := hs
      exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs')
    exact (LSeries_analyticOnNhd (fun n => (((Ecurve l).LFunction n : ℤ) : ℂ))).mono hsub
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
  have h3U : (3 : ℂ) ∈ U := by
    show (3 / 2 : ℝ) < (3 : ℂ).re
    norm_num
  have hev : F =ᶠ[nhds (3 : ℂ)] (Ecurve l).LSeries := by
    have hopen : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with s hs
    exact hF2 s hs
  have heq := hFU.eqOn_of_preconnected_of_eventuallyEq hLU hUc h3U hev
  refine ⟨ε, hε, Nat.pos_of_ne_zero (NeZero.ne M), F, ⟨hFd, fun s hs => heq hs⟩, ?_⟩
  intro s hs0 hs2
  have hs0' : 0 < (2 - s).re := by
    rw [Complex.sub_re]
    norm_num
    linarith
  rw [hcomp (2 - s) hs0', hcomp s hs0, hΛfe s]

/-! ### `hFE`, the level and its multiplicative primes -/

/-- The newform of `E_l` with its root-number statement. -/
theorem exists_newform_rootNumber
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (M : ℕ) (_ : NeZero M) (g : HeckeRing.GL2.Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ)) ∧
      ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve l) M w := by
  obtain ⟨M, hM, g, hχ, -, hiff, hco⟩ := strongNewform_of_rows_odd bcdtThmAPrinted ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l
  exact ⟨M, hM, g, hχ, hiff, hco, rootNumberAt_of_newform hl hsf h2l h3l hNFE hM94 g hχ hco⟩

/-- **`hFE`**: `L(E_l, s)` has a root number `w = ±1` at some level `N`. -/
theorem hFE_proved
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (N : ℕ) (w : ℤ), (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve l) N w := by
  obtain ⟨M, -, -, -, -, -, w, hw, hroot⟩ := exists_newform_rootNumber bcdtThmAPrinted ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l hNFE hM94
  exact ⟨M, w, hw, hroot⟩

/-- The level of the newform of `E_l` is `ellNW`. -/
theorem newform_level_eq_ellNW
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (M : ℕ) (_ : NeZero M) (g : HeckeRing.GL2.Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ)) ∧
      M = ellNW (hFE_proved bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE hM94) := by
  obtain ⟨M, hM, g, hχ, hiff, hco, w, hw, hroot⟩ := exists_newform_rootNumber bcdtThmAPrinted
    ddtProp212a serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
    carayolThmAFrob l hl hsf h2l h3l hNFE hM94
  have hw0 : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  exact ⟨M, hM, g, hχ, hiff, hco, ellNW_unique _ hroot hw0⟩

/-- **`hNW`**: every prime of `ellBadSet l` divides `2 · ellNW`. -/
theorem hNW_proved
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∀ p : ℕ, p.Prime → p ∈ ellBadSet l →
      p ∣ 2 * ellNW (hFE_proved bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE hM94) := by
  intro p hp hpS
  obtain ⟨M, -, -, -, hiff, -, hMeq⟩ := newform_level_eq_ellNW bcdtThmAPrinted ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l hNFE hM94
  rw [← hMeq]
  have hpF : Fact p.Prime := ⟨hp⟩
  simp only [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Nat.mem_primeFactors] at hpS
  rcases hpS with (rfl | rfl) | ⟨-, hpl, -⟩
  · exact dvd_mul_right 2 M
  · exact dvd_mul_of_dvd_right ((hiff 3 hpF).mpr
      (curve_hasMultiplicativeReduction_three h3l hpF).not_hasGoodReduction) 2
  · exact dvd_mul_of_dvd_right ((hiff p hpF).mpr
      (fun h => curve_not_semistable l p hpF (Or.inr hpl) (Or.inl h))) 2

/-- **The level at multiplicative primes**: `p ∣ ellNW` and `p² ∤ ellNW`. -/
theorem ellNW_levelMult
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.HasMultiplicativeReduction ℤ_[p] ((Ecurve l).baseChange ℚ_[p]) →
        p ∣ ellNW (hFE_proved bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
            serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE hM94) ∧
          ¬ p ^ 2 ∣ ellNW (hFE_proved bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae
            alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE
            hM94) := by
  intro p hpF hmult
  obtain ⟨M, hM, g, hχ, hiff, hco, hMeq⟩ := newform_level_eq_ellNW bcdtThmAPrinted ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l hNFE hM94
  rw [← hMeq]
  have hp := hpF.out
  have hpM : p ∣ M := (hiff p hpF).mpr hmult.not_hasGoodReduction
  refine ⟨hpM, ?_⟩
  -- the only prime of multiplicative reduction is `3`
  have hp3 : p = 3 := by
    by_contra hne
    have hp2l : ¬ (p = 2 ∨ p ∣ l) := fun h =>
      curve_not_semistable l p hpF h (Or.inr hmult)
    have hp6 : ¬ p ∣ 6 * l := by
      intro hdvd
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h6 | hpl
      · have h6' : p ∣ 2 * 3 := h6
        rcases (Nat.Prime.dvd_mul hp).mp h6' with h | h
        · exact hp2l (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
        · exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      · exact hp2l (Or.inr hpl)
    exact absurd (curve_hasGoodReduction l p hpF hp6) hmult.not_hasGoodReduction
  subst hp3
  intro h9
  have hM0 : M ≠ 0 := NeZero.ne M
  have hfac : 2 ≤ M.factorization 3 := (Nat.Prime.pow_dvd_iff_le_factorization hp hM0).mp h9
  have h0 := ((alThm3 1 le_rfl M g hχ).2 3 hp hpM).2.2.1 hfac
  have ha3 : (((Ecurve l).LFunction 3 : ℤ) : ℂ) ≠ 0 := by
    rcases (show l % 3 = 1 ∨ l % 3 = 2 by omega) with h1 | h1
    · rw [show (Ecurve l).LFunction 3 = -1 from curve_LFunction_three_of_mod3_one hl hsf h2l h1]
      norm_num
    · rw [show (Ecurve l).LFunction 3 = 1 from curve_LFunction_three_of_mod3 hl hsf h2l h1]
      norm_num
  exact ha3 ((hco 3 (by norm_num)).symm.trans h0)

/-! ### The forms under `Adm l` -/

/-- `hFE_proved` under `Adm l`. -/
theorem hFE_proved_adm
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l)
    (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (N : ℕ) (w : ℤ), (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve l) N w :=
  hFE_proved bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega) hNFE hM94

/-- `hNW_proved` under `Adm l`. -/
theorem hNW_proved_adm
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l)
    (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∀ p : ℕ, p.Prime → p ∈ ellBadSet l →
      p ∣ 2 * ellNW (hFE_proved_adm bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae
        alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm hNFE hM94) :=
  hNW_proved bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega) hNFE hM94

/-- `ellNW_levelMult` under `Adm l`. -/
theorem ellNW_levelMult_adm
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l)
    (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.HasMultiplicativeReduction ℤ_[p] ((Ecurve l).baseChange ℚ_[p]) →
        p ∣ ellNW (hFE_proved_adm bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae
            alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm hNFE hM94) ∧
          ¬ p ^ 2 ∣ ellNW (hFE_proved_adm bcdtThmAPrinted ddtProp212a serre1972Sec56a
            ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm hNFE
            hM94) :=
  ellNW_levelMult bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega) hNFE hM94

end ZInQ.Manuscript.RC.Even.NewformLevel
