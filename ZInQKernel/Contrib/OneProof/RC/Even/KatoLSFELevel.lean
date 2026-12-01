import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteATwist
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSEulerProduct

/-!
# The level of the functional equation of `L(E, s)`

A completed `L`-function `Λ_N(s) = N^{s/2} (2π)^{-s} Γ(s) F(s)` of an elliptic curve `E/ℚ` (with `F` an entire
continuation of Mathlib's `L`-series of `E`) satisfies a functional equation `Λ_N(2 − s) = w Λ_N(s)` on the
critical strip, with `w ≠ 0`, for **at most one level** `N` (`rootNumberAt_level_unique`, PROVED). The proof:

* the entire continuation is unique (identity theorem; `isLContinuation_unique`);
* it is not identically zero, because Mathlib's `L`-series of `E` is not eventually zero along the real axis. Its
  first coefficient is `1` (`LFunction_one`), and it converges absolutely for `Re s > 3`;
* so it has two real non-zeros `σ₁ ≠ σ₂` in the strip `0 < σ < 2` (`exists_two_real_ne_zero`, from the
  isolated zeros of an analytic function);
* comparing the two functional equations at `σ` gives `w N^{σ−1} = w' N'^{σ−1}`. At `σ₁` and `σ₂` this forces
  `N^{σ₁−σ₂} = N'^{σ₁−σ₂}`, hence `N = N'`.

So the level of the newform of `E_ℓ` can be *defined* as the level of the functional equation (`ellNW`), given the
existence leaf. Then any printed statement about the conductor of `E_ℓ` (which is the level of the functional
equation: Hecke, for the newform of Breuil–Conrad–Diamond–Taylor, with Carayol's level = conductor) is a statement
about `ellNW`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16KatoModular Filter Topology

/-- **Two entire continuations of `L(E, s)` agree** (PROVED): both are entire and agree with the `L`-series on the
open half-plane `Re s > 3/2`. -/
theorem isLContinuation_unique {E : WeierstrassCurve ℚ} {F F' : ℂ → ℂ} (hF : IsLContinuation E F)
    (hF' : IsLContinuation E F') : F = F' := by
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by
    show (3 / 2 : ℝ) < (2 : ℂ).re
    norm_num
  have hev : F =ᶠ[𝓝 (2 : ℂ)] F' := by
    filter_upwards [hopen.mem_nhds h2] with s hs
    rw [hF.2 s hs, hF'.2 s hs]
  have h := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (U := Set.univ)
    (fun z _ => hF.1.analyticAt z) (fun z _ => hF'.1.analyticAt z) isPreconnected_univ (Set.mem_univ (2 : ℂ))
    hev
  funext z
  exact h (Set.mem_univ z)

/-- **The first coefficient of `L(E, s)` is `1`** (PROVED): the constant term of every local power series is `1`. -/
theorem LFunction_one (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 := by
  have h := KatoLS.LFunction_prime_pow E ⟨2, Nat.prime_two⟩ 0
  rw [pow_zero] at h
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, WeierstrassCurve.localPowerSeries,
    PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]

/-- **Mathlib's `L`-series of `E` has a non-zero value at some real `σ > 3/2`** (PROVED): it is not eventually zero
along the real axis, because its first coefficient is `1` and it converges absolutely for `Re s > 3`. -/
theorem exists_LSeries_ne_zero (E : WeierstrassCurve ℚ) : ∃ σ : ℝ, 3 / 2 < σ ∧ E.LSeries σ ≠ 0 := by
  have hsum : LSeriesSummable (fun n => (E.LFunction n : ℂ)) (4 : ℂ) :=
    (KatoLS.LSeries_hasProd_localPoly E (s := 4) (by norm_num)).1
  have habs : LSeries.abscissaOfAbsConv (fun n => (E.LFunction n : ℂ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hsum.abscissaOfAbsConv_le
  have hne : ¬ (fun x : ℝ => LSeries (fun n => (E.LFunction n : ℂ)) x) =ᶠ[atTop] 0 := by
    rw [LSeries_eventually_eq_zero_iff']
    rintro (h | h)
    · have h1 := h 1 one_ne_zero
      rw [LFunction_one] at h1
      norm_num at h1
    · exact habs h
  obtain ⟨σ, hσ, hσ'⟩ := ((not_eventually.mp hne).and_eventually (eventually_gt_atTop (3 / 2 : ℝ))).exists
  exact ⟨σ, hσ', hσ⟩

/-- **An entire continuation of `L(E, s)` has no zeros near `3/2` other than possibly `3/2`** (PROVED): otherwise it
would vanish identically, while it agrees with the non-zero `L`-series at some real `σ > 3/2`. -/
theorem isLContinuation_eventually_ne_zero {E : WeierstrassCurve ℚ} {F : ℂ → ℂ} (hF : IsLContinuation E F) :
    ∀ᶠ z in 𝓝[{(3 / 2 : ℂ)}ᶜ] (3 / 2 : ℂ), F z ≠ 0 := by
  rcases (hF.1.analyticAt (3 / 2 : ℂ)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hzero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℂ) (U := Set.univ)
      (fun z _ => hF.1.analyticAt z) isPreconnected_univ (Set.mem_univ _) h
    obtain ⟨σ, hσ, hne⟩ := exists_LSeries_ne_zero E
    apply hne
    rw [← hF.2 σ (by simpa using hσ)]
    exact hzero (Set.mem_univ _)
  · exact h

/-- **Two distinct real points of the critical strip where an entire continuation of `L(E, s)` does not vanish**
(PROVED). -/
theorem exists_two_real_ne_zero {E : WeierstrassCurve ℚ} {F : ℂ → ℂ} (hF : IsLContinuation E F) :
    ∃ σ₁ σ₂ : ℝ, 0 < σ₁ ∧ σ₁ < 2 ∧ 0 < σ₂ ∧ σ₂ < 2 ∧ σ₁ ≠ σ₂ ∧ F σ₁ ≠ 0 ∧ F σ₂ ≠ 0 := by
  have h := isLContinuation_eventually_ne_zero hF
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  have hpt : ∀ δ : ℝ, 0 < δ → δ < ε → F ((3 / 2 + δ : ℝ) : ℂ) ≠ 0 := by
    intro δ hδ hδε
    refine hball ?_ ?_
    · rw [Complex.dist_eq]
      push_cast
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      exact hδε
    · intro hmem
      have h' : ((3 / 2 + δ : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) := by
        rw [Set.mem_singleton_iff] at hmem
        rw [hmem]
        push_cast
        rfl
      have := Complex.ofReal_injective h'
      linarith
  set δ := min ε (1 / 4) / 2 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by
    have : min ε (1 / 4) ≤ ε := min_le_left _ _
    linarith
  have hδq : δ ≤ 1 / 8 := by
    have : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
    linarith
  refine ⟨3 / 2 + δ, 3 / 2 + δ / 2, by linarith, by linarith, by linarith, by linarith, by linarith,
    hpt δ hδ0 hδε, hpt (δ / 2) (by linarith) (by linarith)⟩

/-- **At a real point of the strip where `F ≠ 0`, two functional equations compare their levels** (PROVED):
`w N^{σ−1} = w' N'^{σ−1}`. -/
theorem rootNumberAt_compare {N N' : ℕ} {w w' : ℤ} {F : ℂ → ℂ} (hN : 0 < N) (hN' : 0 < N')
    (hFE : ∀ s : ℂ, 0 < s.re → s.re < 2 → completedL N F (2 - s) = (w : ℂ) * completedL N F s)
    (hFE' : ∀ s : ℂ, 0 < s.re → s.re < 2 → completedL N' F (2 - s) = (w' : ℂ) * completedL N' F s)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) (hF : F σ ≠ 0) :
    (w : ℝ) * (N : ℝ) ^ (σ - 1) = (w' : ℝ) * (N' : ℝ) ^ (σ - 1) := by
  have e1 := hFE σ (by simpa using hσ0) (by simpa using hσ2)
  have e2 := hFE' σ (by simpa using hσ0) (by simpa using hσ2)
  simp only [completedL] at e1 e2
  -- the real powers of the levels
  have hc : ∀ (M : ℕ) (t : ℝ), (M : ℂ) ^ ((t : ℂ) / 2) = (((M : ℝ) ^ (t / 2) : ℝ) : ℂ) := by
    intro M t
    rw [Complex.ofReal_cpow (Nat.cast_nonneg M)]
    push_cast
    rfl
  have hc2 : ∀ (M : ℕ), (M : ℂ) ^ ((2 - (σ : ℂ)) / 2) = (((M : ℝ) ^ ((2 - σ) / 2) : ℝ) : ℂ) := by
    intro M
    rw [← hc M (2 - σ)]
    push_cast
    rfl
  rw [hc2 N, hc N σ] at e1
  rw [hc2 N', hc N' σ] at e2
  set Y : ℂ := (2 * Real.pi : ℂ) ^ (-(σ : ℂ)) * Complex.Gamma σ * F σ with hYdef
  set X : ℂ := (2 * Real.pi : ℂ) ^ (-(2 - (σ : ℂ))) * Complex.Gamma (2 - σ) * F (2 - σ) with hXdef
  have hY : Y ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hF
    · have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)
    · exact Complex.Gamma_ne_zero_of_re_pos (by simpa using hσ0)
  set a₁ : ℝ := (N : ℝ) ^ ((2 - σ) / 2)
  set b₁ : ℝ := (N : ℝ) ^ (σ / 2)
  set a₂ : ℝ := (N' : ℝ) ^ ((2 - σ) / 2)
  set b₂ : ℝ := (N' : ℝ) ^ (σ / 2)
  have e1' : (a₁ : ℂ) * X = (w : ℂ) * ((b₁ : ℂ) * Y) := by
    rw [hXdef, hYdef]
    linear_combination e1
  have e2' : (a₂ : ℂ) * X = (w' : ℂ) * ((b₂ : ℂ) * Y) := by
    rw [hXdef, hYdef]
    linear_combination e2
  have hmul : (((w : ℝ) * b₁ * a₂ - (w' : ℝ) * b₂ * a₁ : ℝ) : ℂ) * Y = 0 := by
    push_cast
    linear_combination (-(a₂ : ℂ)) * e1' + (a₁ : ℂ) * e2'
  have hreal : (w : ℝ) * b₁ * a₂ = (w' : ℝ) * b₂ * a₁ := by
    have h0 := (mul_eq_zero.mp hmul).resolve_right hY
    have h0' : (w : ℝ) * b₁ * a₂ - (w' : ℝ) * b₂ * a₁ = 0 := by exact_mod_cast h0
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN'pos : (0 : ℝ) < N' := by exact_mod_cast hN'
  have ha₁ : 0 < a₁ := Real.rpow_pos_of_pos hNpos _
  have ha₂ : 0 < a₂ := Real.rpow_pos_of_pos hN'pos _
  have hq₁ : b₁ / a₁ = (N : ℝ) ^ (σ - 1) := by
    rw [← Real.rpow_sub hNpos]
    ring_nf
  have hq₂ : b₂ / a₂ = (N' : ℝ) ^ (σ - 1) := by
    rw [← Real.rpow_sub hN'pos]
    ring_nf
  rw [← hq₁, ← hq₂]
  field_simp
  linarith

/-- **The level of the functional equation of `L(E, s)` is unique** (PROVED): if `Λ_N(2 − s) = w Λ_N(s)` and
`Λ_{N'}(2 − s) = w' Λ_{N'}(s)` on the critical strip, with `w ≠ 0`, then `N = N'`. -/
theorem rootNumberAt_level_unique {E : WeierstrassCurve ℚ} {N N' : ℕ} {w w' : ℤ} (h : RootNumberAt E N w)
    (h' : RootNumberAt E N' w') (hw : w ≠ 0) : N = N' := by
  obtain ⟨hN, F, hF, hFE⟩ := h
  obtain ⟨hN', F', hF', hFE'⟩ := h'
  obtain rfl := isLContinuation_unique hF hF'
  obtain ⟨σ₁, σ₂, h1a, h1b, h2a, h2b, hne, hF1, hF2⟩ := exists_two_real_ne_zero hF
  have k1 := rootNumberAt_compare hN hN' hFE hFE' h1a h1b hF1
  have k2 := rootNumberAt_compare hN hN' hFE hFE' h2a h2b hF2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN'pos : (0 : ℝ) < N' := by exact_mod_cast hN'
  have hwR : (w : ℝ) ≠ 0 := by exact_mod_cast hw
  have hw'R : (w' : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at k1
    exact hwR ((mul_eq_zero.mp k1).resolve_right (Real.rpow_pos_of_pos hNpos _).ne')
  have hkey : (N : ℝ) ^ (σ₁ - σ₂) = (N' : ℝ) ^ (σ₁ - σ₂) := by
    have e : (σ₁ - σ₂) = (σ₁ - 1) - (σ₂ - 1) := by ring
    rw [e, Real.rpow_sub hNpos, Real.rpow_sub hN'pos]
    have hA := Real.rpow_pos_of_pos hNpos (σ₂ - 1)
    have hB := Real.rpow_pos_of_pos hN'pos (σ₂ - 1)
    rw [div_eq_div_iff hA.ne' hB.ne']
    have h3 : (w : ℝ) * (w' : ℝ) * ((N : ℝ) ^ (σ₁ - 1) * (N' : ℝ) ^ (σ₂ - 1)) =
        (w : ℝ) * (w' : ℝ) * ((N' : ℝ) ^ (σ₁ - 1) * (N : ℝ) ^ (σ₂ - 1)) := by
      linear_combination (w' : ℝ) * (N' : ℝ) ^ (σ₂ - 1) * k1 - (w' : ℝ) * (N' : ℝ) ^ (σ₁ - 1) * k2
    exact mul_left_cancel₀ (mul_ne_zero hwR hw'R) h3
  have hinj := Real.rpow_left_injOn (sub_ne_zero.mpr hne) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    (Nat.cast_nonneg N' : (0 : ℝ) ≤ N') hkey
  exact_mod_cast hinj

/-! ## The level of `E_ℓ` -/

/-- **The level of the newform of `E_ℓ`**, defined as the (unique, `ellNW_unique`) level of the functional equation of
`L(E_ℓ, s)`, given the existence leaf `hFE`. -/
def ellNW {ℓ : ℕ} (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve ℓ) N w) : ℕ :=
  hFE.choose

/-- The functional equation at `ellNW` (PROVED, by definition). -/
theorem ellNW_spec {ℓ : ℕ} (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve ℓ) N w) :
    ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve ℓ) (ellNW hFE) w :=
  hFE.choose_spec

/-- `ellNW` is positive (PROVED). -/
theorem ellNW_pos {ℓ : ℕ} (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve ℓ) N w) :
    0 < ellNW hFE := by
  obtain ⟨_, _, h⟩ := ellNW_spec hFE
  exact h.1

/-- **`ellNW` is the only level of a functional equation of `L(E_ℓ, s)`** (PROVED). -/
theorem ellNW_unique {ℓ : ℕ} (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve ℓ) N w)
    {N : ℕ} {w : ℤ} (h : RootNumberAt (Ecurve ℓ) N w) (hw : w ≠ 0) : N = ellNW hFE := by
  obtain ⟨_, _, h'⟩ := ellNW_spec hFE
  exact rootNumberAt_level_unique h h' hw

/-- **The functional equation of `E_ℓ` at a newform of level `ellNW`** (PROVED): the leaf `EllFunctionalEquation`
for any newform datum whose level is `ellNW`. -/
theorem ellFunctionalEquation_of_ellNW {ℓ : ℕ}
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve ℓ) N w) (W : KatoNewformRep (Ecurve ℓ))
    (hW : W.N = ellNW hFE) : EllFunctionalEquation ℓ W := by
  rw [EllFunctionalEquation, hW]
  exact ellNW_spec hFE

end ZInQ.Manuscript.RC.Even.ExpStar
