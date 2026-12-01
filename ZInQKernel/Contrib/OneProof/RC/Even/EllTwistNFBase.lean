import ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwistCoeff

/-!
# Twists of `E_l`: root numbers of coefficient series and continuations

Infrastructure for the newform forms of the twist leaves (Bump–Friedberg–Hoffstein and Li at the
newforms of `E_l`):
- `qtwist_ecurve_eq_ecurve`: `E_ℓ^{D₀} = E_{D₀ ℓ}` as Weierstrass curves;
- `CoeffRootNumberAt a N w`: the coefficient series `a` has root number `w` at level `N`, in the
  completed form of `RootNumberAt` (an entire `F` summing the series on `Re s > 2`);
- `isLContinuation_of_eq_two`: an entire function agreeing with `L(E, s)` on `Re s > 2` continues it
  on `Re s > 3/2` when the series converges absolutely there (identity theorem);
- the conversions between `RootNumberAt` of a curve and `CoeffRootNumberAt` of a series with the
  same `L`-function on `Re s > 2`;
- `LSeriesSummable_qtwist_curve`: `L(E_l^D, s)` converges absolutely for `Re s > 3/2`
  (`|a_n(E_l^D)| ≤ |a_n(E_l)|` by the twisted-coefficient identity, and the Hasse bound).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.TwistNF

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.ExpStar
open ZInQ.Manuscript.RC.Even.NewformLevel

/-- `E_ℓ^{D₀} = E_{D₀ ℓ}`: the quadratic twist of `y² = x³ + 2ℓx² − 3ℓ²x` by `D₀`. -/
theorem qtwist_ecurve_eq_ecurve (ℓ D₀ : ℕ) : qtwist (Ecurve ℓ) ((D₀ : ℤ) : ℚ) = Ecurve (D₀ * ℓ) := by
  simp only [qtwist, Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.mk.injEq]
  push_cast
  refine ⟨trivial, ?_, trivial, ?_, ?_⟩ <;> ring

/-- **The coefficient series `a` has root number `w` at level `N`**: an entire `F` with
`F(s) = Σ a_n n^{-s}` (absolutely convergent) on `Re s > 2` and `Λ_N(2 − s) = w Λ_N(s)` on
`0 < Re s < 2`, `Λ_N = completedL N F` (the completed form of `RootNumberAt`). -/
def CoeffRootNumberAt (a : ℕ → ℂ) (N : ℕ) (w : ℂ) : Prop :=
  0 < N ∧ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 2 < s.re → LSeriesHasSum a s (F s)) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 2 → completedL N F (2 - s) = w * completedL N F s

/-- **Extension from `Re s > 2` to `Re s > 3/2`**: an entire `G` agreeing with `L(E, s)` on
`Re s > 2` is a continuation of `L(E, s)` when the series converges absolutely on `Re s > 3/2`. -/
theorem isLContinuation_of_eq_two {E : WeierstrassCurve ℚ} {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n => ((E.LFunction n : ℤ) : ℂ)) s)
    (h2 : ∀ s : ℂ, 2 < s.re → G s = E.LSeries s) : IsLContinuation E G := by
  refine ⟨hG, ?_⟩
  have habs : LSeries.abscissaOfAbsConv (fun n => ((E.LFunction n : ℤ) : ℂ)) ≤
      ((3 / 2 : ℝ) : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy => ?_
    refine hsum _ ?_
    rw [Complex.ofReal_re]
    exact_mod_cast hy
  set U : Set ℂ := {s : ℂ | 3 / 2 < s.re} with hU
  have hGU : AnalyticOnNhd ℂ G U := fun s _ => hG.analyticAt s
  have hLU : AnalyticOnNhd ℂ E.LSeries U := by
    have hsub : U ⊆ {s : ℂ | LSeries.abscissaOfAbsConv
        (fun n => ((E.LFunction n : ℤ) : ℂ)) < (s.re : EReal)} := by
      intro s hs
      have hs' : (3 / 2 : ℝ) < s.re := hs
      exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs')
    exact (LSeries_analyticOnNhd (fun n => ((E.LFunction n : ℤ) : ℂ))).mono hsub
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
  have h3U : (3 : ℂ) ∈ U := by
    show (3 / 2 : ℝ) < (3 : ℂ).re
    norm_num
  have hev : G =ᶠ[nhds (3 : ℂ)] E.LSeries := by
    have hopen : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with s hs
    exact h2 s hs
  intro s hs
  exact hGU.eqOn_of_preconnected_of_eventuallyEq hLU hUc h3U hev hs

/-- A coefficient series with root number `w` at level `N` and the `L`-function of `E` on
`Re s > 2` gives `E` the root number `w` at level `N`. -/
theorem rootNumberAtC_of_coeffRootNumberAt {E : WeierstrassCurve ℚ} {a : ℕ → ℂ} {N : ℕ} {w : ℂ}
    (h : CoeffRootNumberAt a N w)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n => ((E.LFunction n : ℤ) : ℂ)) s)
    (hLa : ∀ s : ℂ, 2 < s.re → LSeries a s = E.LSeries s) : RootNumberAtC E N w := by
  obtain ⟨hN, F, hFd, hFs, hFE⟩ := h
  refine ⟨hN, F, isLContinuation_of_eq_two hFd hsum fun s hs => ?_, hFE⟩
  rw [← hLa s hs, (hFs s hs).LSeries_eq]

/-- `rootNumberAtC_of_coeffRootNumberAt` for an integer root number. -/
theorem rootNumberAt_of_coeffRootNumberAt {E : WeierstrassCurve ℚ} {a : ℕ → ℂ} {N : ℕ} {w : ℤ}
    (h : CoeffRootNumberAt a N w)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n => ((E.LFunction n : ℤ) : ℂ)) s)
    (hLa : ∀ s : ℂ, 2 < s.re → LSeries a s = E.LSeries s) : RootNumberAt E N w :=
  rootNumberAt_of_rootNumberAtC (rootNumberAtC_of_coeffRootNumberAt h hsum hLa)

/-- A root number of `E` gives the same root number to a coefficient series with the `L`-function of
`E` on `Re s > 2`, absolutely convergent there. -/
theorem coeffRootNumberAt_of_rootNumberAt {E : WeierstrassCurve ℚ} {a : ℕ → ℂ} {N : ℕ} {w : ℤ}
    (h : RootNumberAt E N w) (hsum : ∀ s : ℂ, 2 < s.re → LSeriesSummable a s)
    (hLa : ∀ s : ℂ, 2 < s.re → LSeries a s = E.LSeries s) : CoeffRootNumberAt a N w := by
  obtain ⟨hN, F, ⟨hFd, hFL⟩, hFE⟩ := h
  refine ⟨hN, F, hFd, fun s hs => ?_, hFE⟩
  have hF : F s = LSeries a s := by
    rw [hFL s (by linarith), hLa s hs]
  rw [hF]
  exact (hsum s hs).LSeriesHasSum

/-- `|(D/n)| ≤ 1`. -/
theorem norm_jacobiSym_le (D : ℤ) (n : ℕ) : ‖((jacobiSym D n : ℤ) : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy D n with h | h | h <;> rw [h] <;> simp

/-- **`L(E_l^D, s)` converges absolutely for `Re s > 3/2`**, for `lD` squarefree and odd, under the
Hasse bound for `E_l`. -/
theorem LSeriesSummable_qtwist_curve {l : ℕ} (hl : 0 < l) (hsf : Squarefree l) (h2 : ¬ 2 ∣ l)
    (h3 : ¬ 3 ∣ l)
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ l).Δ →
      ellTraceOfFrob (ecurveZ l) p ^ 2 ≤ 4 * (p : ℤ))
    {D : ℤ} (hsq : Squarefree ((l : ℤ) * D)) (hodd : Odd ((l : ℤ) * D)) {s : ℂ}
    (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n => (((qtwist (Ecurve l) (D : ℚ)).LFunction n : ℤ) : ℂ)) s := by
  have hE := LSeriesSummable_curve hl hsf h2 h3 hH hs
  refine Summable.of_norm_bounded (summable_norm_iff.mpr hE) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [TwistCoeff.LFunction_qtwist_ecurve l D hsq hodd n, Int.cast_mul, norm_mul]
  calc ‖((jacobiSym D n : ℤ) : ℂ)‖ * ‖(((Ecurve l).LFunction n : ℤ) : ℂ)‖
      ≤ 1 * ‖(((Ecurve l).LFunction n : ℤ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (norm_jacobiSym_le D n) (norm_nonneg _)
    _ = _ := one_mul _

end ZInQ.Manuscript.RC.Even.TwistNF
