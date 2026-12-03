import ZInQKernel.Contrib.OneProof.RC.CMBranch.MinpolyDescent

/-! The orbit polynomial of a holomorphic level-`N` function whose expansion generates the level-`N`
field has coefficients that are rational functions of `j` over `ℚ`; at every point of the upper
half-plane its coefficients lie in `ℚ(j(τ))`. -/

noncomputable section

open Filter Topology Function UpperHalfPlane Polynomial Matrix ModularCurve IntermediateField
open scoped MatrixGroups
open ZInQ.Manuscript.RC.ModFnField ZInQ.Manuscript.RC.ModFnClassify

namespace ZInQ.Manuscript.RC.CMBranch

/-- Coefficients of a finite product of linear factors inherit any property of functions that is
closed under constants, subtraction and products. -/
theorem coeff_prod_X_sub_C_closed {α ι : Type*} (s : Finset ι) (g : ι → α → ℂ)
    (P : (α → ℂ) → Prop) (hC : ∀ c : ℂ, P (fun _ => c))
    (hsub : ∀ {f g : α → ℂ}, P f → P g → P (fun z => f z - g z))
    (hmul : ∀ {f g : α → ℂ}, P f → P g → P (fun z => f z * g z))
    (hg : ∀ i ∈ s, P (g i)) (n : ℕ) :
    P (fun z => (∏ i ∈ s, (X - C (g i z))).coeff n) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simpa only [Finset.prod_empty] using hC ((1 : ℂ[X]).coeff n)
  | insert a s ha ih =>
    have hs := fun n => ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) n
    have ha' := hg a (Finset.mem_insert_self a s)
    have hprod (z : α) :
        (∏ i ∈ insert a s, (X - C (g i z))) =
          (∏ i ∈ s, (X - C (g i z))) * (X - C (g a z)) :=
      (Finset.prod_insert ha).trans (mul_comm _ _)
    cases n with
    | zero =>
      simpa only [hprod, mul_coeff_zero, coeff_sub, coeff_C_zero, coeff_X_zero, zero_sub] using
        hmul (hs 0) (hsub (hC 0) ha')
    | succ n =>
      simpa only [hprod, coeff_mul_X_sub_C] using hsub (hs n) (hmul (hs (n + 1)) ha')

/-- The translates of a holomorphic function by `SL₂(ℤ)` are holomorphic. -/
theorem translate_analytic {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g upperDomain) (σ : SL(2, ℤ)) :
    AnalyticOnNhd ℂ (fun w => g (σ • ofComplex w : ℍ)) upperDomain := by
  intro z hz
  let τ : ℍ := ⟨z, hz⟩
  let A := Matrix.SpecialLinearGroup.mapGL ℝ σ
  have hA : 0 < A.val.det := by
    change 0 < (A.det : ℝ)
    rw [show A.det = 1 from Matrix.SpecialLinearGroup.det_mapGL σ]
    norm_num
  have h₁ : AnalyticAt ℂ (fun w => ((σ • ofComplex w : ℍ) : ℂ)) z := τ.analyticAt_smul hA
  have h₂ := hg (σ • τ : ℍ) (σ • τ : ℍ).im_pos
  rw [show τ = ofComplex z from (ofComplex_apply_of_im_pos hz).symm] at h₂
  exact AnalyticAt.comp (g := g) (f := fun w => ((σ • ofComplex w : ℍ) : ℂ)) h₂ h₁

/-- The orbit coefficients of a holomorphic level function are holomorphic. -/
theorem orbitCoeff_analytic {N : ℕ} [NeZero N] {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g upperDomain) (hi : LevelInvariant N g) (n : ℕ) :
    AnalyticOnNhd ℂ (fun z => (orbitPoly hi (ofComplex z)).coeff n) upperDomain := by
  classical
  let := Fintype.ofFinite (LevelCosets N)
  have hval (c : LevelCosets N) :
      AnalyticOnNhd ℂ (fun z => orbitValue hi c (ofComplex z)) upperDomain := by
    induction c using Quotient.inductionOn with
    | _ σ => exact translate_analytic hg σ
  unfold orbitPoly
  exact coeff_prod_X_sub_C_closed Finset.univ (fun c z => orbitValue hi c (ofComplex z))
    (fun f => AnalyticOnNhd ℂ f upperDomain) (fun c z _ => analyticAt_const)
    (fun hf hg z hz => (hf z hz).sub (hg z hz)) (fun hf hg z hz => (hf z hz).mul (hg z hz))
    (fun c _ => hval c) n

/-- **Rational orbit coefficients.** If a meromorphic level-`N` function `g` with growth at every
cusp is realized by the complexification of a rational series `s` that generates the level-`N`
field over `ℚ(j(q))`, then every coefficient of its orbit polynomial is realized by the
complexification of an element of `ℚ(j(q))`. -/
theorem orbitCoeff_realized_rat {N : ℕ} [NeZero N] {g : ℂ → ℂ} {s : LaurentSeries ℚ}
    (hg : MeromorphicOn g upperDomain) (hi : LevelInvariant N g)
    (ha' : ∀ σ : SL(2, ℤ), ∀ᶠ z : ℂ in comap Complex.im atTop,
      DifferentiableAt ℂ (fun w => g (σ • ofComplex w : ℍ)) z)
    (hb' : ∀ σ : SL(2, ℤ), CuspGrowth 1 (fun τ => g (σ • τ : ℍ)))
    (hs : Realizes (complexify s) (fun τ => g τ))
    (hsN : s ∈ modularFunctionField N)
    (hgen : jqN N ∈ IntermediateField.adjoin ℚ ({jq, s} : Set (LaurentSeries ℚ))) (n : ℕ) :
    ∃ b ∈ ratJField, Realizes (complexify b) (fun τ => (orbitPoly hi τ).coeff n) := by
  classical
  let d := Nat.card (LevelCosets N)
  let F (k : ℕ) (z : ℂ) := (orbitPoly hi (ofComplex z)).coeff k
  have hex (k : ℕ) : ∃ a : complexJField, Realizes a (fun τ => F k τ) := by
    obtain ⟨hm, hinv, hcusp⟩ := orbitCoefficient_cusp_of_growth hg hi ha' hb' k
    obtain ⟨a, ha⟩ := cuspGerm_realizes hcusp
    exact ⟨⟨a, realizes_mem_complexJField hm hinv hcusp ha⟩, ha⟩
  choose a ha using hex
  have hF (k : ℕ) (τ : ℍ) : F k τ = (orbitPoly hi τ).coeff k := by
    simp only [F, ofComplex_apply]
  by_cases hnd : d < n
  · refine ⟨0, ratJField.zero_mem, ?_⟩
    have hz : (fun τ : ℍ => (orbitPoly hi τ).coeff n) = fun _ => (0 : ℂ) := by
      funext τ
      apply coeff_eq_zero_of_natDegree_lt
      rw [(orbitPoly_monic_degree hi τ).2]
      exact hnd
    rw [hz, map_zero]
    simpa using Realizes.const (0 : ℂ)
  replace hnd : n ≤ d := not_lt.mp hnd
  let P : complexJField[X] := ∑ k ∈ Finset.range (d + 1), C (a k) * X ^ k
  have hPcoeff (k : ℕ) (hk : k ≤ d) : P.coeff k = a k := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · intro hk'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'
  have hp_le : P.natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    exact Finset.sum_eq_zero fun i hi => by
      have hh : k ≠ i := by have := Finset.mem_range.mp hi; omega
      simp [hh]
  have had : a d = 1 := by
    apply Subtype.ext
    apply Realizes.eq_of_eventuallyEq (ha d) (by simpa using Realizes.const 1)
    exact Eventually.of_forall fun τ => by
      have hP := orbitPoly_monic_degree hi τ
      show F d τ = 1
      rw [hF]
      rw [show d = (orbitPoly hi τ).natDegree from hP.2.symm]
      exact hP.1
  have hP : P.Monic := monic_of_natDegree_le_of_coeff_eq_one d hp_le
    ((hPcoeff d le_rfl).trans had)
  have hR : Realizes (aeval (complexify s) P) (fun τ => (orbitPoly hi τ).eval (g τ)) := by
    simp only [P, map_sum, map_mul, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
    refine (realizes_finsetSum (Finset.range (d + 1)) (fun i _ => (ha i).mul (hs.pow i))).mono
      fun τ hτ => ?_
    have hdt : (orbitPoly hi τ).natDegree < d + 1 := by
      rw [(orbitPoly_monic_degree hi τ).2]
      exact Nat.lt_succ_self d
    simpa only [hF, eval_eq_sum_range' hdt] using hτ
  have hr : aeval (complexify s) P = 0 :=
    Realizes.eq_of_eventuallyEq hR (by simpa using Realizes.const 0)
      (Eventually.of_forall (orbitPoly_root hi))
  obtain ⟨hintC, hmin, hdegC⟩ := minpoly_complexify_eq hsN hgen
  have hdvd : minpoly complexJField (complexify s) ∣ P := minpoly.dvd _ _ hr
  have hPeq : P = minpoly complexJField (complexify s) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintC) hP hdvd ?_
    rw [hdegC]
    exact hp_le.trans (card_levelCosets_le N)
  refine ⟨(minpoly ratJField s).coeff n, ((minpoly ratJField s).coeff n).2, ?_⟩
  have hcoeff : (a n : LaurentSeries ℂ) = complexify ((minpoly ratJField s).coeff n) := by
    have h1 : P.coeff n = ((minpoly ratJField s).map ratToComplexJ).coeff n := by
      rw [hPeq, hmin]
    rw [coeff_map, hPcoeff n hnd] at h1
    rw [h1, coe_ratToComplexJ]
  rw [← hcoeff]
  refine (ha n).mono fun τ hτ => ?_
  simpa only [hF] using hτ

/-- `complexify` commutes with evaluating a rational polynomial. -/
theorem complexify_aeval (p : ℚ[X]) (a : LaurentSeries ℚ) :
    complexify (aeval a p) = aeval (complexify a) (p.map (Rat.castHom ℂ)) := by
  rw [aeval_def, hom_eval₂, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext_rat _ _

theorem upperDomain_isPreconnected : IsPreconnected upperDomain :=
  (convex_halfSpace_im_gt 0).isPreconnected

/-- Holomorphic functions on the upper half-plane that agree near the cusp agree everywhere. -/
theorem eqOn_of_eventuallyEq {u v : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u upperDomain)
    (hv : AnalyticOnNhd ℂ v upperDomain)
    (huv : (fun τ : ℍ => u τ) =ᶠ[atImInfty] fun τ => v τ) : Set.EqOn u v upperDomain := by
  obtain ⟨T, hT⟩ := (atImInfty_mem _).mp huv
  let z₀ : ℂ := ⟨0, max T 0 + 1⟩
  have hz₀ : z₀ ∈ upperDomain := by
    change (0 : ℝ) < max T 0 + 1
    positivity
  refine hu.eqOn_of_preconnected_of_eventuallyEq hv upperDomain_isPreconnected hz₀ ?_
  have hopen : IsOpen {z : ℂ | max T 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hopen.mem_nhds (show max T 0 < z₀.im by simp [z₀])] with z hz
  have hz0 : 0 < z.im := lt_of_le_of_lt (le_max_right _ _) hz
  exact hT ⟨z, hz0⟩ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hz))

theorem polyJ_analytic (r : ℂ[X]) :
    AnalyticOnNhd ℂ (fun z => r.eval (jFunction z)) upperDomain := fun z hz =>
  AnalyticAt.comp (g := fun x => r.eval x) (f := jFunction)
    ((Polynomial.differentiable r).analyticAt _) (X0Model.analyticOn_j z hz)

/-- A holomorphic function realized by an element of `ℚ(j(q))` satisfies a polynomial identity
`F · D(j) = P(j)` on the whole upper half-plane. -/
theorem identity_of_realized {F : ℂ → ℂ} {b : LaurentSeries ℚ}
    (hF : AnalyticOnNhd ℂ F upperDomain) (hb : b ∈ ratJField)
    (hR : Realizes (complexify b) (fun τ => F τ)) :
    ∃ P D : ℚ[X], D ≠ 0 ∧ ∀ z ∈ upperDomain,
      F z * (D.map (Rat.castHom ℂ)).eval (jFunction z) =
        (P.map (Rat.castHom ℂ)).eval (jFunction z) := by
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) (α := jq) b).mp hb
  by_cases hq0 : aeval jq q = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    have hb0 : b = 0 := by rw [hpq, hq0, div_zero]
    have h0 : Realizes (complexify b) (fun _ => (0 : ℂ)) := by
      rw [hb0, map_zero]
      simpa using Realizes.const (0 : ℂ)
    have hF0 := eqOn_of_eventuallyEq hF (fun z _ => analyticAt_const)
      (by filter_upwards [hR, h0] with τ h1 h2; exact h1.unique h2)
    intro z hz
    simp [hF0 hz]
  have hq : q ≠ 0 := by
    rintro rfl
    exact hq0 (map_zero _)
  refine ⟨p, q, hq, ?_⟩
  have hb' : b * aeval jq q = aeval jq p := by
    rw [hpq]
    field_simp
  have hser : complexify b * aeval (jqModC ℂ) (q.map (Rat.castHom ℂ)) =
      aeval (jqModC ℂ) (p.map (Rat.castHom ℂ)) := by
    rw [← complexify_jq, ← complexify_aeval, ← complexify_aeval, ← map_mul, hb']
  have hmulR := hR.mul (realizes_complexPolynomial realizes_j (q.map (Rat.castHom ℂ)))
  rw [hser] at hmulR
  refine eqOn_of_eventuallyEq (fun z hz => (hF z hz).mul (polyJ_analytic _ z hz))
    (polyJ_analytic _) ?_
  filter_upwards [hmulR, realizes_complexPolynomial realizes_j (p.map (Rat.castHom ℂ))]
    with σ h1 h2
  exact h1.unique h2

/-- **Values in `ℚ(j(τ))`.** A holomorphic function satisfying `F · D(j) = P(j)` on the upper
half-plane, with `D ≠ 0`, takes values in `ℚ(j(τ))` at every point. -/
theorem mem_adjoin_of_identity {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F upperDomain) {P D : ℚ[X]}
    (hD : D ≠ 0)
    (hid : ∀ z ∈ upperDomain, F z * (D.map (Rat.castHom ℂ)).eval (jFunction z) =
      (P.map (Rat.castHom ℂ)).eval (jFunction z)) (τ : ℍ) :
    F τ ∈ IntermediateField.adjoin ℚ ({X0Model.analyticJ τ} : Set ℂ) := by
  classical
  set g := gcd P D
  set P' := P / g
  set D' := D / g
  have hcop : IsCoprime P' D' := isCoprime_div_gcd_div_gcd hD
  have hgne : g ≠ 0 := fun h => hD ((gcd_eq_zero_iff P D).mp h).2
  have hgD : g * D' = D := EuclideanDomain.mul_div_cancel' hgne (gcd_dvd_right P D)
  have hgP : g * P' = P := EuclideanDomain.mul_div_cancel' hgne (gcd_dvd_left P D)
  let φ : ℚ[X] → ℂ → ℂ := fun r z => (r.map (Rat.castHom ℂ)).eval (jFunction z)
  obtain ⟨z₁, hz₁, hg₁⟩ : ∃ z₁ ∈ upperDomain, φ g z₁ ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have h0 : aeval (jqModC ℂ) (g.map (Rat.castHom ℂ)) = 0 :=
      Realizes.eq_of_eventuallyEq (realizes_complexPolynomial realizes_j _)
        (by simpa using Realizes.const (0 : ℂ)) (Eventually.of_forall fun τ => hcon τ τ.im_pos)
    exact transcendental_jqModC ℂ ⟨_, Polynomial.map_ne_zero hgne, h0⟩
  have hloc : (fun z => F z * φ D' z) =ᶠ[𝓝 z₁] fun z => φ P' z := by
    have hcont : ContinuousAt (φ g) z₁ := (polyJ_analytic _ z₁ hz₁).continuousAt
    filter_upwards [hcont.eventually_ne hg₁, isOpen_upperHalfPlaneSet.mem_nhds hz₁] with z hz hzH
    have h := hid z hzH
    rw [← hgD, ← hgP, Polynomial.map_mul, Polynomial.map_mul, eval_mul, eval_mul] at h
    exact mul_left_cancel₀ hz (by simp only [φ] at hz ⊢; linear_combination h)
  have hEq := (hF.mul (polyJ_analytic _)).eqOn_of_preconnected_of_eventuallyEq
    (polyJ_analytic _) upperDomain_isPreconnected hz₁ hloc
  have hτ : F τ * (D'.map (Rat.castHom ℂ)).eval (X0Model.analyticJ τ) =
      (P'.map (Rat.castHom ℂ)).eval (X0Model.analyticJ τ) := by
    simpa only [φ, jFunction, ofComplex_apply] using hEq τ.im_pos
  have hden : (D'.map (Rat.castHom ℂ)).eval (X0Model.analyticJ τ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hτ
    obtain ⟨u, v, huv⟩ := hcop
    have := congrArg (fun r : ℚ[X] => (r.map (Rat.castHom ℂ)).eval (X0Model.analyticJ τ)) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
      eval_one, ← hτ, h0, mul_zero, add_zero] at this
    exact zero_ne_one this
  have hmem (r : ℚ[X]) : (r.map (Rat.castHom ℂ)).eval (X0Model.analyticJ τ) ∈
      IntermediateField.adjoin ℚ ({X0Model.analyticJ τ} : Set ℂ) := by
    rw [eval_map]
    refine (IntermediateField.mem_adjoin_simple_iff (F := ℚ) (α := X0Model.analyticJ τ) _).mpr
      ⟨r, 1, ?_⟩
    rw [map_one, div_one, aeval_def]
    congr 1
  rw [(eq_div_iff hden).mpr hτ]
  exact div_mem (hmem P') (hmem D')

end ZInQ.Manuscript.RC.CMBranch
