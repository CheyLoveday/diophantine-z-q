import ZInQKernel.Contrib.OneProof.RC.CMBranch.GaloisPoint

/-! Algebraicity of the values at every translate: if `j(τ)` is algebraic, then so are the values
`g_k(γτ)` and `j(N γτ)` of a family with a common denominator, for every `γ`. -/

noncomputable section

open Filter Topology Function UpperHalfPlane Polynomial Matrix ModularCurve IntermediateField
open scoped MatrixGroups
open ZInQ.Manuscript.RC.ModFnField ZInQ.Manuscript.RC.ModFnClassify

namespace ZInQ.Manuscript.RC.CMBranch

/-- Lagrange weights extracting the coefficient of index `k₀`. -/
theorem exists_lagrange_weights_at {n : ℕ} (s : Finset ℕ) (hs : s.card = n + 1) (k₀ : ℕ) :
    ∃ w : ℕ → ℚ, ∀ k ≤ n, ∑ i ∈ s, w i * (i : ℚ) ^ k = if k = k₀ then 1 else 0 := by
  classical
  refine ⟨fun i => (Lagrange.basis s (fun i : ℕ => (i : ℚ)) i).coeff k₀, fun k hk => ?_⟩
  have hinj : Set.InjOn (fun i : ℕ => (i : ℚ)) ↑s := fun a _ b _ h => Nat.cast_injective h
  have hdeg : ((X : ℚ[X]) ^ k).degree < ↑s.card := by
    rw [degree_X_pow, hs]
    exact_mod_cast (by omega : k < n + 1)
  have h := Lagrange.eq_interpolate hinj hdeg
  have hc := congrArg (fun p : ℚ[X] => p.coeff k₀) h
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X,
    coeff_X_pow] at hc
  rw [show (if k = k₀ then (1 : ℚ) else 0) = if k₀ = k then 1 else 0 by
    by_cases hkm : k = k₀
    · simp [hkm]
    · simp [hkm, Ne.symm hkm]]
  rw [hc]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- If a polynomial in `x` of degree `≤ n` takes values in a `ℚ`-subalgebra at `n + 1` distinct
naturals, all its coefficients lie in it. -/
theorem mem_of_poly_values_mem (S : Subalgebra ℚ ℂ) {n : ℕ} (f : ℕ → ℂ) (s : Finset ℕ)
    (hs : s.card = n + 1)
    (hmem : ∀ x ∈ s, ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k * f k ∈ S) {k₀ : ℕ} (hk₀ : k₀ ≤ n) :
    f k₀ ∈ S := by
  classical
  obtain ⟨w, hw⟩ := exists_lagrange_weights_at s hs k₀
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ∑ i ∈ s, ((w i : ℚ) : ℂ) * ((i : ℂ) ^ k * f k) = (if k = k₀ then 1 else 0) * f k := by
    intro k hk
    have h1 := hw k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have h2 := congrArg (fun q : ℚ => (q : ℂ)) h1
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] at h2
    rw [show (if k = k₀ then (1 : ℂ) else 0) = ((if k = k₀ then (1 : ℚ) else 0 : ℚ) : ℂ) by
      split_ifs <;> simp, ← h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : ∑ i ∈ s, ((w i : ℚ) : ℂ) * ∑ k ∈ Finset.range (n + 1), (i : ℂ) ^ k * f k = f k₀ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl hterm]
    simp [Finset.mem_range, Nat.lt_succ_of_le hk₀]
  rw [← key]
  refine Subalgebra.sum_mem _ fun i hi => Subalgebra.mul_mem _ ?_ (hmem i hi)
  simpa using S.algebraMap_mem (w i)

namespace SecFamily

variable {N m : ℕ} [NeZero N] (F : SecFamily N m)

/-- Infinitely many naturals give a generating combination. -/
theorem infinite_good :
    {x : ℕ | jqN N ∈ IntermediateField.adjoin ℚ
      ({jq, (F.numCombo x).s} : Set (LaurentSeries ℚ))}.Infinite := by
  set α := aeval jq F.den * jqN N with hα
  have hQ0 : aeval jq F.den ≠ 0 := by
    intro h
    have h' := congrArg complexify h
    rw [complexify_aeval, complexify_jq, map_zero] at h'
    exact transcendental_jqModC ℂ ⟨_, Polynomial.map_ne_zero F.den_ne, h'⟩
  have hQJ : aeval jq F.den ∈ ratJField :=
    (IntermediateField.mem_adjoin_simple_iff (F := ℚ) (α := jq) _).mpr ⟨F.den, 1, by simp⟩
  have hjN_of {E : IntermediateField ratJField (LaurentSeries ℚ)} (h : α ∈ E) : jqN N ∈ E := by
    have he : jqN N = (aeval jq F.den)⁻¹ * α := by
      rw [hα, ← mul_assoc, inv_mul_cancel₀ hQ0, one_mul]
    rw [he]
    exact E.mul_mem (E.inv_mem (E.algebraMap_mem ⟨_, hQJ⟩)) h
  have hint : IsIntegral ratJField α :=
    (minpoly_ratJ_natDegree_le (mul_mem (LevelFn.aeval_jq_mem F.den) (jqN_mem N))).1
  have hle : ratJField⟮jqN N⟯ ≤ ratJField⟮α⟯ := IntermediateField.adjoin_simple_le_iff.mpr
    (hjN_of (IntermediateField.mem_adjoin_simple_self _ α))
  have hbad := finite_bad_generic (F := ratJField) α hint m (fun k => (F.num k).s)
    (fun k => hle (mem_ratJ_adjoin_jqN (F.num k).mem))
  refine hbad.infinite_compl.mono fun x hx => ?_
  exact mem_adjoin_pair_of_mem_ratJ_adjoin (hjN_of (not_not.mp hx))

theorem orbitPoly_eval_translate {g : ℂ → ℂ} (hi : LevelInvariant N g) (τ : ℍ) (γ : SL(2, ℤ)) :
    (orbitPoly hi τ).eval (g (γ • τ : ℍ)) = 0 := by
  classical
  let := Fintype.ofFinite (LevelCosets N)
  unfold orbitPoly
  rw [eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (Quotient.mk _ γ)) ?_
  simp only [eval_sub, eval_X, eval_C]
  exact sub_self _

/-- **Algebraicity at translates.** -/
theorem isIntegral_values (τ : ℍ) (hj : IsIntegral ℚ (X0Model.analyticJ τ)) (γ : SL(2, ℤ)) :
    (∀ k, IsIntegral ℚ (F.g k (γ • τ : ℍ))) ∧ IsIntegral ℚ (jNFunction N (γ • τ : ℍ)) := by
  classical
  have hfin : FiniteDimensional ℚ ↥ℚ⟮X0Model.analyticJ τ⟯ := IntermediateField.adjoin.finiteDimensional hj
  obtain ⟨s, hsG, hs⟩ := F.infinite_good.exists_subset_card_eq (m + 2)
  -- each combination value at `γτ` is integral over `ℚ`
  have hcomb (x : ℕ) (hx : x ∈ s) : IsIntegral ℚ (F.combo x (γ • τ : ℍ)) := by
    have hgen := hsG hx
    have hl : orbitPoly (F.combo_invariant x) τ ∈
        Polynomial.lifts (algebraMap ↥ℚ⟮X0Model.analyticJ τ⟯ ℂ) :=
      (Polynomial.lifts_iff_coeff_lifts _).mpr fun n =>
        ⟨⟨_, F.orbitCoeff_mem x hgen τ n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
      (orbitPoly_monic_degree (F.combo_invariant x) τ).1
    have hE : IsIntegral (↥ℚ⟮X0Model.analyticJ τ⟯) (F.combo x (γ • τ : ℍ)) :=
      ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact orbitPoly_eval_translate _ τ γ⟩
    exact isIntegral_trans _ hE
  -- recover the components
  let f : ℕ → ℂ := fun k => if h : k < m + 1 then F.g ⟨k, h⟩ (γ • τ : ℍ) else jNFunction N (γ • τ : ℍ)
  have hsum (x : ℕ) : F.combo x (γ • τ : ℍ) = ∑ k ∈ Finset.range (m + 1 + 1), (x : ℂ) ^ k * f k := by
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun k => (x : ℂ) ^ k * f k)]
    simp only [combo, f, Fin.is_lt, ↓reduceDIte, Fin.eta, lt_irrefl]
  have hmem (x : ℕ) (hx : x ∈ s) :
      ∑ k ∈ Finset.range (m + 1 + 1), (x : ℂ) ^ k * f k ∈ integralClosure ℚ ℂ := by
    rw [← hsum]
    exact hcomb x hx
  refine ⟨fun k => ?_, ?_⟩
  · have := mem_of_poly_values_mem (integralClosure ℚ ℂ) f s hs hmem (k₀ := k) (by omega)
    have hk : (k : ℕ) < m + 1 := k.is_lt
    simp only [f, hk, ↓reduceDIte, Fin.eta] at this
    exact this
  · have := mem_of_poly_values_mem (integralClosure ℚ ℂ) f s hs hmem (k₀ := m + 1) le_rfl
    simp only [f, lt_irrefl, ↓reduceDIte] at this
    exact this

end SecFamily

end ZInQ.Manuscript.RC.CMBranch
