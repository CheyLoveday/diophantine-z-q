import ZInQKernel.Contrib.EisensteinWt2.ChangeBasis

/-!
# Weight-two forms with a character: cusp form plus the Eisenstein family

For a modular form `F` of weight two for `Γ₁(N)` with character `χ` on `Γ₀(N)`, there is a cusp form
`g` with character `χ` such that the positive `q`-coefficients of `F − g` lie in the span of the
Eisenstein coefficient sequences (`exists_cuspForm_sub_mem_eisSpan`). For odd `χ`, `F = 0`; for even
`χ`, `F − g = Σ_w W(w) ℘_w` with `W` changing by `χ`, whose `q`-coefficients are
`−8π² (Σ_{dk = Nn} k Ŵ(d, k) − (Σ_w W(w)) σ(n))`.
-/

noncomputable section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix Filter
open scoped MatrixGroups Topology

namespace ZInQ.Contrib.EisensteinWt2

variable {N : ℕ}

/-- `Σ_{d ∣ Nm} (Nm/d) [N ∣ d] = σ(m)`. -/
theorem sum_divisors_mul_dvd [NeZero N] (m : ℕ) :
    ∑ d ∈ (N * m).divisors, (((N * m) / d : ℕ) : ℂ) * (if (N : ℤ) ∣ (d : ℤ) then 1 else 0) =
      sigmaOne m := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hinj : Set.InjOn (fun d : ℕ => N * d) (m.divisors : Set ℕ) := fun x _ y _ hxy =>
    Nat.eq_of_mul_eq_mul_left hN hxy
  have hsub : m.divisors.image (fun d => N * d) ⊆ (N * m).divisors := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    rw [Nat.mem_divisors] at hd' ⊢
    exact ⟨Nat.mul_dvd_mul_left N hd'.1, Nat.mul_ne_zero (NeZero.ne N) hd'.2⟩
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
  · rw [show sigmaOne m = ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) from sigmaChar_one_one m,
      ArithmeticFunction.sigma_one_apply, Nat.cast_sum,
      ← Nat.sum_div_divisors m (fun d => (d : ℂ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [Nat.mul_div_mul_left _ _ hN]
    simp
  · intro d hd hnot
    have : ¬ (N : ℤ) ∣ (d : ℤ) := by
      intro h
      apply hnot
      obtain ⟨d', hd'⟩ := Int.natCast_dvd_natCast.mp h
      subst hd'
      refine Finset.mem_image.mpr ⟨d', ?_, rfl⟩
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.dvd_of_mul_dvd_mul_left hN hd.1, fun h0 => hd.2 (by simp [h0])⟩
    simp [this]

/-- **The coefficients of a character combination** at the positive multiples of `N`. -/
theorem sum_mul_wpCoeff_mul [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = 1)
    {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) (n : ℕ) :
    ∑ w, W w * wpCoeff N (liftVec w) (N * n) =
      -8 * (Real.pi : ℂ) ^ 2 * (phiSeq N (wHat N W) n - (∑ w, W w) * sigmaOne n) := by
  have hneg : ∀ x y : ZMod N, wHat N W (-x) (-y) = wHat N W x y := by
    intro x y
    have h := wHat_mul_unit hW (-1) x y
    simp only [Units.val_neg, Units.val_one, neg_one_mul] at h
    rw [h, hχ, one_mul]
  rw [sum_mul_wpCoeff, ← sum_divisors_mul_dvd (N := N) n]
  simp only [hneg]
  unfold phiSeq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

/-- **Weight-two forms with a character**: cusp form plus the Eisenstein family. -/
theorem exists_cuspForm_sub_mem_eisSpan [NeZero N] (χ : DirichletCharacter ℂ N)
    (F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) (hF : CharLaw χ F) :
    ∃ g : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2, CharLaw χ g ∧
      posSeq (fun n => PowerSeries.coeff n (qExpansion 1 F)) -
        posSeq (fun n => PowerSeries.coeff n (qExpansion 1 g)) ∈ eisSpan N χ := by
  by_cases hχ : χ (-1) = 1
  · obtain ⟨W, hW0, hW, g, hg, hFg⟩ := exists_char_decomposition χ F hF
    refine ⟨g, hg, ?_⟩
    set a : ℕ → ℂ := fun r => ∑ w, W w * (if r = 0 then wpConst N (liftVec w) else
      wpCoeff N (liftVec w) r) with ha
    have ha0 : ∀ r, ¬ N ∣ r → a r = 0 := by
      intro r hr
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hr (dvd_zero N)
      simp only [ha, hr0, ↓reduceIte]
      rw [sum_mul_wpCoeff]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd => ?_)
      have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
      have hprod : (d : ZMod N) * ((r / d : ℕ) : ZMod N) ≠ 0 := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdr]
        intro h
        exact hr ((ZMod.natCast_eq_zero_iff r N).mp h)
      have h1 := wHat_eq_zero_of_mul_ne_zero hW hprod
      have h2 := wHat_eq_zero_of_mul_ne_zero hW (x := -(d : ZMod N))
        (y := -((r / d : ℕ) : ZMod N)) (by rw [neg_mul_neg]; exact hprod)
      have h3 : ¬ (N : ℤ) ∣ (d : ℤ) := by
        intro h
        exact hr (dvd_trans (Int.natCast_dvd_natCast.mp h) hdr)
      simp [h1, h2, h3]
    have h1mem : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      rw [show (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) = (Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)
        from rfl, strictPeriods_Gamma1]
      exact AddSubgroup.mem_zmultiples 1
    have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 (τ : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * τ) := by
      intro τ
      simp [Function.Periodic.qParam]
    have hg1 : ∀ τ : ℍ, HasSum (fun m => PowerSeries.coeff m (qExpansion 1 g) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ m) (g τ) :=
      UpperHalfPlane.hasSum_qExpansion one_pos (SlashInvariantFormClass.periodic_comp_ofComplex g h1mem)
        g.holo' (CuspFormClass.zero_at_infty g).isBoundedAtImInfty
    have hF1 : ∀ τ : ℍ, HasSum (fun m => (PowerSeries.coeff m (qExpansion 1 g) + a (N * m)) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ m) (F τ) := by
      intro τ
      have hW1 := hasSum_period_one τ ha0 (hasSum_wpComb_qExpansion W hW0 τ)
      rw [← hq τ] at hW1
      have := (hg1 τ).add hW1
      rw [show F τ = g τ + wpComb N W τ from congrFun hFg τ]
      refine this.congr_fun fun m => ?_
      simp only [smul_eq_mul]
      ring
    have hcoef : ∀ m, PowerSeries.coeff m (qExpansion 1 F) =
        PowerSeries.coeff m (qExpansion 1 g) + a (N * m) := fun m =>
      (ModularFormClass.qExpansion_coeff_unique one_pos h1mem hF1 m).symm
    have hdiff : posSeq (fun n => PowerSeries.coeff n (qExpansion 1 F)) -
        posSeq (fun n => PowerSeries.coeff n (qExpansion 1 g)) =
        (-8 * (Real.pi : ℂ) ^ 2) • posSeq (fun n => phiSeq N (wHat N W) n -
          (∑ w, W w) * sigmaOne n) := by
      funext n
      have hn : N * n.1 ≠ 0 := Nat.mul_ne_zero (NeZero.ne N) n.2
      simp only [Pi.sub_apply, Pi.smul_apply, posSeq, hcoef, smul_eq_mul, ha, hn, ↓reduceIte]
      rw [sum_mul_wpCoeff_mul hχ hW]
      ring
    rw [hdiff]
    exact Submodule.smul_mem _ _ (posSeq_phiSeq_sub_mem χ hχ W hW)
  · have hF0 : ∀ z, F z = 0 := by
      intro z
      have hmem : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by
        rw [Gamma0_mem]
        simp
      have h := hF (-1) hmem z
      have hz : (-1 : SL(2, ℤ)) • z = z := by
        rw [ModularGroup.SL_neg_smul, one_smul]
      rw [hz] at h
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
        Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h
      have h' : (1 - χ (-1)) * F z = 0 := by
        rw [sub_mul, one_mul]
        nth_rewrite 1 [h]
        push_cast
        ring
      exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (Ne.symm hχ))
    refine ⟨0, fun γ _ z => by simp, ?_⟩
    have hFz : (⇑F : ℍ → ℂ) = ⇑(0 : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) := by
      funext z
      rw [hF0 z]
      rfl
    rw [hFz, sub_self]
    exact Submodule.zero_mem _

end ZInQ.Contrib.EisensteinWt2
